module
public import Spec.FactsCmp
public import Spec.FactsCanon
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] section
inductive kayo_fc_reduceIn where
  | call_fc_reduce (eg : EGraph) (parted : (KayoSet (Int × Int))) (props : (KayoMap String Bool)) (f : Fm)
inductive kayo_fc_reduceOut where
  | ret_fc_reduce : Fm → kayo_fc_reduceOut
abbrev __kayo_req_fc_reduce {ε : Type} (eg : EGraph) (parted : (KayoSet (Int × Int))) (props : (KayoMap String Bool)) (f : Fm) : KayoBody kayo_fc_reduceIn kayo_fc_reduceOut ε Fm :=
  KayoBody.bind (KayoBody.request (.call_fc_reduce eg parted props f)) fun
    | .ret_fc_reduce v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_reduce (eg : EGraph) (parted : (KayoSet (Int × Int))) (props : (KayoMap String Bool)) (f : Fm) : KayoBody kayo_fc_reduceIn kayo_fc_reduceOut Empty Fm :=
  (match f with | (Fm.SameId a b) => (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_eg_find eg a)); (let ra := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_eg_find eg b)); (let rb := __k_lv_1; (if (ra == rb) then (pure Fm.True) else (if (KayoSet.contains parted (ra, rb)) then (pure Fm.False) else (pure f))))))) | (Fm.Free n) => (let __k_scrut_2 := (KayoMap.get props n); (match __k_scrut_2 with | (Option.some b) => (if b then (pure Fm.True) else (pure Fm.False)) | Option.none => (pure f))) | (Fm.Neg x) => (do let __k_scrut_3 ← ((__kayo_req_fc_reduce eg parted props x)); (match __k_scrut_3 with | (Fm.True ) => (pure Fm.False) | (Fm.False ) => (pure Fm.True) | y => (pure (Fm.Neg y)))) | (Fm.All xs) => (do let __k_lv_11 ← (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure (false, ([] : List Fm))); __k_fl_4.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_6 ← (pure __fold_acc); (let __k_p1_9 := (__k_lv_6).1; let __k_p2_10 := (__k_lv_6).2; (let shut := __k_p1_9; (let ys := __k_p2_10; (let x := __fold_elem; (if shut then (pure (shut, ys)) else (do let __k_scrut_8 ← ((__kayo_req_fc_reduce eg parted props x)); (match __k_scrut_8 with | (Fm.True ) => (pure (false, ys)) | (Fm.False ) => (pure (true, ([] : List Fm))) | (Fm.All zs) => (pure (false, (ys ++ zs))) | y => (pure (false, (ys ++ [y])))))))))))) __k_fi_5); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let shut := __k_p1_12; (let out := __k_p2_13; (if shut then (pure Fm.False) else (match out with | [] => (pure Fm.True) | [y] => (pure y) | ys => (pure (Fm.All ys)))))))) | (Fm.Any xs) => (do let __k_lv_21 ← (do let __k_fl_14 ← (pure xs); let __k_fi_15 ← (pure (false, ([] : List Fm))); __k_fl_14.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_16 ← (pure __fold_acc); (let __k_p1_19 := (__k_lv_16).1; let __k_p2_20 := (__k_lv_16).2; (let met := __k_p1_19; (let ys := __k_p2_20; (let x := __fold_elem; (if met then (pure (met, ys)) else (do let __k_scrut_18 ← ((__kayo_req_fc_reduce eg parted props x)); (match __k_scrut_18 with | (Fm.False ) => (pure (false, ys)) | (Fm.True ) => (pure (true, ([] : List Fm))) | (Fm.Any zs) => (pure (false, (ys ++ zs))) | y => (pure (false, (ys ++ [y])))))))))))) __k_fi_15); (let __k_p1_22 := (__k_lv_21).1; let __k_p2_23 := (__k_lv_21).2; (let met := __k_p1_22; (let out := __k_p2_23; (if met then (pure Fm.True) else (match out with | [] => (pure Fm.False) | [y] => (pure y) | ys => (pure (Fm.Any ys)))))))) | _ => (pure f))
def kayo_fc_reduce_body : kayo_fc_reduceIn → KayoBody kayo_fc_reduceIn kayo_fc_reduceOut Empty kayo_fc_reduceOut
  | .call_fc_reduce eg parted props f => do let v ← __kayo_body_fc_reduce eg parted props f; pure (.ret_fc_reduce v)
def kayo_fc_reduce_step (r : kayo_fc_reduceIn → Outcome kayo_fc_reduceOut) (s : kayo_fc_reduceIn) := (kayo_fc_reduce_body s).run r
theorem kayo_fc_reduce_fuel_mono : FuelMono (runFuel kayo_fc_reduce_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_reduce_body)
def __kayo_fn_fc_reduce_fuel (fuel : Nat) (eg : EGraph) (parted : (KayoSet (Int × Int))) (props : (KayoMap String Bool)) (f : Fm) : Outcome Fm := do
  match ← runFuel kayo_fc_reduce_step fuel (.call_fc_reduce eg parted props f) with
  | .ret_fc_reduce v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_reduce := @__kayo_fn_fc_reduce_fuel
def __kayo_fn_fc_reduce (eg : EGraph) (parted : (KayoSet (Int × Int))) (props : (KayoMap String Bool)) (f : Fm) : Outcome Fm := __kayo_fn_fc_reduce_fuel defaultFuel eg parted props f
end
@[expose] section
inductive kayo_fc_refutedIn where
  | call_fc_refuted (pol : SemPolicy) (fs : (List Fm)) (k : Known) (steps : Int)
inductive kayo_fc_refutedOut where
  | ret_fc_refuted : (Bool × Int) → kayo_fc_refutedOut
abbrev __kayo_req_fc_refuted {ε : Type} (pol : SemPolicy) (fs : (List Fm)) (k : Known) (steps : Int) : KayoBody kayo_fc_refutedIn kayo_fc_refutedOut ε (Bool × Int) :=
  KayoBody.bind (KayoBody.request (.call_fc_refuted pol fs k steps)) fun
    | .ret_fc_refuted v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_refuted (pol : SemPolicy) (fs : (List Fm)) (k : Known) (steps : Int) : KayoBody kayo_fc_refutedIn kayo_fc_refutedOut Empty (Bool × Int) :=
  (if (decide (steps <= (0 : Int))) then (pure (false, (0 : Int))) else (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_eg_saturate pol (k).eg)); (let eg := __k_lv_0; (if (eg).unsat then (do let __k_t2_1 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); pure (true, __k_t2_1)) else (do let __k_scrut_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_eg_neq_set eg)); KayoBody.lift (__kayo_fn_fc_reduce eg __k_arg_2 (k).props (Fm.All fs))); (match __k_scrut_3 with | (Fm.True ) => (do let __k_t2_4 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); pure (false, __k_t2_4)) | (Fm.False ) => (do let __k_t2_5 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); pure (true, __k_t2_5)) | f => (do let __k_lv_6 ← (match f with | (Fm.All xs) => (pure xs) | _ => (pure [f])); (let parts := __k_lv_6; (do let __k_lv_19 ← (do let __k_fl_7 ← (pure parts); let __k_fi_8 ← (pure (({ k with eg := eg } : Known), ([] : List Fm))); __k_fl_7.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_9 ← (pure __fold_acc); (let __k_p1_17 := (__k_lv_9).1; let __k_p2_18 := (__k_lv_9).2; (let m := __k_p1_17; (let out := __k_p2_18; (let x := __fold_elem; (match x with | (Fm.SameId a b) => (do let __k_t1_12 ← (do let __k_sf_11 ← (KayoBody.lift (__kayo_fn_eg_add_eq (m).eg a b)); pure ({ m with eg := __k_sf_11 } : Known)); pure (__k_t1_12, out)) | (Fm.Neg (Fm.SameId a b)) => (do let __k_t1_14 ← (do let __k_sf_13 ← (KayoBody.lift (__kayo_fn_eg_add_neq pol (m).eg a b)); pure ({ m with eg := __k_sf_13 } : Known)); pure (__k_t1_14, out)) | (Fm.Free n) => (do let __k_t2_15 ← (if ((KayoMap.get (m).props n) == (Option.some false)) then (pure (out ++ [Fm.False])) else (pure out)); pure (({ m with props := (KayoMap.insert (m).props n true) } : Known), __k_t2_15)) | (Fm.Neg (Fm.Free n)) => (do let __k_t2_16 ← (if ((KayoMap.get (m).props n) == (Option.some true)) then (pure (out ++ [Fm.False])) else (pure out)); pure (({ m with props := (KayoMap.insert (m).props n false) } : Known), __k_t2_16)) | _ => (pure (m, (out ++ [x])))))))))) __k_fi_8); (let __k_p1_38 := (__k_lv_19).1; let __k_p2_39 := (__k_lv_19).2; (let more := __k_p1_38; (let rest := __k_p2_39; (if ((UInt64.ofNat (rest).length) != (UInt64.ofNat (parts).length)) then (do let __k_arg_20 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); (__kayo_req_fc_refuted pol rest more __k_arg_20)) else (do let __k_lv_24 ← (do let __k_fl_21 ← (pure rest); let __k_fi_22 ← (pure Option.none); __k_fl_21.foldlM (fun acc y => (let __k_scrut_23 := (acc, y); (match __k_scrut_23 with | (Option.none, (Fm.Any xs)) => (pure (Option.some xs)) | ((Option.some ys), (Fm.Any xs)) => (if (decide ((UInt64.ofNat (xs).length) < (UInt64.ofNat (ys).length))) then (pure (Option.some xs)) else (pure acc)) | _ => (pure acc)))) __k_fi_22); (let least := __k_lv_24; (match least with | Option.none => (do let __k_t2_25 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); pure (false, __k_t2_25)) | (Option.some xs) => (do let __k_fl_26 ← (pure xs); let __k_fi_27 ← (do let __k_t2_28 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); pure (true, __k_t2_28)); __k_fl_26.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_29 ← (pure __fold_acc); (let __k_p1_36 := (__k_lv_29).1; let __k_p2_37 := (__k_lv_29).2; (let shut := __k_p1_36; (let spare := __k_p2_37; (let x := __fold_elem; (if shut then (do let __k_arg_35 ← (do let __k_l_34 ← (do let __k_fl_31 ← (pure rest); kayoFilterMapGather (β := Fm) __k_fl_31 (fun __fold_el_1 => (let y := __fold_el_1; (pure (if (y != (Fm.Any xs)) then Option.some __fold_el_1 else Option.none))))); pure (__k_l_34 ++ [x])); (__kayo_req_fc_refuted pol __k_arg_35 more spare)) else (pure (shut, spare))))))))) __k_fi_27)))))))))))))))))
def kayo_fc_refuted_body : kayo_fc_refutedIn → KayoBody kayo_fc_refutedIn kayo_fc_refutedOut Empty kayo_fc_refutedOut
  | .call_fc_refuted pol fs k steps => do let v ← __kayo_body_fc_refuted pol fs k steps; pure (.ret_fc_refuted v)
def kayo_fc_refuted_step (r : kayo_fc_refutedIn → Outcome kayo_fc_refutedOut) (s : kayo_fc_refutedIn) := (kayo_fc_refuted_body s).run r
theorem kayo_fc_refuted_fuel_mono : FuelMono (runFuel kayo_fc_refuted_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_refuted_body)
def __kayo_fn_fc_refuted_fuel (fuel : Nat) (pol : SemPolicy) (fs : (List Fm)) (k : Known) (steps : Int) : Outcome (Bool × Int) := do
  match ← runFuel kayo_fc_refuted_step fuel (.call_fc_refuted pol fs k steps) with
  | .ret_fc_refuted v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_refuted := @__kayo_fn_fc_refuted_fuel
def __kayo_fn_fc_refuted (pol : SemPolicy) (fs : (List Fm)) (k : Known) (steps : Int) : Outcome (Bool × Int) := __kayo_fn_fc_refuted_fuel defaultFuel pol fs k steps
end
@[expose] section
inductive kayo_fc_oneIn where
  | call_fc_one (th : Theory) (p : KorePattern)
inductive kayo_fc_oneOut where
  | ret_fc_one : Bool → kayo_fc_oneOut
abbrev __kayo_req_fc_one {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_fc_oneIn kayo_fc_oneOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_fc_one th p)) fun
    | .ret_fc_one v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_one (th : Theory) (p : KorePattern) : KayoBody kayo_fc_oneIn kayo_fc_oneOut Empty Bool :=
  (match p with | (KorePattern.ElemVar _) => (pure true) | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_2 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_fc_one th x)) else pure false)) __k_fi_1); if __k_sc_2 then (KayoBody.lift (__kayo_fn_one_value th (KorePattern.App (KoreApp.App f fs ([] : List KorePattern))))) else pure false) | (KorePattern.Dv _ _) => (pure true) | _ => (pure false))
def kayo_fc_one_body : kayo_fc_oneIn → KayoBody kayo_fc_oneIn kayo_fc_oneOut Empty kayo_fc_oneOut
  | .call_fc_one th p => do let v ← __kayo_body_fc_one th p; pure (.ret_fc_one v)
def kayo_fc_one_step (r : kayo_fc_oneIn → Outcome kayo_fc_oneOut) (s : kayo_fc_oneIn) := (kayo_fc_one_body s).run r
theorem kayo_fc_one_fuel_mono : FuelMono (runFuel kayo_fc_one_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_one_body)
def __kayo_fn_fc_one_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_fc_one_step fuel (.call_fc_one th p) with
  | .ret_fc_one v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_one := @__kayo_fn_fc_one_fuel
def __kayo_fn_fc_one (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_fc_one_fuel defaultFuel th p
end
def __kayo_fn_fc_add (th : Theory) (us : (KayoMap String (List KorePattern))) (p : KorePattern) : Outcome (KayoMap String (List KorePattern)) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_result_in (th).syms p)); (match __k_scrut_0 with | (Option.some s) => (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_sort_key s)); (let key := __k_lv_1; (let old := (KayoMap.getOr us key ([] : List KorePattern)); (do let __k_if_8 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_fc_one th p)); pure (!__k_nb_3)); if __k_sc_4 then pure true else (pure (decide ((Int.ofNat (UInt64.ofNat (old).length).toNat) >= (14 : Int))))); if __k_sc_5 then pure true else (do let __k_fl_6 ← (pure old); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc x => (if acc then pure true else (pure (x == p)))) __k_fi_7)); if __k_if_8 then (pure us) else (pure (KayoMap.insert us key (old ++ [p]))))))) | Option.none => (pure us))) : KayoBody Unit Unit Empty (KayoMap String (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_fc_all_varsIn where
  | call_fc_all_vars (p : KorePattern) (acc : (List KoreSort))
inductive kayo_fc_all_varsOut where
  | ret_fc_all_vars : (List KoreSort) → kayo_fc_all_varsOut
abbrev __kayo_req_fc_all_vars {ε : Type} (p : KorePattern) (acc : (List KoreSort)) : KayoBody kayo_fc_all_varsIn kayo_fc_all_varsOut ε (List KoreSort) :=
  KayoBody.bind (KayoBody.request (.call_fc_all_vars p acc)) fun
    | .ret_fc_all_vars v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_all_vars (p : KorePattern) (acc : (List KoreSort)) : KayoBody kayo_fc_all_varsIn kayo_fc_all_varsOut Empty (List KoreSort) :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar _ s)) => (pure (acc ++ [s])) | (KorePattern.Exists _ (KoreElemVar.ElemVar _ s) x) => ((__kayo_req_fc_all_vars x (acc ++ [s]))) | (KorePattern.Forall _ (KoreElemVar.ElemVar _ s) x) => ((__kayo_req_fc_all_vars x (acc ++ [s]))) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_direct_children p)); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun a x => ((__kayo_req_fc_all_vars x a))) __k_fi_1))
def kayo_fc_all_vars_body : kayo_fc_all_varsIn → KayoBody kayo_fc_all_varsIn kayo_fc_all_varsOut Empty kayo_fc_all_varsOut
  | .call_fc_all_vars p acc => do let v ← __kayo_body_fc_all_vars p acc; pure (.ret_fc_all_vars v)
def kayo_fc_all_vars_step (r : kayo_fc_all_varsIn → Outcome kayo_fc_all_varsOut) (s : kayo_fc_all_varsIn) := (kayo_fc_all_vars_body s).run r
theorem kayo_fc_all_vars_fuel_mono : FuelMono (runFuel kayo_fc_all_vars_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_all_vars_body)
def __kayo_fn_fc_all_vars_fuel (fuel : Nat) (p : KorePattern) (acc : (List KoreSort)) : Outcome (List KoreSort) := do
  match ← runFuel kayo_fc_all_vars_step fuel (.call_fc_all_vars p acc) with
  | .ret_fc_all_vars v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_all_vars := @__kayo_fn_fc_all_vars_fuel
def __kayo_fn_fc_all_vars (p : KorePattern) (acc : (List KoreSort)) : Outcome (List KoreSort) := __kayo_fn_fc_all_vars_fuel defaultFuel p acc
end
def __kayo_fn_fc_head (th : Theory) (body : KorePattern) : (Option String) :=
  Id.run ((do let __k_lv_0 ← (match body with | (KorePattern.Equals _ _ l _) => (pure (Option.some l)) | (KorePattern.Implies _ _ (KorePattern.Equals _ _ l _)) => (pure (Option.some l)) | _ => (pure Option.none)); (let lhs := __k_lv_0; (match lhs with | (Option.some (KorePattern.App (KoreApp.App f _ _))) => (if (KayoSet.contains (th).funcs f) then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none)))) : Id (Option String))
def __kayo_fn_fc_law (r : KoreSort) (l : KorePattern) (m : KorePattern) : Outcome KorePattern :=
  ((let p := (KorePattern.Equals r (KoreSort.Var "R") l m); (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_eg_free_vars ([] : List String) "" p ([] : List KoreElemVar))); let __k_fi_2 ← (pure p); __k_fl_1.foldlM (fun b v => (pure (KorePattern.Forall (KoreSort.Var "R") v b))) __k_fi_2)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_fc_simpleIn where
  | call_fc_simple (p : KorePattern)
inductive kayo_fc_simpleOut where
  | ret_fc_simple : KorePattern → kayo_fc_simpleOut
abbrev __kayo_req_fc_simple {ε : Type} (p : KorePattern) : KayoBody kayo_fc_simpleIn kayo_fc_simpleOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_fc_simple p)) fun
    | .ret_fc_simple v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_simple (p : KorePattern) : KayoBody kayo_fc_simpleIn kayo_fc_simpleOut Empty KorePattern :=
  (match p with | (KorePattern.Not s x) => (do let __k_scrut_0 ← ((__kayo_req_fc_simple x)); (match __k_scrut_0 with | (KorePattern.Not _ y) => (pure y) | (KorePattern.Top _) => (pure (KorePattern.Bottom s)) | (KorePattern.Bottom _) => (pure (KorePattern.Top s)) | y => (pure (KorePattern.Not s y)))) | (KorePattern.And s xs) => (do let __k_scrut_9 ← (do let __k_fl_1 ← (do let __k_fl_3 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_3 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_6 ← ((__kayo_req_fc_simple x)); pure (Option.some __k_item_6))))); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_keep_8 ← (match x with | (KorePattern.Top _) => (pure false) | _ => (pure true)); pure (if __k_keep_8 then Option.some __fold_el_3 else Option.none))))); (match __k_scrut_9 with | [] => (pure (KorePattern.Top s)) | [x] => (pure x) | ys => (pure (KorePattern.And s ys)))) | (KorePattern.Or s xs) => (do let __k_scrut_18 ← (do let __k_fl_10 ← (do let __k_fl_12 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_12 (fun __fold_el_5 => (let x := __fold_el_5; (do let __k_item_15 ← ((__kayo_req_fc_simple x)); pure (Option.some __k_item_15))))); kayoFilterMapGather (β := KorePattern) __k_fl_10 (fun __fold_el_7 => (let x := __fold_el_7; (do let __k_keep_17 ← (match x with | (KorePattern.Bottom _) => (pure false) | _ => (pure true)); pure (if __k_keep_17 then Option.some __fold_el_7 else Option.none))))); (match __k_scrut_18 with | [] => (pure (KorePattern.Bottom s)) | [x] => (pure x) | ys => (pure (KorePattern.Or s ys)))) | _ => (do let __k_arg_23 ← (do let __k_fl_19 ← (pure (__kayo_fn_direct_children p)); kayoFilterMapGather (β := KorePattern) __k_fl_19 (fun __fold_el_9 => (let x := __fold_el_9; (do let __k_item_22 ← ((__kayo_req_fc_simple x)); pure (Option.some __k_item_22))))); pure (__kayo_fn_with_children p __k_arg_23)))
def kayo_fc_simple_body : kayo_fc_simpleIn → KayoBody kayo_fc_simpleIn kayo_fc_simpleOut Empty kayo_fc_simpleOut
  | .call_fc_simple p => do let v ← __kayo_body_fc_simple p; pure (.ret_fc_simple v)
def kayo_fc_simple_step (r : kayo_fc_simpleIn → Outcome kayo_fc_simpleOut) (s : kayo_fc_simpleIn) := (kayo_fc_simple_body s).run r
theorem kayo_fc_simple_fuel_mono : FuelMono (runFuel kayo_fc_simple_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_simple_body)
def __kayo_fn_fc_simple_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_fc_simple_step fuel (.call_fc_simple p) with
  | .ret_fc_simple v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_simple := @__kayo_fn_fc_simple_fuel
def __kayo_fn_fc_simple (p : KorePattern) : Outcome KorePattern := __kayo_fn_fc_simple_fuel defaultFuel p
end
def __kayo_fn_fc_axioms (th : Theory) : Outcome (List KorePattern) :=
  ((do let __k_lv_31 ← (do let __k_fl_0 ← (do let __k_b_5 ← (do let __k_fl_2 ← (pure (th).aside); kayoFilterMapGather (β := KoreSentence) __k_fl_2 (fun __fold_el_1 => (let p := __fold_el_1; (pure (Option.some (KoreSentence.Axiom ([] : List String) p ([] : List KoreApp))))))); pure ((th).sentences ++ __k_b_5)); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_3 => (let x := __fold_el_3; (match x with | (KoreSentence.Axiom _ body attrs) => (do let __k_lv_16 ← (let __k_scrut_7 := (__kayo_fn_fc_head th body); (match __k_scrut_7 with | Option.none => (pure false) | (Option.some f) => (do let __k_lv_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_priority_of (th).readings "equation-owise-beside-priority" T425 attrs)); KayoLift.kLift (__kayo_checked_prio_value __k_arg_8)); (let mine := __k_lv_9; (if (decide (mine < (0 : Int))) then pure true else (do let __k_fl_10 ← (pure (th).sentences); let __k_fi_11 ← (pure false); __k_fl_10.foldlM (fun acc y => (if acc then pure true else (match y with | (KoreSentence.Axiom _ other more) => (do let __k_sc_13 ← (do let __k_sc_12 ← (KayoBody.lift (__kayo_fn_rf_asserted other more)); if __k_sc_12 then (pure ((__kayo_fn_fc_head th other) == (Option.some f))) else pure false); if __k_sc_13 then (do let __k_cmp_15 ← (do let __k_arg_14 ← (KayoBody.lift (__kayo_fn_priority_of (th).readings "equation-owise-beside-priority" T425 more)); KayoLift.kLift (__kayo_checked_prio_value __k_arg_14)); pure (decide (__k_cmp_15 < mine))) else pure false) | _ => (pure false)))) __k_fi_11)))))); (let outranked := __k_lv_16; (do let __k_if_23 ← (do let __k_sc_22 ← (do let __k_sc_21 ← (do let __k_sc_20 ← (do let __k_sc_19 ← (do let __k_sc_18 ← (do let __k_nb_17 ← (KayoBody.lift (__kayo_fn_rf_asserted body attrs)); pure (!__k_nb_17)); if __k_sc_18 then pure true else (pure outranked)); if __k_sc_19 then pure true else (pure (__kayo_fn_rf_is_rule body))); if __k_sc_20 then pure true else (pure ((__kayo_fn_one_value_app body) != Option.none))); if __k_sc_21 then pure true else (pure ((__kayo_fn_apart_heads body) != Option.none))); if __k_sc_22 then pure true else (pure ((__kayo_fn_injective_app body) != Option.none))); if __k_if_23 then (pure Option.none) else (do let __k_lv_24 ← (KayoBody.lift (__kayo_fn_fc_simple body)); (let p := __k_lv_24; (do let __k_if_27 ← (do let __k_fl_25 ← (KayoBody.lift (__kayo_fn_fc_all_vars p ([] : List KoreSort))); let __k_fi_26 ← (pure true); __k_fl_25.foldlM (fun acc s => (if acc then (KayoBody.lift (__kayo_fn_ground s)) else pure false)) __k_fi_26); if __k_if_27 then (do let __k_arg_30 ← (do let __k_fl_28 ← (KayoBody.lift (__kayo_fn_eg_free_vars ([] : List String) "" p ([] : List KoreElemVar))); let __k_fi_29 ← (pure p); __k_fl_28.foldlM (fun b v => (pure (KorePattern.Forall (KoreSort.Var "R") v b))) __k_fi_29); pure (Option.some __k_arg_30)) else (pure Option.none))))))) | _ => (pure Option.none))))); (let written := __k_lv_31; (do let __k_fl_32 ← (pure (th).sentences); let __k_fi_33 ← (pure written); __k_fl_32.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f []) args r attrs) => (do let __k_if_35 ← (do let __k_sc_34 ← (if (args == [r, r]) then (pure (!(KayoSet.contains (th).funcs f))) else pure false); if __k_sc_34 then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_if_35 then (let x := (KorePattern.ElemVar (KoreElemVar.ElemVar "VarLaw0" r)); (let y := (KorePattern.ElemVar (KoreElemVar.ElemVar "VarLaw1" r)); (let z := (KorePattern.ElemVar (KoreElemVar.ElemVar "VarLaw2" r)); (do let __k_lv_40 ← (if (__kayo_fn_bare attrs "comm") then (do let __k_e_39 ← (KayoBody.lift (__kayo_fn_fc_law r (KorePattern.App (KoreApp.App f ([] : List KoreSort) [x, y])) (KorePattern.App (KoreApp.App f ([] : List KoreSort) [y, x])))); pure (acc ++ [__k_e_39])) else (pure acc)); (let c1 := __k_lv_40; (do let __k_lv_42 ← (if (__kayo_fn_bare attrs "assoc") then (do let __k_e_41 ← (KayoBody.lift (__kayo_fn_fc_law r (KorePattern.App (KoreApp.App f ([] : List KoreSort) [(KorePattern.App (KoreApp.App f ([] : List KoreSort) [x, y])), z])) (KorePattern.App (KoreApp.App f ([] : List KoreSort) [x, (KorePattern.App (KoreApp.App f ([] : List KoreSort) [y, z]))])))); pure (c1 ++ [__k_e_41])) else (pure c1)); (let c2 := __k_lv_42; (do let __k_lv_44 ← (if (__kayo_fn_bare attrs "idem") then (do let __k_e_43 ← (KayoBody.lift (__kayo_fn_fc_law r (KorePattern.App (KoreApp.App f ([] : List KoreSort) [x, x])) x)); pure (c2 ++ [__k_e_43])) else (pure c2)); (let c3 := __k_lv_44; (let __k_scrut_45 := (KayoMap.get (th).units f); (match __k_scrut_45 with | (Option.some e) => (let one := (KorePattern.App (KoreApp.App e ([] : List KoreSort) ([] : List KorePattern))); (do let __k_l_48 ← (do let __k_e_47 ← (KayoBody.lift (__kayo_fn_fc_law r (KorePattern.App (KoreApp.App f ([] : List KoreSort) [x, one])) x)); pure (c3 ++ [__k_e_47])); let __k_e_49 ← (KayoBody.lift (__kayo_fn_fc_law r (KorePattern.App (KoreApp.App f ([] : List KoreSort) [one, x])) x)); pure (__k_l_48 ++ [__k_e_49]))) | Option.none => (pure c3)))))))))))) else (pure acc)) | _ => (pure acc))) __k_fi_33))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_fc_body_sort (p : KorePattern) : (Option KoreSort) :=
  (match p with | (KorePattern.Not s _) => (Option.some s) | (KorePattern.And s _) => (Option.some s) | (KorePattern.Or s _) => (Option.some s) | (KorePattern.Implies s _ _) => (Option.some s) | (KorePattern.Exists s _ _) => (Option.some s) | (KorePattern.Forall s _ _) => (Option.some s) | _ => Option.none)
@[expose] section
inductive kayo_fc_termIn where
  | call_fc_term (p : KorePattern)
inductive kayo_fc_termOut where
  | ret_fc_term : Bool → kayo_fc_termOut
abbrev __kayo_req_fc_term {ε : Type} (p : KorePattern) : KayoBody kayo_fc_termIn kayo_fc_termOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_fc_term p)) fun
    | .ret_fc_term v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_term (p : KorePattern) : KayoBody kayo_fc_termIn kayo_fc_termOut Empty Bool :=
  (match p with | (KorePattern.ElemVar _) => (pure true) | (KorePattern.Dv _ _) => (pure true) | (KorePattern.App (KoreApp.App _ ss ps)) => (do let __k_sc_2 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc s => (if acc then (KayoBody.lift (__kayo_fn_ground s)) else pure false)) __k_fi_1); if __k_sc_2 then (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun acc x => (if acc then ((__kayo_req_fc_term x)) else pure false)) __k_fi_4) else pure false) | _ => (pure false))
def kayo_fc_term_body : kayo_fc_termIn → KayoBody kayo_fc_termIn kayo_fc_termOut Empty kayo_fc_termOut
  | .call_fc_term p => do let v ← __kayo_body_fc_term p; pure (.ret_fc_term v)
def kayo_fc_term_step (r : kayo_fc_termIn → Outcome kayo_fc_termOut) (s : kayo_fc_termIn) := (kayo_fc_term_body s).run r
theorem kayo_fc_term_fuel_mono : FuelMono (runFuel kayo_fc_term_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_term_body)
def __kayo_fn_fc_term_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_fc_term_step fuel (.call_fc_term p) with
  | .ret_fc_term v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_term := @__kayo_fn_fc_term_fuel
def __kayo_fn_fc_term (p : KorePattern) : Outcome Bool := __kayo_fn_fc_term_fuel defaultFuel p
end
@[expose] section
inductive kayo_fc_collectIn where
  | call_fc_collect (p : KorePattern) (ground_only : Bool) (acc : (List KorePattern))
inductive kayo_fc_collectOut where
  | ret_fc_collect : (List KorePattern) → kayo_fc_collectOut
abbrev __kayo_req_fc_collect {ε : Type} (p : KorePattern) (ground_only : Bool) (acc : (List KorePattern)) : KayoBody kayo_fc_collectIn kayo_fc_collectOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_fc_collect p ground_only acc)) fun
    | .ret_fc_collect v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_collect (p : KorePattern) (ground_only : Bool) (acc : (List KorePattern)) : KayoBody kayo_fc_collectIn kayo_fc_collectOut Empty (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_lv_2 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun a x => ((__kayo_req_fc_collect x ground_only a))) __k_fi_1); (let inner := __k_lv_2; (do let __k_if_5 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_fc_term p)); if __k_sc_3 then (if (!ground_only) then pure true else (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_4))) else pure false); if __k_if_5 then (pure (inner ++ [p])) else (pure inner)))) | (KorePattern.Dv _ _) => (if ground_only then (pure (acc ++ [p])) else (pure acc)) | _ => (do let __k_fl_6 ← (pure (__kayo_fn_direct_children p)); let __k_fi_7 ← (pure acc); __k_fl_6.foldlM (fun a x => ((__kayo_req_fc_collect x ground_only a))) __k_fi_7))
def kayo_fc_collect_body : kayo_fc_collectIn → KayoBody kayo_fc_collectIn kayo_fc_collectOut Empty kayo_fc_collectOut
  | .call_fc_collect p ground_only acc => do let v ← __kayo_body_fc_collect p ground_only acc; pure (.ret_fc_collect v)
def kayo_fc_collect_step (r : kayo_fc_collectIn → Outcome kayo_fc_collectOut) (s : kayo_fc_collectIn) := (kayo_fc_collect_body s).run r
theorem kayo_fc_collect_fuel_mono : FuelMono (runFuel kayo_fc_collect_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_collect_body)
def __kayo_fn_fc_collect_fuel (fuel : Nat) (p : KorePattern) (ground_only : Bool) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_fc_collect_step fuel (.call_fc_collect p ground_only acc) with
  | .ret_fc_collect v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_collect := @__kayo_fn_fc_collect_fuel
def __kayo_fn_fc_collect (p : KorePattern) (ground_only : Bool) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_fc_collect_fuel defaultFuel p ground_only acc
end
@[expose] section
inductive kayo_fc_pat_skolemsIn where
  | call_fc_pat_skolems (th : Theory) (p : KorePattern) (us : (KayoMap String (List KorePattern)))
inductive kayo_fc_pat_skolemsOut where
  | ret_fc_pat_skolems : (KayoMap String (List KorePattern)) → kayo_fc_pat_skolemsOut
abbrev __kayo_req_fc_pat_skolems {ε : Type} (th : Theory) (p : KorePattern) (us : (KayoMap String (List KorePattern))) : KayoBody kayo_fc_pat_skolemsIn kayo_fc_pat_skolemsOut ε (KayoMap String (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_fc_pat_skolems th p us)) fun
    | .ret_fc_pat_skolems v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_pat_skolems (th : Theory) (p : KorePattern) (us : (KayoMap String (List KorePattern))) : KayoBody kayo_fc_pat_skolemsIn kayo_fc_pat_skolemsOut Empty (KayoMap String (List KorePattern)) :=
  (match p with | (KorePattern.ElemVar _) => (KayoBody.lift (__kayo_fn_fc_add th us p)) | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure us); __k_fl_0.foldlM (fun acc x => ((__kayo_req_fc_pat_skolems th x acc))) __k_fi_1) | _ => (pure us))
def kayo_fc_pat_skolems_body : kayo_fc_pat_skolemsIn → KayoBody kayo_fc_pat_skolemsIn kayo_fc_pat_skolemsOut Empty kayo_fc_pat_skolemsOut
  | .call_fc_pat_skolems th p us => do let v ← __kayo_body_fc_pat_skolems th p us; pure (.ret_fc_pat_skolems v)
def kayo_fc_pat_skolems_step (r : kayo_fc_pat_skolemsIn → Outcome kayo_fc_pat_skolemsOut) (s : kayo_fc_pat_skolemsIn) := (kayo_fc_pat_skolems_body s).run r
theorem kayo_fc_pat_skolems_fuel_mono : FuelMono (runFuel kayo_fc_pat_skolems_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_pat_skolems_body)
def __kayo_fn_fc_pat_skolems_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (us : (KayoMap String (List KorePattern))) : Outcome (KayoMap String (List KorePattern)) := do
  match ← runFuel kayo_fc_pat_skolems_step fuel (.call_fc_pat_skolems th p us) with
  | .ret_fc_pat_skolems v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_pat_skolems := @__kayo_fn_fc_pat_skolems_fuel
def __kayo_fn_fc_pat_skolems (th : Theory) (p : KorePattern) (us : (KayoMap String (List KorePattern))) : Outcome (KayoMap String (List KorePattern)) := __kayo_fn_fc_pat_skolems_fuel defaultFuel th p us
end
@[expose] section
inductive kayo_fc_fm_skolemsIn where
  | call_fc_fm_skolems (th : Theory) (f : Fm) (us : (KayoMap String (List KorePattern)))
inductive kayo_fc_fm_skolemsOut where
  | ret_fc_fm_skolems : (KayoMap String (List KorePattern)) → kayo_fc_fm_skolemsOut
abbrev __kayo_req_fc_fm_skolems {ε : Type} (th : Theory) (f : Fm) (us : (KayoMap String (List KorePattern))) : KayoBody kayo_fc_fm_skolemsIn kayo_fc_fm_skolemsOut ε (KayoMap String (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_fc_fm_skolems th f us)) fun
    | .ret_fc_fm_skolems v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_fm_skolems (th : Theory) (f : Fm) (us : (KayoMap String (List KorePattern))) : KayoBody kayo_fc_fm_skolemsIn kayo_fc_fm_skolemsOut Empty (KayoMap String (List KorePattern)) :=
  (match f with | (Fm.Same a b) => (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_fc_pat_skolems th a us)); KayoBody.lift (__kayo_fn_fc_pat_skolems th b __k_arg_0)) | (Fm.Neg x) => ((__kayo_req_fc_fm_skolems th x us)) | (Fm.All xs) => (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure us); __k_fl_1.foldlM (fun acc x => ((__kayo_req_fc_fm_skolems th x acc))) __k_fi_2) | (Fm.Any xs) => (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure us); __k_fl_3.foldlM (fun acc x => ((__kayo_req_fc_fm_skolems th x acc))) __k_fi_4) | _ => (pure us))
def kayo_fc_fm_skolems_body : kayo_fc_fm_skolemsIn → KayoBody kayo_fc_fm_skolemsIn kayo_fc_fm_skolemsOut Empty kayo_fc_fm_skolemsOut
  | .call_fc_fm_skolems th f us => do let v ← __kayo_body_fc_fm_skolems th f us; pure (.ret_fc_fm_skolems v)
def kayo_fc_fm_skolems_step (r : kayo_fc_fm_skolemsIn → Outcome kayo_fc_fm_skolemsOut) (s : kayo_fc_fm_skolemsIn) := (kayo_fc_fm_skolems_body s).run r
theorem kayo_fc_fm_skolems_fuel_mono : FuelMono (runFuel kayo_fc_fm_skolems_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_fm_skolems_body)
def __kayo_fn_fc_fm_skolems_fuel (fuel : Nat) (th : Theory) (f : Fm) (us : (KayoMap String (List KorePattern))) : Outcome (KayoMap String (List KorePattern)) := do
  match ← runFuel kayo_fc_fm_skolems_step fuel (.call_fc_fm_skolems th f us) with
  | .ret_fc_fm_skolems v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_fm_skolems := @__kayo_fn_fc_fm_skolems_fuel
def __kayo_fn_fc_fm_skolems (th : Theory) (f : Fm) (us : (KayoMap String (List KorePattern))) : Outcome (KayoMap String (List KorePattern)) := __kayo_fn_fc_fm_skolems_fuel defaultFuel th f us
end
@[expose] def __kayo_fn_injective_head (th : Theory) (f : String) (fs : (List KoreSort)) : Outcome Bool :=
  ((if (!(KayoSet.contains ((th).ovl).lawful f)) then (do let __k_sc_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); if __k_sc_0 then pure true else (do let __k_e_1 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (KayoSet.contains (th).injective __k_e_1))); if __k_sc_2 then pure true else (if (__kayo_fn_ctors_rigid th) then (pure (KayoSet.contains (th).ctors f)) else pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_fc_images (th : Theory) (sorts : (List KoreSort)) (us : (KayoMap String (List KorePattern))) : Outcome (KayoMap String (List KorePattern)) :=
  ((do let __k_lv_14 ← (do let __k_fl_0 ← (pure (th).subsorts); let __k_fi_1 ← (pure us); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_12 := (__k_lv_3).1; let __k_p2_13 := (__k_lv_3).2; (let lo := __k_p1_12; (let hi := __k_p2_13; (do let __k_if_8 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_ground lo)); if __k_sc_4 then (KayoBody.lift (__kayo_fn_ground hi)) else pure false); if __k_sc_5 then (do let __k_fl_6 ← (pure sorts); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun b s => (if b then pure true else (pure (s == hi)))) __k_fi_7) else pure false); if __k_if_8 then (do let __k_fl_9 ← (do let __k_k_11 ← (KayoBody.lift (__kayo_fn_sort_key lo)); pure (KayoMap.getOr us __k_k_11 ([] : List KorePattern))); let __k_fi_10 ← (pure acc); __k_fl_9.foldlM (fun a x => (KayoBody.lift (__kayo_fn_fc_add th a (KorePattern.App (KoreApp.App "inj" [lo, hi] [x]))))) __k_fi_10) else (pure acc)))))))) __k_fi_1); (let casts := __k_lv_14; (do let __k_fl_15 ← (pure ((th).syms).entries); let __k_fi_16 ← (pure casts); __k_fl_15.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_18 ← (pure __fold_elem); (let __k_p1_39 := (__k_lv_18).1; let __k_p2_40 := (__k_lv_18).2; (let f := __k_p1_39; (let info := __k_p2_40; (match info with | (SymInfo.Sym [] [lo] hi) => (do let __k_if_23 ← (do let __k_sc_22 ← (do let __k_sc_19 ← (if (!(KayoSet.contains (th).funcs f)) then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_sc_19 then (do let __k_fl_20 ← (pure sorts); let __k_fi_21 ← (pure false); __k_fl_20.foldlM (fun b s => (if b then pure true else (pure (s == hi)))) __k_fi_21) else pure false); if __k_sc_22 then (KayoBody.lift (__kayo_fn_injective_head th f ([] : List KoreSort))) else pure false); if __k_if_23 then (do let __k_fl_24 ← (do let __k_k_26 ← (KayoBody.lift (__kayo_fn_sort_key lo)); pure (KayoMap.getOr us __k_k_26 ([] : List KorePattern))); let __k_fi_25 ← (pure acc); __k_fl_24.foldlM (fun a x => (KayoBody.lift (__kayo_fn_fc_add th a (KorePattern.App (KoreApp.App f ([] : List KoreSort) [x]))))) __k_fi_25) else (pure acc)) | (SymInfo.Sym [v] [(KoreSort.Var w)] hi) => (do let __k_if_33 ← (do let __k_sc_32 ← (do let __k_sc_31 ← (do let __k_sc_28 ← (do let __k_sc_27 ← (if (v == w) then (pure (!(KayoSet.contains (th).funcs f))) else pure false); if __k_sc_27 then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_sc_28 then (do let __k_fl_29 ← (pure sorts); let __k_fi_30 ← (pure false); __k_fl_29.foldlM (fun b s => (if b then pure true else (pure (s == hi)))) __k_fi_30) else pure false); if __k_sc_31 then (pure (__kayo_fn_ctors_rigid th)) else pure false); if __k_sc_32 then (pure (KayoSet.contains (th).ctors f)) else pure false); if __k_if_33 then (do let __k_fl_34 ← (pure (__kayo_fn_result_sorts th)); let __k_fi_35 ← (pure acc); __k_fl_34.foldlM (fun a lo => (if (lo == hi) then (pure a) else (do let __k_fl_36 ← (do let __k_k_38 ← (KayoBody.lift (__kayo_fn_sort_key lo)); pure (KayoMap.getOr us __k_k_38 ([] : List KorePattern))); let __k_fi_37 ← (pure a); __k_fl_36.foldlM (fun b x => (KayoBody.lift (__kayo_fn_fc_add th b (KorePattern.App (KoreApp.App f [lo] [x]))))) __k_fi_37))) __k_fi_35) else (pure acc)) | _ => (pure acc)))))))) __k_fi_16))) : KayoBody Unit Unit Empty (KayoMap String (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_fc_prepareIn where
  | call_fc_prepare (pol : SemPolicy) (eg : EGraph) (neg : Bool) (f : Fm)
inductive kayo_fc_prepareOut where
  | ret_fc_prepare : (EGraph × Fm) → kayo_fc_prepareOut
abbrev __kayo_req_fc_prepare {ε : Type} (pol : SemPolicy) (eg : EGraph) (neg : Bool) (f : Fm) : KayoBody kayo_fc_prepareIn kayo_fc_prepareOut ε (EGraph × Fm) :=
  KayoBody.bind (KayoBody.request (.call_fc_prepare pol eg neg f)) fun
    | .ret_fc_prepare v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_prepare (pol : SemPolicy) (eg : EGraph) (neg : Bool) (f : Fm) : KayoBody kayo_fc_prepareIn kayo_fc_prepareOut Empty (EGraph × Fm) :=
  (match f with | (Fm.True ) => (do let __k_t2_0 ← (if neg then (pure Fm.False) else (pure Fm.True)); pure (eg, __k_t2_0)) | (Fm.False ) => (do let __k_t2_1 ← (if neg then (pure Fm.True) else (pure Fm.False)); pure (eg, __k_t2_1)) | (Fm.Neg x) => ((__kayo_req_fc_prepare pol eg (!neg) x)) | (Fm.All xs) => (do let __k_lv_11 ← (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure (eg, ([] : List Fm))); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_4 ← (pure __fold_acc); (let __k_p1_9 := (__k_lv_4).1; let __k_p2_10 := (__k_lv_4).2; (let e := __k_p1_9; (let acc := __k_p2_10; (let x := __fold_elem; (do let __k_lv_6 ← ((__kayo_req_fc_prepare pol e neg x)); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let e2 := __k_p1_7; (let y := __k_p2_8; (pure (e2, (acc ++ [y]))))))))))))) __k_fi_3); (let __k_p1_13 := (__k_lv_11).1; let __k_p2_14 := (__k_lv_11).2; (let eg1 := __k_p1_13; (let ys := __k_p2_14; (do let __k_t2_12 ← (if neg then (pure (Fm.Any ys)) else (pure (Fm.All ys))); pure (eg1, __k_t2_12)))))) | (Fm.Any xs) => (do let __k_lv_24 ← (do let __k_fl_15 ← (pure xs); let __k_fi_16 ← (pure (eg, ([] : List Fm))); __k_fl_15.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_17 ← (pure __fold_acc); (let __k_p1_22 := (__k_lv_17).1; let __k_p2_23 := (__k_lv_17).2; (let e := __k_p1_22; (let acc := __k_p2_23; (let x := __fold_elem; (do let __k_lv_19 ← ((__kayo_req_fc_prepare pol e neg x)); (let __k_p1_20 := (__k_lv_19).1; let __k_p2_21 := (__k_lv_19).2; (let e2 := __k_p1_20; (let y := __k_p2_21; (pure (e2, (acc ++ [y]))))))))))))) __k_fi_16); (let __k_p1_26 := (__k_lv_24).1; let __k_p2_27 := (__k_lv_24).2; (let eg1 := __k_p1_26; (let ys := __k_p2_27; (do let __k_t2_25 ← (if neg then (pure (Fm.All ys)) else (pure (Fm.Any ys))); pure (eg1, __k_t2_25)))))) | (Fm.Same a b) => (do let __k_lv_28 ← (KayoBody.lift (__kayo_fn_eg_intern pol eg a)); (let __k_p1_33 := (__k_lv_28).1; let __k_p2_34 := (__k_lv_28).2; (let eg1 := __k_p1_33; (let ia := __k_p2_34; (do let __k_lv_29 ← (KayoBody.lift (__kayo_fn_eg_intern pol eg1 b)); (let __k_p1_31 := (__k_lv_29).1; let __k_p2_32 := (__k_lv_29).2; (let eg2 := __k_p1_31; (let ib := __k_p2_32; (do let __k_t2_30 ← (if neg then (pure (Fm.Neg (Fm.SameId ia ib))) else (pure (Fm.SameId ia ib))); pure (eg2, __k_t2_30)))))))))) | _ => (do let __k_t2_35 ← (if neg then (pure (Fm.Neg f)) else (pure f)); pure (eg, __k_t2_35)))
def kayo_fc_prepare_body : kayo_fc_prepareIn → KayoBody kayo_fc_prepareIn kayo_fc_prepareOut Empty kayo_fc_prepareOut
  | .call_fc_prepare pol eg neg f => do let v ← __kayo_body_fc_prepare pol eg neg f; pure (.ret_fc_prepare v)
def kayo_fc_prepare_step (r : kayo_fc_prepareIn → Outcome kayo_fc_prepareOut) (s : kayo_fc_prepareIn) := (kayo_fc_prepare_body s).run r
theorem kayo_fc_prepare_fuel_mono : FuelMono (runFuel kayo_fc_prepare_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_prepare_body)
def __kayo_fn_fc_prepare_fuel (fuel : Nat) (pol : SemPolicy) (eg : EGraph) (neg : Bool) (f : Fm) : Outcome (EGraph × Fm) := do
  match ← runFuel kayo_fc_prepare_step fuel (.call_fc_prepare pol eg neg f) with
  | .ret_fc_prepare v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_prepare := @__kayo_fn_fc_prepare_fuel
def __kayo_fn_fc_prepare (pol : SemPolicy) (eg : EGraph) (neg : Bool) (f : Fm) : Outcome (EGraph × Fm) := __kayo_fn_fc_prepare_fuel defaultFuel pol eg neg f
end
def __kayo_fn_fc_put (v : KoreElemVar) (x : KorePattern) (body : KorePattern) : Outcome KorePattern :=
  ((do let __k_lv_0 ← (pure v); (match __k_lv_0 with | KoreElemVar.ElemVar __k_cv_3 __k_cv_4 => (let n := __k_cv_3; (let s := __k_cv_4; (do let __k_arg_2 ← (do let __k_k_1 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) __k_k_1 x)); KayoBody.lift (__kayo_fn_replace_vars __k_arg_2 body)))))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_fc_somewhereIn where
  | call_fc_somewhere (q : KorePattern)
inductive kayo_fc_somewhereOut where
  | ret_fc_somewhere : KorePattern → kayo_fc_somewhereOut
abbrev __kayo_req_fc_somewhere {ε : Type} (q : KorePattern) : KayoBody kayo_fc_somewhereIn kayo_fc_somewhereOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_fc_somewhere q)) fun
    | .ret_fc_somewhere v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_somewhere (q : KorePattern) : KayoBody kayo_fc_somewhereIn kayo_fc_somewhereOut Empty KorePattern :=
  (match q with | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_fc_put (KoreElemVar.ElemVar n s) (KorePattern.ElemVar (KoreElemVar.ElemVar "#some" s)) x)); (__kayo_req_fc_somewhere __k_arg_0)) | (KorePattern.And s xs) => (do let __k_ca_5 ← (do let __k_fl_1 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_4 ← ((__kayo_req_fc_somewhere x)); pure (Option.some __k_item_4))))); pure (KorePattern.And s __k_ca_5)) | (KorePattern.Ceil a r x) => (do let __k_ca_6 ← ((__kayo_req_fc_somewhere x)); pure (KorePattern.Ceil a r __k_ca_6)) | _ => (pure q))
def kayo_fc_somewhere_body : kayo_fc_somewhereIn → KayoBody kayo_fc_somewhereIn kayo_fc_somewhereOut Empty kayo_fc_somewhereOut
  | .call_fc_somewhere q => do let v ← __kayo_body_fc_somewhere q; pure (.ret_fc_somewhere v)
def kayo_fc_somewhere_step (r : kayo_fc_somewhereIn → Outcome kayo_fc_somewhereOut) (s : kayo_fc_somewhereIn) := (kayo_fc_somewhere_body s).run r
theorem kayo_fc_somewhere_fuel_mono : FuelMono (runFuel kayo_fc_somewhere_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_somewhere_body)
def __kayo_fn_fc_somewhere_fuel (fuel : Nat) (q : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_fc_somewhere_step fuel (.call_fc_somewhere q) with
  | .ret_fc_somewhere v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_somewhere := @__kayo_fn_fc_somewhere_fuel
def __kayo_fn_fc_somewhere (q : KorePattern) : Outcome KorePattern := __kayo_fn_fc_somewhere_fuel defaultFuel q
end
@[expose] section
inductive kayo_fc_partsIn where
  | call_fc_parts (p : KorePattern)
inductive kayo_fc_partsOut where
  | ret_fc_parts : (Option (KorePattern × (List (KorePattern × KorePattern)))) → kayo_fc_partsOut
abbrev __kayo_req_fc_parts {ε : Type} (p : KorePattern) : KayoBody kayo_fc_partsIn kayo_fc_partsOut ε (Option (KorePattern × (List (KorePattern × KorePattern)))) :=
  KayoBody.bind (KayoBody.request (.call_fc_parts p)) fun
    | .ret_fc_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_parts (p : KorePattern) : KayoBody kayo_fc_partsIn kayo_fc_partsOut Empty (Option (KorePattern × (List (KorePattern × KorePattern)))) :=
  (match p with | (KorePattern.And _ (x :: ys)) => (do let __k_if_2 ← (do let __k_fl_0 ← (pure ys); let __k_fi_1 ← (KayoBody.lift (__kayo_fn_fc_term x)); __k_fl_0.foldlM (fun acc y => (if acc then (KayoBody.lift (__kayo_fn_fc_term y)) else pure false)) __k_fi_1); if __k_if_2 then (do let __k_arg_7 ← (do let __k_t2_6 ← (do let __k_fl_3 ← (pure ys); kayoFilterMapGather (β := (KorePattern × KorePattern)) __k_fl_3 (fun __fold_el_1 => (let y := __fold_el_1; (pure (Option.some (x, y)))))); pure (x, __k_t2_6)); pure (Option.some __k_arg_7)) else (pure Option.none)) | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_scrut_12 ← (do let __k_fl_8 ← (pure ps); let __k_fi_9 ← (pure (Option.some (([] : List KorePattern), ([] : List (KorePattern × KorePattern))))); __k_fl_8.foldlM (fun acc x => (do let __k_scrut_11 ← (do let __k_t2_10 ← ((__kayo_req_fc_parts x)); pure (acc, __k_t2_10)); (match __k_scrut_11 with | ((Option.some (qs, es)), (Option.some (q, more))) => (pure (Option.some ((qs ++ [q]), (es ++ more)))) | _ => (pure Option.none)))) __k_fi_9); (match __k_scrut_12 with | (Option.some (qs, es)) => (pure (Option.some ((KorePattern.App (KoreApp.App f ss qs)), es))) | Option.none => (pure Option.none))) | _ => (do let __k_if_13 ← (KayoBody.lift (__kayo_fn_fc_term p)); if __k_if_13 then (pure (Option.some (p, ([] : List (KorePattern × KorePattern))))) else (pure Option.none)))
def kayo_fc_parts_body : kayo_fc_partsIn → KayoBody kayo_fc_partsIn kayo_fc_partsOut Empty kayo_fc_partsOut
  | .call_fc_parts p => do let v ← __kayo_body_fc_parts p; pure (.ret_fc_parts v)
def kayo_fc_parts_step (r : kayo_fc_partsIn → Outcome kayo_fc_partsOut) (s : kayo_fc_partsIn) := (kayo_fc_parts_body s).run r
theorem kayo_fc_parts_fuel_mono : FuelMono (runFuel kayo_fc_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_parts_body)
def __kayo_fn_fc_parts_fuel (fuel : Nat) (p : KorePattern) : Outcome (Option (KorePattern × (List (KorePattern × KorePattern)))) := do
  match ← runFuel kayo_fc_parts_step fuel (.call_fc_parts p) with
  | .ret_fc_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_parts := @__kayo_fn_fc_parts_fuel
def __kayo_fn_fc_parts (p : KorePattern) : Outcome (Option (KorePattern × (List (KorePattern × KorePattern)))) := __kayo_fn_fc_parts_fuel defaultFuel p
end
@[expose] section
inductive kayo_fc_evalIn where
  | call_fc_eval (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) («at» : (Option KorePattern)) (p : KorePattern)
  | call_fc_meets (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern))
inductive kayo_fc_evalOut where
  | ret_fc_eval : Fm → kayo_fc_evalOut
  | ret_fc_meets : Fm → kayo_fc_evalOut
abbrev __kayo_req_fc_eval {ε : Type} (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) («at» : (Option KorePattern)) (p : KorePattern) : KayoBody kayo_fc_evalIn kayo_fc_evalOut ε Fm :=
  KayoBody.bind (KayoBody.request (.call_fc_eval th us pos path «at» p)) fun
    | .ret_fc_eval v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_fc_meets {ε : Type} (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) : KayoBody kayo_fc_evalIn kayo_fc_evalOut ε Fm :=
  KayoBody.bind (KayoBody.request (.call_fc_meets th us pos path p xs)) fun
    | .ret_fc_meets v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_eval (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) («at» : (Option KorePattern)) (p : KorePattern) : KayoBody kayo_fc_evalIn kayo_fc_evalOut Empty Fm :=
  (do let __k_lv_1 ← (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_is_predicate p)); if __k_if_0 then (pure Option.none) else (pure «at»)); (let «at» := __k_lv_1; (match p with | (KorePattern.Top _) => (pure Fm.True) | (KorePattern.Bottom _) => (pure Fm.False) | (KorePattern.Not _ y) => (do let __k_ca_2 ← ((__kayo_req_fc_eval th us (!pos) path «at» y)); pure (Fm.Neg __k_ca_2)) | (KorePattern.And _ ys) => (do let __k_lv_11 ← (do let __k_fl_3 ← (pure ys); let __k_fi_4 ← (pure (([] : List Fm), path)); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_5 ← (pure __fold_acc); (let __k_p1_9 := (__k_lv_5).1; let __k_p2_10 := (__k_lv_5).2; (let acc := __k_p1_9; (let step := __k_p2_10; (let y := __fold_elem; (do let __k_t1_8 ← (do let __k_e_7 ← ((__kayo_req_fc_eval th us pos step «at» y)); pure (acc ++ [__k_e_7])); pure (__k_t1_8, (KayoConcat.kConcat step "a"))))))))) __k_fi_4); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let out := __k_p1_12; (pure (Fm.All out))))) | (KorePattern.Or _ ys) => (do let __k_lv_22 ← (do let __k_fl_14 ← (pure ys); let __k_fi_15 ← (pure (([] : List Fm), path)); __k_fl_14.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_16 ← (pure __fold_acc); (let __k_p1_20 := (__k_lv_16).1; let __k_p2_21 := (__k_lv_16).2; (let acc := __k_p1_20; (let step := __k_p2_21; (let y := __fold_elem; (do let __k_t1_19 ← (do let __k_e_18 ← ((__kayo_req_fc_eval th us pos step «at» y)); pure (acc ++ [__k_e_18])); pure (__k_t1_19, (KayoConcat.kConcat step "o"))))))))) __k_fi_15); (let __k_p1_23 := (__k_lv_22).1; let __k_p2_24 := (__k_lv_22).2; (let out := __k_p1_23; (pure (Fm.Any out))))) | (KorePattern.Implies _ y z) => (do let __k_ca_28 ← (do let __k_el_26 ← (do let __k_ca_25 ← ((__kayo_req_fc_eval th us (!pos) (KayoConcat.kConcat path "l") «at» y)); pure (Fm.Neg __k_ca_25)); let __k_el_27 ← ((__kayo_req_fc_eval th us pos (KayoConcat.kConcat path "r") «at» z)); pure [__k_el_26, __k_el_27]); pure (Fm.Any __k_ca_28)) | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) y) => (let v := (KoreElemVar.ElemVar n s); (if pos then (do let __k_arg_30 ← (KayoBody.lift (__kayo_fn_fc_put v (KorePattern.ElemVar (KoreElemVar.ElemVar (KayoConcat.kConcat (KayoConcat.kConcat "#" path) n) s)) y)); (__kayo_req_fc_eval th us pos (KayoConcat.kConcat path "e") «at» __k_arg_30)) else (do let __k_lv_41 ← (do let __k_fl_31 ← (do let __k_k_33 ← (KayoBody.lift (__kayo_fn_sort_key s)); pure (KayoMap.getOr us __k_k_33 ([] : List KorePattern))); let __k_fi_32 ← (pure (([] : List Fm), (KayoConcat.kConcat path "u"))); __k_fl_31.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_34 ← (pure __fold_acc); (let __k_p1_39 := (__k_lv_34).1; let __k_p2_40 := (__k_lv_34).2; (let acc := __k_p1_39; (let step := __k_p2_40; (let u := __fold_elem; (do let __k_t1_38 ← (do let __k_e_37 ← (do let __k_arg_36 ← (KayoBody.lift (__kayo_fn_fc_put v u y)); (__kayo_req_fc_eval th us pos step «at» __k_arg_36)); pure (acc ++ [__k_e_37])); pure (__k_t1_38, (KayoConcat.kConcat step "u"))))))))) __k_fi_32); (let __k_p1_42 := (__k_lv_41).1; let __k_p2_43 := (__k_lv_41).2; (let out := __k_p1_42; (pure (Fm.Any out))))))) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) y) => (let v := (KoreElemVar.ElemVar n s); (if pos then (do let __k_lv_55 ← (do let __k_fl_45 ← (do let __k_k_47 ← (KayoBody.lift (__kayo_fn_sort_key s)); pure (KayoMap.getOr us __k_k_47 ([] : List KorePattern))); let __k_fi_46 ← (pure (([] : List Fm), (KayoConcat.kConcat path "u"))); __k_fl_45.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_48 ← (pure __fold_acc); (let __k_p1_53 := (__k_lv_48).1; let __k_p2_54 := (__k_lv_48).2; (let acc := __k_p1_53; (let step := __k_p2_54; (let u := __fold_elem; (do let __k_t1_52 ← (do let __k_e_51 ← (do let __k_arg_50 ← (KayoBody.lift (__kayo_fn_fc_put v u y)); (__kayo_req_fc_eval th us pos step «at» __k_arg_50)); pure (acc ++ [__k_e_51])); pure (__k_t1_52, (KayoConcat.kConcat step "u"))))))))) __k_fi_46); (let __k_p1_56 := (__k_lv_55).1; let __k_p2_57 := (__k_lv_55).2; (let out := __k_p1_56; (pure (Fm.All out))))) else (do let __k_arg_58 ← (KayoBody.lift (__kayo_fn_fc_put v (KorePattern.ElemVar (KoreElemVar.ElemVar (KayoConcat.kConcat (KayoConcat.kConcat "#" path) n) s)) y)); (__kayo_req_fc_eval th us pos (KayoConcat.kConcat path "f") «at» __k_arg_58)))) | _ => (match «at» with | (Option.some x) => (do let __k_scrut_59 ← (KayoBody.lift (__kayo_fn_fc_parts p)); (match __k_scrut_59 with | (Option.some (q, es)) => (do let __k_if_69 ← (do let __k_sc_61 ← (do let __k_sc_60 ← (KayoBody.lift (__kayo_fn_fc_one th x)); if __k_sc_60 then (KayoBody.lift (__kayo_fn_fc_one th q)) else pure false); if __k_sc_61 then (do let __k_fl_62 ← (pure es); let __k_fi_63 ← (pure true); __k_fl_62.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_65 ← (pure __fold_elem); (let __k_p1_67 := (__k_lv_65).1; let __k_p2_68 := (__k_lv_65).2; (let a := __k_p1_67; (let b := __k_p2_68; (do let __k_sc_66 ← (if acc then (KayoBody.lift (__kayo_fn_fc_one th a)) else pure false); if __k_sc_66 then (KayoBody.lift (__kayo_fn_fc_one th b)) else pure false))))))) __k_fi_63) else pure false); if __k_if_69 then (do let __k_ca_78 ← (do let __k_l_76 ← (do let __k_fl_70 ← (pure es); kayoFilterMapGather (β := Fm) __k_fl_70 (fun __fold_el_1 => (do let __k_lv_72 ← (pure __fold_el_1); (let __k_p1_74 := (__k_lv_72).1; let __k_p2_75 := (__k_lv_72).2; (let a := __k_p1_74; (let b := __k_p2_75; (do let __k_item_73 ← (if (a == b) then (pure Fm.True) else (pure (Fm.Same a b))); pure (Option.some __k_item_73)))))))); let __k_e_77 ← (if (x == q) then (pure Fm.True) else (pure (Fm.Same x q))); pure (__k_l_76 ++ [__k_e_77])); pure (Fm.All __k_ca_78)) else (do let __k_ca_82 ← (do let __k_a_80 ← (do let __k_a_79 ← (KayoBody.lift (__kayo_fn_print_pat x)); pure (KayoConcat.kConcat __k_a_79 " in ")); let __k_b_81 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (KayoConcat.kConcat __k_a_80 __k_b_81)); pure (Fm.Free __k_ca_82))) | Option.none => (do let __k_ca_86 ← (do let __k_a_84 ← (do let __k_a_83 ← (KayoBody.lift (__kayo_fn_print_pat x)); pure (KayoConcat.kConcat __k_a_83 " in ")); let __k_b_85 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (KayoConcat.kConcat __k_a_84 __k_b_85)); pure (Fm.Free __k_ca_86)))) | Option.none => (match p with | (KorePattern.Equals _ _ x y) => (do let __k_if_88 ← (do let __k_sc_87 ← (KayoBody.lift (__kayo_fn_fc_term x)); if __k_sc_87 then (KayoBody.lift (__kayo_fn_fc_term y)) else pure false); if __k_if_88 then (if (x == y) then (pure Fm.True) else (pure (Fm.Same x y))) else (do let __k_ca_89 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (Fm.Free __k_ca_89))) | (KorePattern.In _ _ x y) => ((__kayo_req_fc_meets th us pos path p [x, y])) | (KorePattern.Ceil _ _ (KorePattern.And _ xs)) => ((__kayo_req_fc_meets th us pos path p xs)) | (KorePattern.Ceil _ _ x) => (do let __k_if_91 ← (do let __k_sc_90 ← (KayoBody.lift (__kayo_fn_fc_term x)); if __k_sc_90 then (KayoBody.lift (__kayo_fn_fc_one th x)) else pure false); if __k_if_91 then (pure Fm.True) else (do let __k_ca_92 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (Fm.Free __k_ca_92))) | _ => (do let __k_ca_93 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (Fm.Free __k_ca_93)))))))
def __kayo_body_fc_meets (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) : KayoBody kayo_fc_evalIn kayo_fc_evalOut Empty Fm :=
  (do let __k_scrut_5 ← (do let __k_fl_0 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_keep_4 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_fc_term x)); if __k_sc_3 then (KayoBody.lift (__kayo_fn_fc_one th x)) else pure false); pure (if __k_keep_4 then Option.some __fold_el_1 else Option.none))))); (match __k_scrut_5 with | (x :: _) => (do let __k_lv_17 ← (do let __k_fl_6 ← (pure xs); let __k_fi_7 ← (pure (([] : List Fm), (path, false))); __k_fl_6.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_8 ← (pure __fold_acc); (let __k_p1_13 := (__k_lv_8).1; let __k_p2_14 := (__k_lv_8).2; (let acc := __k_p1_13; (let __k_p1_15 := (__k_p2_14).1; let __k_p2_16 := (__k_p2_14).2; (let step := __k_p1_15; (let done := __k_p2_16; (let y := __fold_elem; (do let __k_if_10 ← (if (!done) then (pure (y == x)) else pure false); if __k_if_10 then (pure (acc, (step, true))) else (do let __k_t1_12 ← (do let __k_e_11 ← ((__kayo_req_fc_eval th us pos step (Option.some x) y)); pure (acc ++ [__k_e_11])); pure (__k_t1_12, ((KayoConcat.kConcat step "m"), done)))))))))))) __k_fi_7); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let out := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (pure (Fm.All out)))))) | [] => (do let __k_ca_22 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (Fm.Free __k_ca_22))))
def kayo_fc_eval_body : kayo_fc_evalIn → KayoBody kayo_fc_evalIn kayo_fc_evalOut Empty kayo_fc_evalOut
  | .call_fc_eval th us pos path «at» p => do let v ← __kayo_body_fc_eval th us pos path «at» p; pure (.ret_fc_eval v)
  | .call_fc_meets th us pos path p xs => do let v ← __kayo_body_fc_meets th us pos path p xs; pure (.ret_fc_meets v)
def kayo_fc_eval_step (r : kayo_fc_evalIn → Outcome kayo_fc_evalOut) (s : kayo_fc_evalIn) := (kayo_fc_eval_body s).run r
theorem kayo_fc_eval_fuel_mono : FuelMono (runFuel kayo_fc_eval_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_eval_body)
theorem kayo_fc_eval_step_eq (__r : kayo_fc_evalIn → Outcome kayo_fc_evalOut) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) («at» : (Option KorePattern)) (p : KorePattern) :
    kayo_fc_eval_step __r (.call_fc_eval th us pos path «at» p) =
      KayoProg.run (do let v ← __kayo_body_fc_eval th us pos path «at» p; pure (.ret_fc_eval v)) __r := rfl
abbrev kayo_fc_meetsIn := kayo_fc_evalIn
abbrev kayo_fc_meetsOut := kayo_fc_evalOut
abbrev kayo_fc_meets_step := kayo_fc_eval_step
theorem kayo_fc_meets_fuel_mono : FuelMono (runFuel kayo_fc_meets_step) := kayo_fc_eval_fuel_mono
theorem kayo_fc_meets_step_eq (__r : kayo_fc_evalIn → Outcome kayo_fc_evalOut) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) :
    kayo_fc_meets_step __r (.call_fc_meets th us pos path p xs) =
      KayoProg.run (do let v ← __kayo_body_fc_meets th us pos path p xs; pure (.ret_fc_meets v)) __r := rfl
def __kayo_fn_fc_eval_fuel (fuel : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) («at» : (Option KorePattern)) (p : KorePattern) : Outcome Fm := do
  match ← runFuel kayo_fc_eval_step fuel (.call_fc_eval th us pos path «at» p) with
  | .ret_fc_eval v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_eval := @__kayo_fn_fc_eval_fuel
def __kayo_fn_fc_eval (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) («at» : (Option KorePattern)) (p : KorePattern) : Outcome Fm := __kayo_fn_fc_eval_fuel defaultFuel th us pos path «at» p
def __kayo_fn_fc_meets_fuel (fuel : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) : Outcome Fm := do
  match ← runFuel kayo_fc_eval_step fuel (.call_fc_meets th us pos path p xs) with
  | .ret_fc_meets v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_meets := @__kayo_fn_fc_meets_fuel
def __kayo_fn_fc_meets (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) : Outcome Fm := __kayo_fn_fc_meets_fuel defaultFuel th us pos path p xs
end
@[expose] section
inductive kayo_fc_open_bodyIn where
  | call_fc_open_body (p : KorePattern)
inductive kayo_fc_open_bodyOut where
  | ret_fc_open_body : KorePattern → kayo_fc_open_bodyOut
abbrev __kayo_req_fc_open_body {ε : Type} (p : KorePattern) : KayoBody kayo_fc_open_bodyIn kayo_fc_open_bodyOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_fc_open_body p)) fun
    | .ret_fc_open_body v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_open_body (p : KorePattern) : KayoBody kayo_fc_open_bodyIn kayo_fc_open_bodyOut Empty KorePattern :=
  (match p with | (KorePattern.Forall (KoreSort.Var "R") _ x) => ((__kayo_req_fc_open_body x)) | _ => (pure p))
def kayo_fc_open_body_body : kayo_fc_open_bodyIn → KayoBody kayo_fc_open_bodyIn kayo_fc_open_bodyOut Empty kayo_fc_open_bodyOut
  | .call_fc_open_body p => do let v ← __kayo_body_fc_open_body p; pure (.ret_fc_open_body v)
def kayo_fc_open_body_step (r : kayo_fc_open_bodyIn → Outcome kayo_fc_open_bodyOut) (s : kayo_fc_open_bodyIn) := (kayo_fc_open_body_body s).run r
theorem kayo_fc_open_body_fuel_mono : FuelMono (runFuel kayo_fc_open_body_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_open_body_body)
def __kayo_fn_fc_open_body_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_fc_open_body_step fuel (.call_fc_open_body p) with
  | .ret_fc_open_body v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_open_body := @__kayo_fn_fc_open_body_fuel
def __kayo_fn_fc_open_body (p : KorePattern) : Outcome KorePattern := __kayo_fn_fc_open_body_fuel defaultFuel p
end
@[expose] section
inductive kayo_fc_widthIn where
  | call_fc_width (p : KorePattern) (us : (KayoMap String (List KorePattern)))
inductive kayo_fc_widthOut where
  | ret_fc_width : Int → kayo_fc_widthOut
abbrev __kayo_req_fc_width {ε : Type} (p : KorePattern) (us : (KayoMap String (List KorePattern))) : KayoBody kayo_fc_widthIn kayo_fc_widthOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_fc_width p us)) fun
    | .ret_fc_width v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_width (p : KorePattern) (us : (KayoMap String (List KorePattern))) : KayoBody kayo_fc_widthIn kayo_fc_widthOut Empty Int :=
  (match p with | (KorePattern.Forall _ (KoreElemVar.ElemVar _ s) x) => (do let __k_a_3 ← (do let __k_w0_2 ← (do let __k_l_1 ← (do let __k_k_0 ← (KayoBody.lift (__kayo_fn_sort_key s)); pure (KayoMap.getOr us __k_k_0 ([] : List KorePattern))); pure (UInt64.ofNat (__k_l_1).length)); pure (Int.ofNat __k_w0_2.toNat)); let __k_b_4 ← ((__kayo_req_fc_width x us)); KayoLift.kLift (KayoInt.kMul __k_a_3 __k_b_4)) | (KorePattern.Exists _ (KoreElemVar.ElemVar _ s) x) => (do let __k_a_9 ← (do let __k_a_8 ← (do let __k_w0_7 ← (do let __k_l_6 ← (do let __k_k_5 ← (KayoBody.lift (__kayo_fn_sort_key s)); pure (KayoMap.getOr us __k_k_5 ([] : List KorePattern))); pure (UInt64.ofNat (__k_l_6).length)); pure (Int.ofNat __k_w0_7.toNat)); KayoLift.kLift (KayoInt.kAdd __k_a_8 (1 : Int))); let __k_b_10 ← ((__kayo_req_fc_width x us)); KayoLift.kLift (KayoInt.kMul __k_a_9 __k_b_10)) | (KorePattern.App _) => (pure (1 : Int)) | _ => (do let __k_fl_11 ← (pure (__kayo_fn_direct_children p)); let __k_fi_12 ← (pure (1 : Int)); __k_fl_11.foldlM (fun acc x => (do let __k_lv_13 ← ((__kayo_req_fc_width x us)); (let n := __k_lv_13; (if (decide (n > acc)) then (pure n) else (pure acc))))) __k_fi_12))
def kayo_fc_width_body : kayo_fc_widthIn → KayoBody kayo_fc_widthIn kayo_fc_widthOut Empty kayo_fc_widthOut
  | .call_fc_width p us => do let v ← __kayo_body_fc_width p us; pure (.ret_fc_width v)
def kayo_fc_width_step (r : kayo_fc_widthIn → Outcome kayo_fc_widthOut) (s : kayo_fc_widthIn) := (kayo_fc_width_body s).run r
theorem kayo_fc_width_fuel_mono : FuelMono (runFuel kayo_fc_width_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_width_body)
def __kayo_fn_fc_width_fuel (fuel : Nat) (p : KorePattern) (us : (KayoMap String (List KorePattern))) : Outcome Int := do
  match ← runFuel kayo_fc_width_step fuel (.call_fc_width p us) with
  | .ret_fc_width v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_width := @__kayo_fn_fc_width_fuel
def __kayo_fn_fc_width (p : KorePattern) (us : (KayoMap String (List KorePattern))) : Outcome Int := __kayo_fn_fc_width_fuel defaultFuel p us
end
def __kayo_fn_fc_stated (th : Theory) (wide : (KayoMap String (List KorePattern))) (narrow : (KayoMap String (List KorePattern))) (ps : (List KorePattern)) : Outcome (List Fm) :=
  ((do let __k_lv_32 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (([] : List Fm), (0 : Int))); __k_fl_0.foldlM (fun __fold_acc_1 __fold_elem_1 => (do let __k_lv_2 ← (pure __fold_acc_1); (let __k_p1_30 := (__k_lv_2).1; let __k_p2_31 := (__k_lv_2).2; (let acc := __k_p1_30; (let n := __k_p2_31; (let p := __fold_elem_1; (let path := (KayoConcat.kConcat (toString (n : Int)) "x"); (do let __k_lv_7 ← (do let __k_if_6 ← (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_fc_width p wide)); pure (decide (__k_cmp_5 > (216 : Int)))); if __k_if_6 then (pure narrow) else (pure wide)); (let us := __k_lv_7; (do let __k_if_9 ← (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_fc_width p us)); pure (decide (__k_cmp_8 > (216 : Int)))); if __k_if_9 then (do let __k_t2_10 ← (KayoLift.kLift (KayoInt.kAdd n (1 : Int))); pure (acc, __k_t2_10)) else (do let __k_lv_11 ← (KayoBody.lift (__kayo_fn_fc_open_body p)); (let body := __k_lv_11; (do let __k_lv_28 ← (do let __k_if_12 ← (KayoBody.lift (__kayo_fn_is_predicate body)); if __k_if_12 then (do let __k_el_13 ← (KayoBody.lift (__kayo_fn_fc_eval th us true path Option.none p)); pure [__k_el_13]) else (do let __k_lv_15 ← (do let __k_scrut_14 ← (KayoBody.lift (__kayo_fn_result_in (th).syms body)); (match __k_scrut_14 with | (Option.some s) => (pure (Option.some s)) | Option.none => (pure (__kayo_fn_fc_body_sort body)))); (let rs := __k_lv_15; (match rs with | (Option.some s) => (do let __k_lv_25 ← (do let __k_fl_16 ← (do let __k_k_18 ← (KayoBody.lift (__kayo_fn_sort_key s)); pure (KayoMap.getOr us __k_k_18 ([] : List KorePattern))); let __k_fi_17 ← (pure (([] : List Fm), path)); __k_fl_16.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_19 ← (pure __fold_acc); (let __k_p1_23 := (__k_lv_19).1; let __k_p2_24 := (__k_lv_19).2; (let hs := __k_p1_23; (let step := __k_p2_24; (let x := __fold_elem; (do let __k_t1_22 ← (do let __k_e_21 ← (KayoBody.lift (__kayo_fn_fc_eval th us true step (Option.some x) p)); pure (hs ++ [__k_e_21])); pure (__k_t1_22, (KayoConcat.kConcat step "x"))))))))) __k_fi_17); (let __k_p1_26 := (__k_lv_25).1; let __k_p2_27 := (__k_lv_25).2; (let each := __k_p1_26; (pure each)))) | Option.none => (pure ([] : List Fm)))))); (let more := __k_lv_28; (do let __k_t2_29 ← (KayoLift.kLift (KayoInt.kAdd n (1 : Int))); pure ((acc ++ more), __k_t2_29)))))))))))))))) __k_fi_1); (let __k_p1_33 := (__k_lv_32).1; let __k_p2_34 := (__k_lv_32).2; (let out := __k_p1_33; (pure out)))) : KayoBody Unit Unit Empty (List Fm)).run (fun _ => .timeout)
def __kayo_fn_fc_setup (th : Theory) (extra : (List KorePattern)) : Outcome (SemPolicy × ((KayoMap String (List KorePattern)) × (EGraph × (List Fm)))) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_fc_axioms th)); (let axs := __k_lv_0; (do let __k_lv_6 ← (do let __k_fl_1 ← (pure (th).sentences); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let x := __fold_el_1; (match x with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_5 ← (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_rf_asserted body attrs)); if __k_sc_4 then (pure ((__kayo_fn_apart_heads body) != Option.none)) else pure false); if __k_if_5 then (pure (Option.some body)) else (pure Option.none)) | _ => (pure Option.none))))); (let aparts := __k_lv_6; (do let __k_lv_9 ← (do let __k_fl_7 ← (pure ((extra ++ axs) ++ aparts)); let __k_fi_8 ← (pure ([] : List KorePattern)); __k_fl_7.foldlM (fun acc p => (KayoBody.lift (__kayo_fn_fc_collect p true acc))) __k_fi_8); (let seeds := __k_lv_9; (do let __k_lv_12 ← (do let __k_fl_10 ← (pure seeds); let __k_fi_11 ← (pure (KayoMap.empty : KayoMap String (List KorePattern))); __k_fl_10.foldlM (fun m x => (KayoBody.lift (__kayo_fn_fc_add th m x))) __k_fi_11); (let us0 := __k_lv_12; (do let __k_lv_25 ← (do let __k_fl_13 ← (pure axs); let __k_fi_14 ← (pure ([] : List KoreSort)); __k_fl_13.foldlM (fun acc p => (do let __k_lv_19 ← (let __k_scrut_15 := (__kayo_fn_fc_body_sort p); (match __k_scrut_15 with | (Option.some s) => (do let __k_if_18 ← (do let __k_sc_16 ← (KayoBody.lift (__kayo_fn_is_predicate p)); if __k_sc_16 then pure true else (do let __k_nb_17 ← (KayoBody.lift (__kayo_fn_ground s)); pure (!__k_nb_17))); if __k_if_18 then (pure ([] : List KoreSort)) else (pure [s])) | Option.none => (pure ([] : List KoreSort)))); (let mine := __k_lv_19; (do let __k_fl_20 ← (KayoBody.lift (__kayo_fn_fc_all_vars p mine)); let __k_fi_21 ← (pure acc); __k_fl_20.foldlM (fun a s => (do let __k_if_24 ← (do let __k_fl_22 ← (pure a); let __k_fi_23 ← (pure false); __k_fl_22.foldlM (fun b t => (if b then pure true else (pure (t == s)))) __k_fi_23); if __k_if_24 then (pure a) else (pure (a ++ [s])))) __k_fi_21)))) __k_fi_14); (let sorts := __k_lv_25; (do let __k_lv_42 ← (match extra with | [q] => (do let __k_lv_35 ← (do let __k_fl_26 ← (do let __k_fl_28 ← (pure axs); let __k_fi_29 ← (KayoBody.lift (__kayo_fn_fc_all_vars q ([] : List KoreSort))); __k_fl_28.foldlM (fun acc p => (KayoBody.lift (__kayo_fn_fc_all_vars p acc))) __k_fi_29); kayoFilterMapGather (β := KoreSort) __k_fl_26 (fun __fold_el_4 => (let s := __fold_el_4; (do let __k_keep_34 ← (do let __k_sc_31 ← (KayoBody.lift (__kayo_fn_ground s)); if __k_sc_31 then (do let __k_cmp_33 ← (do let __k_k_32 ← (KayoBody.lift (__kayo_fn_sort_key s)); pure (KayoMap.getOr us0 __k_k_32 ([] : List KorePattern))); pure (__k_cmp_33 == ([] : List KorePattern))) else pure false); pure (if __k_keep_34 then Option.some __fold_el_4 else Option.none))))); (let bare_sorts := __k_lv_35; (do let __k_lv_41 ← (if (bare_sorts == ([] : List KoreSort)) then (pure us0) else (do let __k_fl_36 ← (do let __k_arg_38 ← (KayoBody.lift (__kayo_fn_fc_somewhere q)); KayoBody.lift (__kayo_fn_fc_collect __k_arg_38 false ([] : List KorePattern))); let __k_fi_37 ← (do let __k_fl_39 ← (pure bare_sorts); let __k_fi_40 ← (pure us0); __k_fl_39.foldlM (fun acc s => (KayoBody.lift (__kayo_fn_fc_add th acc (KorePattern.ElemVar (KoreElemVar.ElemVar "#some" s))))) __k_fi_40); __k_fl_36.foldlM (fun acc x => (KayoBody.lift (__kayo_fn_fc_add th acc x))) __k_fi_37)); (let inhab := __k_lv_41; (KayoBody.lift (__kayo_fn_fc_images th sorts inhab)))))) | _ => (KayoBody.lift (__kayo_fn_fc_images th sorts us0))); (let us1 := __k_lv_42; (do let __k_lv_45 ← (do let __k_fl_43 ← (KayoBody.lift (__kayo_fn_fc_stated th us1 us1 axs)); let __k_fi_44 ← (pure us1); __k_fl_43.foldlM (fun acc f => (KayoBody.lift (__kayo_fn_fc_fm_skolems th f acc))) __k_fi_44); (let us := __k_lv_45; (do let __k_lv_46 ← (KayoBody.lift (__kayo_fn_eg_policy_facts th)); (let pol := __k_lv_46; (do let __k_lv_56 ← (do let __k_fl_47 ← (KayoBody.lift (__kayo_fn_fc_stated th us us1 axs)); let __k_fi_48 ← (pure ((__kayo_fn_eg_empty ), ([] : List Fm))); __k_fl_47.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_49 ← (pure __fold_acc); (let __k_p1_54 := (__k_lv_49).1; let __k_p2_55 := (__k_lv_49).2; (let e := __k_p1_54; (let acc := __k_p2_55; (let f := __fold_elem; (do let __k_lv_51 ← (KayoBody.lift (__kayo_fn_fc_prepare pol e false f)); (let __k_p1_52 := (__k_lv_51).1; let __k_p2_53 := (__k_lv_51).2; (let e2 := __k_p1_52; (let f2 := __k_p2_53; (pure (e2, (acc ++ [f2]))))))))))))) __k_fi_48); (let __k_p1_57 := (__k_lv_56).1; let __k_p2_58 := (__k_lv_56).2; (let eg := __k_p1_57; (let fs := __k_p2_58; (pure (pol, (us, (eg, fs)))))))))))))))))))))))) : KayoBody Unit Unit Empty (SemPolicy × ((KayoMap String (List KorePattern)) × (EGraph × (List Fm))))).run (fun _ => .timeout)
@[expose] def __kayo_fn_void_facts (th : Theory) : Outcome Bool :=
  ((if (decide ((UInt64.ofNat ((th).sentences).length) <= (160 : UInt64))) then (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_fc_setup th ([] : List KorePattern))); (let __k_p1_4 := (__k_lv_0).1; let __k_p2_5 := (__k_lv_0).2; (let pol := __k_p1_4; (let __k_p1_6 := (__k_p2_5).1; let __k_p2_7 := (__k_p2_5).2; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let eg := __k_p1_8; (let fs := __k_p2_9; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_fc_refuted pol fs ({ eg := eg, props := (KayoMap.empty : KayoMap String Bool) } : Known) (160 : Int))); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let shut := __k_p1_2; (pure shut))))))))))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_entailed (th : Theory) (q : KorePattern) : Outcome (Option Bool) :=
  ((if (decide ((UInt64.ofNat ((th).sentences).length) > (160 : UInt64))) then (pure Option.none) else (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_fc_setup th [q])); (let __k_p1_19 := (__k_lv_0).1; let __k_p2_20 := (__k_lv_0).2; (let pol := __k_p1_19; (let __k_p1_21 := (__k_p2_20).1; let __k_p2_22 := (__k_p2_20).2; (let us := __k_p1_21; (let __k_p1_23 := (__k_p2_22).1; let __k_p2_24 := (__k_p2_22).2; (let eg := __k_p1_23; (let fs := __k_p2_24; (do let __k_lv_3 ← (do let __k_arg_2 ← (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_fc_eval th us false "q" Option.none q)); pure (Fm.Neg __k_ca_1)); KayoBody.lift (__kayo_fn_fc_prepare pol eg false __k_arg_2)); (let __k_p1_17 := (__k_lv_3).1; let __k_p2_18 := (__k_lv_3).2; (let eg_neg := __k_p1_17; (let f_neg := __k_p2_18; (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_fc_refuted pol (fs ++ [f_neg]) ({ eg := eg_neg, props := (KayoMap.empty : KayoMap String Bool) } : Known) (160 : Int))); (let __k_p1_15 := (__k_lv_4).1; let __k_p2_16 := (__k_lv_4).2; (let shut_neg := __k_p1_15; (if shut_neg then (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_fc_refuted pol fs ({ eg := eg, props := (KayoMap.empty : KayoMap String Bool) } : Known) (160 : Int))); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let shut_base := __k_p1_6; (if shut_base then (pure Option.none) else (pure (Option.some true)))))) else (do let __k_lv_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_fc_eval th us true "q" Option.none q)); KayoBody.lift (__kayo_fn_fc_prepare pol eg false __k_arg_8)); (let __k_p1_13 := (__k_lv_9).1; let __k_p2_14 := (__k_lv_9).2; (let eg_pos := __k_p1_13; (let f_pos := __k_p2_14; (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_fc_refuted pol (fs ++ [f_pos]) ({ eg := eg_pos, props := (KayoMap.empty : KayoMap String Bool) } : Known) (160 : Int))); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let shut_pos := __k_p1_11; (if shut_pos then (pure (Option.some false)) else (pure Option.none)))))))))))))))))))))))))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)

end KayoSpec
