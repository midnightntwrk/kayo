module
public import Spec.Types
public import Spec.Ast
public import Spec.Theory
public import Spec.Values
public import Spec.Normalize

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_ef_noted (k : String) (ks : (List String)) : (List String) :=
  Id.run ((do let __k_if_2 ← (do let __k_fl_0 ← (pure ks); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (pure (x == k)))) __k_fi_1); if __k_if_2 then (pure ks) else (pure (ks ++ [k]))) : Id (List String))
@[expose] section
inductive kayo_ef_bindersIn where
  | call_ef_binders (p : KorePattern) (acc : (List String))
inductive kayo_ef_bindersOut where
  | ret_ef_binders : (List String) → kayo_ef_bindersOut
abbrev __kayo_req_ef_binders {ε : Type} (p : KorePattern) (acc : (List String)) : KayoBody kayo_ef_bindersIn kayo_ef_bindersOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_ef_binders p acc)) fun
    | .ret_ef_binders v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ef_binders (p : KorePattern) (acc : (List String)) : KayoBody kayo_ef_bindersIn kayo_ef_bindersOut Empty (List String) :=
  (match p with | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__kayo_fn_ef_noted __k_arg_0 acc)); (__kayo_req_ef_binders x __k_arg_1)) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__kayo_fn_ef_noted __k_arg_2 acc)); (__kayo_req_ef_binders x __k_arg_3)) | _ => (do let __k_fl_4 ← (pure (__kayo_fn_direct_children p)); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun a x => ((__kayo_req_ef_binders x a))) __k_fi_5))
def kayo_ef_binders_body : kayo_ef_bindersIn → KayoBody kayo_ef_bindersIn kayo_ef_bindersOut Empty kayo_ef_bindersOut
  | .call_ef_binders p acc => do let v ← __kayo_body_ef_binders p acc; pure (.ret_ef_binders v)
def kayo_ef_binders_step (r : kayo_ef_bindersIn → Outcome kayo_ef_bindersOut) (s : kayo_ef_bindersIn) := (kayo_ef_binders_body s).run r
theorem kayo_ef_binders_fuel_mono : FuelMono (runFuel kayo_ef_binders_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ef_binders_body)
def __kayo_fn_ef_binders_fuel (fuel : Nat) (p : KorePattern) (acc : (List String)) : Outcome (List String) := do
  match ← runFuel kayo_ef_binders_step fuel (.call_ef_binders p acc) with
  | .ret_ef_binders v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ef_binders := @__kayo_fn_ef_binders_fuel
def __kayo_fn_ef_binders (p : KorePattern) (acc : (List String)) : Outcome (List String) := __kayo_fn_ef_binders_fuel defaultFuel p acc
end
@[expose] section
inductive kayo_ef_freeIn where
  | call_ef_free (p : KorePattern) (bound : (List String)) (acc : (List String))
inductive kayo_ef_freeOut where
  | ret_ef_free : (List String) → kayo_ef_freeOut
abbrev __kayo_req_ef_free {ε : Type} (p : KorePattern) (bound : (List String)) (acc : (List String)) : KayoBody kayo_ef_freeIn kayo_ef_freeOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_ef_free p bound acc)) fun
    | .ret_ef_free v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ef_free (p : KorePattern) (bound : (List String)) (acc : (List String)) : KayoBody kayo_ef_freeIn kayo_ef_freeOut Empty (List String) :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_if_3 ← (do let __k_fl_0 ← (pure bound); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun b x => (if b then pure true else (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (x == __k_cmp_2)))) __k_fi_1); if __k_if_3 then (pure acc) else (pure (__kayo_fn_ef_noted n acc))) | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_5 ← (do let __k_e_4 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (bound ++ [__k_e_4])); (__kayo_req_ef_free x __k_arg_5 acc)) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_7 ← (do let __k_e_6 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (bound ++ [__k_e_6])); (__kayo_req_ef_free x __k_arg_7 acc)) | _ => (do let __k_fl_8 ← (pure (__kayo_fn_direct_children p)); let __k_fi_9 ← (pure acc); __k_fl_8.foldlM (fun a x => ((__kayo_req_ef_free x bound a))) __k_fi_9))
def kayo_ef_free_body : kayo_ef_freeIn → KayoBody kayo_ef_freeIn kayo_ef_freeOut Empty kayo_ef_freeOut
  | .call_ef_free p bound acc => do let v ← __kayo_body_ef_free p bound acc; pure (.ret_ef_free v)
def kayo_ef_free_step (r : kayo_ef_freeIn → Outcome kayo_ef_freeOut) (s : kayo_ef_freeIn) := (kayo_ef_free_body s).run r
theorem kayo_ef_free_fuel_mono : FuelMono (runFuel kayo_ef_free_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ef_free_body)
def __kayo_fn_ef_free_fuel (fuel : Nat) (p : KorePattern) (bound : (List String)) (acc : (List String)) : Outcome (List String) := do
  match ← runFuel kayo_ef_free_step fuel (.call_ef_free p bound acc) with
  | .ret_ef_free v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ef_free := @__kayo_fn_ef_free_fuel
def __kayo_fn_ef_free (p : KorePattern) (bound : (List String)) (acc : (List String)) : Outcome (List String) := __kayo_fn_ef_free_fuel defaultFuel p bound acc
end
@[expose] section
inductive kayo_ef_numberIn where
  | call_ef_number (free : (List String)) (n : Int)
inductive kayo_ef_numberOut where
  | ret_ef_number : Int → kayo_ef_numberOut
abbrev __kayo_req_ef_number {ε : Type} (free : (List String)) (n : Int) : KayoBody kayo_ef_numberIn kayo_ef_numberOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_ef_number free n)) fun
    | .ret_ef_number v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ef_number (free : (List String)) (n : Int) : KayoBody kayo_ef_numberIn kayo_ef_numberOut Empty Int :=
  (do let __k_if_2 ← (do let __k_fl_0 ← (pure free); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (pure (x == (KayoConcat.kConcat "VarAlpha" (toString (n : Int))))))) __k_fi_1); if __k_if_2 then (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd n (1 : Int))); (__kayo_req_ef_number free __k_arg_3)) else (pure n))
def kayo_ef_number_body : kayo_ef_numberIn → KayoBody kayo_ef_numberIn kayo_ef_numberOut Empty kayo_ef_numberOut
  | .call_ef_number free n => do let v ← __kayo_body_ef_number free n; pure (.ret_ef_number v)
def kayo_ef_number_step (r : kayo_ef_numberIn → Outcome kayo_ef_numberOut) (s : kayo_ef_numberIn) := (kayo_ef_number_body s).run r
theorem kayo_ef_number_fuel_mono : FuelMono (runFuel kayo_ef_number_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ef_number_body)
def __kayo_fn_ef_number_fuel (fuel : Nat) (free : (List String)) (n : Int) : Outcome Int := do
  match ← runFuel kayo_ef_number_step fuel (.call_ef_number free n) with
  | .ret_ef_number v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ef_number := @__kayo_fn_ef_number_fuel
def __kayo_fn_ef_number (free : (List String)) (n : Int) : Outcome Int := __kayo_fn_ef_number_fuel defaultFuel free n
end
def __kayo_fn_ef_names (p : KorePattern) : Outcome (KayoMap String String) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_ef_free p ([] : List String) ([] : List String))); (let free := __k_lv_0; (do let __k_lv_9 ← (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_ef_binders p ([] : List String))); let __k_fi_2 ← (pure ((KayoMap.empty : KayoMap String String), (0 : Int))); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_3 ← (pure __fold_acc); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let m := __k_p1_7; (let n := __k_p2_8; (let k := __fold_elem; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_ef_number free n)); (let here := __k_lv_5; (do let __k_t2_6 ← (KayoLift.kLift (KayoInt.kAdd here (1 : Int))); pure ((KayoMap.insert m k (KayoConcat.kConcat "VarAlpha" (toString (here : Int)))), __k_t2_6)))))))))) __k_fi_2); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let names := __k_p1_10; (pure names)))))) : KayoBody Unit Unit Empty (KayoMap String String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_ef_renamedIn where
  | call_ef_renamed (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern)
inductive kayo_ef_renamedOut where
  | ret_ef_renamed : KorePattern → kayo_ef_renamedOut
abbrev __kayo_req_ef_renamed {ε : Type} (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern) : KayoBody kayo_ef_renamedIn kayo_ef_renamedOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_ef_renamed names bound p)) fun
    | .ret_ef_renamed v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ef_renamed (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern) : KayoBody kayo_ef_renamedIn kayo_ef_renamedOut Empty KorePattern :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_if_1 ← (do let __k_e_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoSet.contains bound __k_e_0)); if __k_if_1 then (do let __k_ca_4 ← (do let __k_ca_3 ← (do let __k_k_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.getOr names __k_k_2 n)); pure (KoreElemVar.ElemVar __k_ca_3 s)); pure (KorePattern.ElemVar __k_ca_4)) else (pure p)) | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_ca_10 ← (do let __k_ca_9 ← (do let __k_fl_5 ← (pure ps); let __k_fi_6 ← (pure ([] : List KorePattern)); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_8 ← ((__kayo_req_ef_renamed names bound x)); pure (__fold_acc_0 ++ [__k_e_8])))) __k_fi_6); pure (KoreApp.App f ss __k_ca_9)); pure (KorePattern.App __k_ca_10)) | (KorePattern.Not s x) => (do let __k_ca_11 ← ((__kayo_req_ef_renamed names bound x)); pure (KorePattern.Not s __k_ca_11)) | (KorePattern.And s xs) => (do let __k_ca_16 ← (do let __k_fl_12 ← (pure xs); let __k_fi_13 ← (pure ([] : List KorePattern)); __k_fl_12.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_15 ← ((__kayo_req_ef_renamed names bound x)); pure (__fold_acc_2 ++ [__k_e_15])))) __k_fi_13); pure (KorePattern.And s __k_ca_16)) | (KorePattern.Or s xs) => (do let __k_ca_21 ← (do let __k_fl_17 ← (pure xs); let __k_fi_18 ← (pure ([] : List KorePattern)); __k_fl_17.foldlM (fun __fold_acc_4 __fold_el_5 => (let x := __fold_el_5; (do let __k_e_20 ← ((__kayo_req_ef_renamed names bound x)); pure (__fold_acc_4 ++ [__k_e_20])))) __k_fi_18); pure (KorePattern.Or s __k_ca_21)) | (KorePattern.Implies s x y) => (do let __k_ca_22 ← ((__kayo_req_ef_renamed names bound x)); let __k_ca_23 ← ((__kayo_req_ef_renamed names bound y)); pure (KorePattern.Implies s __k_ca_22 __k_ca_23)) | (KorePattern.Iff s x y) => (do let __k_ca_24 ← ((__kayo_req_ef_renamed names bound x)); let __k_ca_25 ← ((__kayo_req_ef_renamed names bound y)); pure (KorePattern.Iff s __k_ca_24 __k_ca_25)) | (KorePattern.Exists s (KoreElemVar.ElemVar n t) x) => (do let __k_ca_28 ← (do let __k_ca_27 ← (do let __k_k_26 ← (KayoBody.lift (__kayo_fn_var_key n t)); pure (KayoMap.getOr names __k_k_26 n)); pure (KoreElemVar.ElemVar __k_ca_27 t)); let __k_ca_31 ← (do let __k_arg_30 ← (do let __k_e_29 ← (KayoBody.lift (__kayo_fn_var_key n t)); pure (KayoSet.insert bound __k_e_29)); (__kayo_req_ef_renamed names __k_arg_30 x)); pure (KorePattern.Exists s __k_ca_28 __k_ca_31)) | (KorePattern.Forall s (KoreElemVar.ElemVar n t) x) => (do let __k_ca_34 ← (do let __k_ca_33 ← (do let __k_k_32 ← (KayoBody.lift (__kayo_fn_var_key n t)); pure (KayoMap.getOr names __k_k_32 n)); pure (KoreElemVar.ElemVar __k_ca_33 t)); let __k_ca_37 ← (do let __k_arg_36 ← (do let __k_e_35 ← (KayoBody.lift (__kayo_fn_var_key n t)); pure (KayoSet.insert bound __k_e_35)); (__kayo_req_ef_renamed names __k_arg_36 x)); pure (KorePattern.Forall s __k_ca_34 __k_ca_37)) | (KorePattern.Ceil a r x) => (do let __k_ca_38 ← ((__kayo_req_ef_renamed names bound x)); pure (KorePattern.Ceil a r __k_ca_38)) | (KorePattern.Floor a r x) => (do let __k_ca_39 ← ((__kayo_req_ef_renamed names bound x)); pure (KorePattern.Floor a r __k_ca_39)) | (KorePattern.Equals a r x y) => (do let __k_ca_40 ← ((__kayo_req_ef_renamed names bound x)); let __k_ca_41 ← ((__kayo_req_ef_renamed names bound y)); pure (KorePattern.Equals a r __k_ca_40 __k_ca_41)) | (KorePattern.In a r x y) => (do let __k_ca_42 ← ((__kayo_req_ef_renamed names bound x)); let __k_ca_43 ← ((__kayo_req_ef_renamed names bound y)); pure (KorePattern.In a r __k_ca_42 __k_ca_43)) | (KorePattern.Next s x) => (do let __k_ca_44 ← ((__kayo_req_ef_renamed names bound x)); pure (KorePattern.Next s __k_ca_44)) | (KorePattern.Rewrites s x y) => (do let __k_ca_45 ← ((__kayo_req_ef_renamed names bound x)); let __k_ca_46 ← ((__kayo_req_ef_renamed names bound y)); pure (KorePattern.Rewrites s __k_ca_45 __k_ca_46)) | _ => (pure p))
def kayo_ef_renamed_body : kayo_ef_renamedIn → KayoBody kayo_ef_renamedIn kayo_ef_renamedOut Empty kayo_ef_renamedOut
  | .call_ef_renamed names bound p => do let v ← __kayo_body_ef_renamed names bound p; pure (.ret_ef_renamed v)
def kayo_ef_renamed_step (r : kayo_ef_renamedIn → Outcome kayo_ef_renamedOut) (s : kayo_ef_renamedIn) := (kayo_ef_renamed_body s).run r
theorem kayo_ef_renamed_fuel_mono : FuelMono (runFuel kayo_ef_renamed_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ef_renamed_body)
def __kayo_fn_ef_renamed_fuel (fuel : Nat) (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_ef_renamed_step fuel (.call_ef_renamed names bound p) with
  | .ret_ef_renamed v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ef_renamed := @__kayo_fn_ef_renamed_fuel
def __kayo_fn_ef_renamed (names : (KayoMap String String)) (bound : (KayoSet String)) (p : KorePattern) : Outcome KorePattern := __kayo_fn_ef_renamed_fuel defaultFuel names bound p
end
@[expose] def __kayo_fn_alpha_form (p : KorePattern) : Outcome KorePattern :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_ef_names p)); (let names := __k_lv_0; (if (names == (KayoMap.empty : KayoMap String String)) then (pure p) else (KayoBody.lift (__kayo_fn_ef_renamed names (KayoSet.empty : KayoSet String) p))))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_ef_leavesIn where
  | call_ef_leaves (conj : Bool) (s : KoreSort) (p : KorePattern)
inductive kayo_ef_leavesOut where
  | ret_ef_leaves : (List KorePattern) → kayo_ef_leavesOut
abbrev __kayo_req_ef_leaves {ε : Type} (conj : Bool) (s : KoreSort) (p : KorePattern) : KayoBody kayo_ef_leavesIn kayo_ef_leavesOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_ef_leaves conj s p)) fun
    | .ret_ef_leaves v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ef_leaves (conj : Bool) (s : KoreSort) (p : KorePattern) : KayoBody kayo_ef_leavesIn kayo_ef_leavesOut Empty (List KorePattern) :=
  (match p with | (KorePattern.And t xs) => (do let __k_if_0 ← (if conj then (pure (t == s)) else pure false); if __k_if_0 then (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure ([] : List KorePattern)); __k_fl_1.foldlM (fun acc x => (do let __k_b_3 ← ((__kayo_req_ef_leaves conj s x)); pure (acc ++ __k_b_3))) __k_fi_2) else (pure [p])) | (KorePattern.Or t xs) => (do let __k_if_4 ← (if (!conj) then (pure (t == s)) else pure false); if __k_if_4 then (do let __k_fl_5 ← (pure xs); let __k_fi_6 ← (pure ([] : List KorePattern)); __k_fl_5.foldlM (fun acc x => (do let __k_b_7 ← ((__kayo_req_ef_leaves conj s x)); pure (acc ++ __k_b_7))) __k_fi_6) else (pure [p])) | _ => (pure [p]))
def kayo_ef_leaves_body : kayo_ef_leavesIn → KayoBody kayo_ef_leavesIn kayo_ef_leavesOut Empty kayo_ef_leavesOut
  | .call_ef_leaves conj s p => do let v ← __kayo_body_ef_leaves conj s p; pure (.ret_ef_leaves v)
def kayo_ef_leaves_step (r : kayo_ef_leavesIn → Outcome kayo_ef_leavesOut) (s : kayo_ef_leavesIn) := (kayo_ef_leaves_body s).run r
theorem kayo_ef_leaves_fuel_mono : FuelMono (runFuel kayo_ef_leaves_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ef_leaves_body)
def __kayo_fn_ef_leaves_fuel (fuel : Nat) (conj : Bool) (s : KoreSort) (p : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_ef_leaves_step fuel (.call_ef_leaves conj s p) with
  | .ret_ef_leaves v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ef_leaves := @__kayo_fn_ef_leaves_fuel
def __kayo_fn_ef_leaves (conj : Bool) (s : KoreSort) (p : KorePattern) : Outcome (List KorePattern) := __kayo_fn_ef_leaves_fuel defaultFuel conj s p
end
def __kayo_fn_ef_state (p : KorePattern) : Bool :=
  (match p with | (KorePattern.App _) => true | (KorePattern.Dv _ _) => true | (KorePattern.ElemVar _) => true | _ => false)
def __kayo_fn_ef_absorbed (xs : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_if_6 ← (match x with | (KorePattern.Ceil _ _ t) => (do let __k_nb_5 ← (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc y => (if acc then pure true else (if (__kayo_fn_ef_state y) then (KayoBody.lift (__kayo_fn_has_part t y)) else pure false))) __k_fi_4); pure (!__k_nb_5)) | _ => (pure true)); if __k_if_6 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_ef_insert (x : (KorePattern × KorePattern)) (xs : (List (KorePattern × KorePattern))) : Outcome (List (KorePattern × KorePattern)) :=
  ((do let __k_lv_0 ← (pure x); (let __k_p1_19 := (__k_lv_0).1; let __k_p2_20 := (__k_lv_0).2; (let k := __k_p1_19; (do let __k_lv_14 ← (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure (([] : List (KorePattern × KorePattern)), (([] : List (KorePattern × KorePattern)), false))); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_3 ← (pure __fold_acc); (let __k_p1_10 := (__k_lv_3).1; let __k_p2_11 := (__k_lv_3).2; (let b := __k_p1_10; (let __k_p1_12 := (__k_p2_11).1; let __k_p2_13 := (__k_p2_11).2; (let a := __k_p1_12; (let done := __k_p2_13; (let y := __fold_elem; (do let __k_lv_5 ← (pure y); (let __k_p1_8 := (__k_lv_5).1; let __k_p2_9 := (__k_lv_5).2; (let j := __k_p1_8; (do let __k_if_7 ← (if done then pure true else (do let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_pat_cmp k j)); pure (decide (__k_cmp_6 < (0 : Int))))); if __k_if_7 then (pure (b, ((a ++ [y]), true))) else (pure ((b ++ [y]), (a, false))))))))))))))) __k_fi_2); (let __k_p1_15 := (__k_lv_14).1; let __k_p2_16 := (__k_lv_14).2; (let before := __k_p1_15; (let __k_p1_17 := (__k_p2_16).1; let __k_p2_18 := (__k_p2_16).2; (let after := __k_p1_17; (let placed := __k_p2_18; (if placed then (pure ((before ++ [x]) ++ after)) else (pure (before ++ [x])))))))))))) : KayoBody Unit Unit Empty (List (KorePattern × KorePattern))).run (fun _ => .timeout)
def __kayo_fn_ef_ordered (xs : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure ([] : List (KorePattern × KorePattern))); __k_fl_2.foldlM (fun acc x => (do let __k_arg_5 ← (do let __k_t1_4 ← (KayoBody.lift (__kayo_fn_alpha_form x)); pure (__k_t1_4, x)); KayoBody.lift (__kayo_fn_ef_insert __k_arg_5 acc))) __k_fi_3); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_6 ← (pure __fold_el_1); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let x := __k_p2_8; (pure (__fold_acc_0 ++ [x])))))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_ef_junction (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) : Outcome KorePattern :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_chain_junction conj s ([] : List KorePattern))); (let unit := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_chain_junction (!conj) s ([] : List KorePattern))); (let zero := __k_lv_1; (do let __k_lv_8 ← (do let __k_fl_2 ← (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure ([] : List KorePattern)); __k_fl_4.foldlM (fun acc x => (do let __k_b_6 ← (KayoBody.lift (__kayo_fn_ef_leaves conj s x)); pure (acc ++ __k_b_6))) __k_fi_5); let __k_fi_3 ← (pure ([] : List KorePattern)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (if (x != unit) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_3); (let xs := __k_lv_8; (do let __k_if_11 ← (do let __k_fl_9 ← (pure xs); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun acc x => (if acc then pure true else (pure (x == zero)))) __k_fi_10); if __k_if_11 then (pure zero) else (do let __k_arg_14 ← (do let __k_arg_13 ← (do let __k_arg_12 ← (if conj then (KayoBody.lift (__kayo_fn_ef_absorbed xs)) else (pure xs)); KayoBody.lift (__kayo_fn_ef_ordered __k_arg_12)); pure (__kayo_fn_unique_pats __k_arg_13)); KayoBody.lift (__kayo_fn_chain_junction conj s __k_arg_14))))))))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_end_patternIn where
  | call_end_pattern (p : KorePattern)
inductive kayo_end_patternOut where
  | ret_end_pattern : KorePattern → kayo_end_patternOut
abbrev __kayo_req_end_pattern {ε : Type} (p : KorePattern) : KayoBody kayo_end_patternIn kayo_end_patternOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_end_pattern p)) fun
    | .ret_end_pattern v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_end_pattern (p : KorePattern) : KayoBody kayo_end_patternIn kayo_end_patternOut Empty KorePattern :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_ca_5 ← (do let __k_ca_4 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_end_pattern x)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (KoreApp.App f ss __k_ca_4)); pure (KorePattern.App __k_ca_5)) | (KorePattern.And s xs) => (do let __k_arg_10 ← (do let __k_fl_6 ← (pure xs); let __k_fi_7 ← (pure ([] : List KorePattern)); __k_fl_6.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_9 ← ((__kayo_req_end_pattern x)); pure (__fold_acc_2 ++ [__k_e_9])))) __k_fi_7); KayoBody.lift (__kayo_fn_ef_junction true s __k_arg_10)) | (KorePattern.Or s xs) => (do let __k_arg_15 ← (do let __k_fl_11 ← (pure xs); let __k_fi_12 ← (pure ([] : List KorePattern)); __k_fl_11.foldlM (fun __fold_acc_4 __fold_el_5 => (let x := __fold_el_5; (do let __k_e_14 ← ((__kayo_req_end_pattern x)); pure (__fold_acc_4 ++ [__k_e_14])))) __k_fi_12); KayoBody.lift (__kayo_fn_ef_junction false s __k_arg_15)) | (KorePattern.Not s x) => (do let __k_scrut_16 ← ((__kayo_req_end_pattern x)); (match __k_scrut_16 with | (KorePattern.Not _ y) => (pure y) | (KorePattern.Top _) => (pure (KorePattern.Bottom s)) | (KorePattern.Bottom _) => (pure (KorePattern.Top s)) | y => (pure (KorePattern.Not s y)))) | (KorePattern.Equals a r x y) => (do let __k_scrut_20 ← (do let __k_arg_19 ← (do let __k_el_17 ← ((__kayo_req_end_pattern x)); let __k_el_18 ← ((__kayo_req_end_pattern y)); pure [__k_el_17, __k_el_18]); KayoBody.lift (__kayo_fn_ef_ordered __k_arg_19)); (match __k_scrut_20 with | (u :: [v]) => (if (u == v) then (pure (KorePattern.Top r)) else (pure (KorePattern.Equals a r u v))) | _ => (pure p))) | (KorePattern.Implies s x y) => (do let __k_ca_21 ← ((__kayo_req_end_pattern x)); let __k_ca_22 ← ((__kayo_req_end_pattern y)); pure (KorePattern.Implies s __k_ca_21 __k_ca_22)) | (KorePattern.Iff s x y) => (do let __k_ca_23 ← ((__kayo_req_end_pattern x)); let __k_ca_24 ← ((__kayo_req_end_pattern y)); pure (KorePattern.Iff s __k_ca_23 __k_ca_24)) | (KorePattern.Exists s v x) => (do let __k_ca_25 ← ((__kayo_req_end_pattern x)); pure (KorePattern.Exists s v __k_ca_25)) | (KorePattern.Forall s v x) => (do let __k_ca_26 ← ((__kayo_req_end_pattern x)); pure (KorePattern.Forall s v __k_ca_26)) | (KorePattern.Ceil a r x) => (do let __k_ca_27 ← ((__kayo_req_end_pattern x)); pure (KorePattern.Ceil a r __k_ca_27)) | (KorePattern.Floor a r x) => (do let __k_ca_28 ← ((__kayo_req_end_pattern x)); pure (KorePattern.Floor a r __k_ca_28)) | (KorePattern.In a r x y) => (do let __k_ca_29 ← ((__kayo_req_end_pattern x)); let __k_ca_30 ← ((__kayo_req_end_pattern y)); pure (KorePattern.In a r __k_ca_29 __k_ca_30)) | (KorePattern.Next s x) => (do let __k_ca_31 ← ((__kayo_req_end_pattern x)); pure (KorePattern.Next s __k_ca_31)) | (KorePattern.Rewrites s x y) => (do let __k_ca_32 ← ((__kayo_req_end_pattern x)); let __k_ca_33 ← ((__kayo_req_end_pattern y)); pure (KorePattern.Rewrites s __k_ca_32 __k_ca_33)) | _ => (pure p))
def kayo_end_pattern_body : kayo_end_patternIn → KayoBody kayo_end_patternIn kayo_end_patternOut Empty kayo_end_patternOut
  | .call_end_pattern p => do let v ← __kayo_body_end_pattern p; pure (.ret_end_pattern v)
def kayo_end_pattern_step (r : kayo_end_patternIn → Outcome kayo_end_patternOut) (s : kayo_end_patternIn) := (kayo_end_pattern_body s).run r
theorem kayo_end_pattern_fuel_mono : FuelMono (runFuel kayo_end_pattern_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_end_pattern_body)
def __kayo_fn_end_pattern_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_end_pattern_step fuel (.call_end_pattern p) with
  | .ret_end_pattern v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_end_pattern := @__kayo_fn_end_pattern_fuel
def __kayo_fn_end_pattern (p : KorePattern) : Outcome KorePattern := __kayo_fn_end_pattern_fuel defaultFuel p
end
@[expose] def __kayo_fn_end_list (ps : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_arg_8 ← (do let __k_fl_0 ← (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure ([] : List KorePattern)); __k_fl_2.foldlM (fun acc p => (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_end_pattern p)); (let q := __k_lv_4; (do let __k_b_5 ← (match q with | (KorePattern.Or s _) => (KayoBody.lift (__kayo_fn_ef_leaves false s q)) | (KorePattern.Bottom _) => (pure ([] : List KorePattern)) | _ => (pure [q])); pure (acc ++ __k_b_5))))) __k_fi_3); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let q := __fold_el_1; (do let __k_e_7 ← (KayoBody.lift (__kayo_fn_alpha_form q)); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_1); pure (__kayo_fn_unique_pats __k_arg_8)) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
@[expose] def __kayo_fn_end_form (e : KoreEnd) : Outcome KoreEnd :=
  ((match e with | (KoreEnd.Finals ps) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_end_list ps)); pure (KoreEnd.Finals __k_ca_0)) | _ => (pure e)) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)

end KayoSpec
