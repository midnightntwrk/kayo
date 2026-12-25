module
public import Spec.UnwrittenDecls
public import Spec.UnwrittenCmp
public import Spec.UnwrittenCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Theory
public import Spec.Domain
public import Spec.Helpers
public import Spec.Signature
public import Spec.BuiltinsColl

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_result_sorts (th : Theory) : (List KoreSort) :=
  Id.run ((do let __k_fl_0 ← (pure ((th).syms).entries); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let info := __k_p2_8; (match info with | (SymInfo.Sym [] _ r) => (do let __k_if_6 ← (do let __k_fl_4 ← (pure acc); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun hit one_item => (if hit then pure true else (pure (one_item == r)))) __k_fi_5); if __k_if_6 then (pure acc) else (pure (acc ++ [r]))) | _ => (pure acc))))))) __k_fi_1) : Id (List KoreSort))
def __kayo_fn_has_value (th : Theory) (f : String) : Outcome Bool :=
  ((if (KayoSet.contains (th).total f) then pure true else (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Exists _ v (KorePattern.Equals _ _ w (KorePattern.App (KoreApp.App g _ _)))) attrs) => (do let __k_sc_2 ← (if (g == f) then (pure (w == (KorePattern.ElemVar v))) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_3)) else pure false) | _ => (pure false)))) __k_fi_1)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_named_constant (th : Theory) (s : KoreSort) : Outcome (Option KorePattern) :=
  ((do let __k_fl_0 ← (pure ((th).syms).entries); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let f := __k_p1_7; (let info := __k_p2_8; (let __k_scrut_4 := (acc, info); (match __k_scrut_4 with | (Option.none, (SymInfo.Sym [] [] r)) => (do let __k_if_6 ← (do let __k_sc_5 ← (if (r == s) then (pure (!(KayoSet.contains (th).funcs f))) else pure false); if __k_sc_5 then (KayoBody.lift (__kayo_fn_has_value th f)) else pure false); if __k_if_6 then (pure (Option.some (KorePattern.App (KoreApp.App f ([] : List KoreSort) ([] : List KorePattern))))) else (pure acc)) | _ => (pure acc))))))))) __k_fi_1) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
@[expose] section
inductive kayo_collapsedIn where
  | call_collapsed (th : Theory) (lone : (List Lone)) (p : KorePattern)
inductive kayo_collapsedOut where
  | ret_collapsed : (KorePattern × (List String)) → kayo_collapsedOut
abbrev __kayo_req_collapsed {ε : Type} (th : Theory) (lone : (List Lone)) (p : KorePattern) : KayoBody kayo_collapsedIn kayo_collapsedOut ε (KorePattern × (List String)) :=
  KayoBody.bind (KayoBody.request (.call_collapsed th lone p)) fun
    | .ret_collapsed v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_collapsed (th : Theory) (lone : (List Lone)) (p : KorePattern) : KayoBody kayo_collapsedIn kayo_collapsedOut Empty (KorePattern × (List String)) :=
  (do let __k_if_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_holds_unwritten th p)); pure (!__k_nb_0)); if __k_if_1 then (pure (p, ([] : List String))) else (match p with | (KorePattern.App (KoreApp.App f ss xs)) => (do let __k_lv_6 ← (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure ([] : List (KorePattern × (List String)))); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_5 ← ((__kayo_req_collapsed th lone x)); pure (__fold_acc_0 ++ [__k_e_5])))) __k_fi_3); (let below := __k_lv_6; (do let __k_lv_15 ← (do let __k_fl_7 ← (pure below); let __k_fi_8 ← (pure (([] : List KorePattern), ([] : List String))); __k_fl_7.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_9 ← (pure __fold_acc); (let __k_p1_13 := (__k_lv_9).1; let __k_p2_14 := (__k_lv_9).2; (let acc := __k_p1_13; (let more := __k_p2_14; (do let __k_lv_10 ← (pure __fold_elem); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let y := __k_p1_11; (let got := __k_p2_12; (pure ((acc ++ [y]), (more ++ got)))))))))))) __k_fi_8); (let __k_p1_26 := (__k_lv_15).1; let __k_p2_27 := (__k_lv_15).2; (let ys := __k_p1_26; (let ids := __k_p2_27; (let q := (KorePattern.App (KoreApp.App f ss ys)); (do let __k_scrut_18 ← (do let __k_t1_17 ← (KayoBody.lift (__kayo_fn_holds_unwritten th q)); pure (__k_t1_17, (KayoMap.get (th).syms f))); (match __k_scrut_18 with | (true, (Option.some (SymInfo.Sym [] _ r))) => (do let __k_fl_19 ← (pure lone); let __k_fi_20 ← (pure (q, ids)); __k_fl_19.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_21 ← (pure __fold_acc); (let __k_p1_24 := (__k_lv_21).1; let __k_p2_25 := (__k_lv_21).2; (let acc := __k_p1_24; (let seen := __k_p2_25; (let l := __fold_elem; (if ((l).sort == r) then (do let __k_scrut_23 ← (KayoBody.lift (__kayo_fn_named_constant th r)); (match __k_scrut_23 with | (Option.some a) => (pure (a, (seen ++ (l).ids))) | Option.none => (pure (acc, seen)))) else (pure (acc, seen))))))))) __k_fi_20) | _ => (pure (q, ids))))))))))) | _ => (pure (p, ([] : List String)))))
def kayo_collapsed_body : kayo_collapsedIn → KayoBody kayo_collapsedIn kayo_collapsedOut Empty kayo_collapsedOut
  | .call_collapsed th lone p => do let v ← __kayo_body_collapsed th lone p; pure (.ret_collapsed v)
def kayo_collapsed_step (r : kayo_collapsedIn → Outcome kayo_collapsedOut) (s : kayo_collapsedIn) := (kayo_collapsed_body s).run r
theorem kayo_collapsed_fuel_mono : FuelMono (runFuel kayo_collapsed_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_collapsed_body)
def __kayo_fn_collapsed_fuel (fuel : Nat) (th : Theory) (lone : (List Lone)) (p : KorePattern) : Outcome (KorePattern × (List String)) := do
  match ← runFuel kayo_collapsed_step fuel (.call_collapsed th lone p) with
  | .ret_collapsed v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_collapsed := @__kayo_fn_collapsed_fuel
def __kayo_fn_collapsed (th : Theory) (lone : (List Lone)) (p : KorePattern) : Outcome (KorePattern × (List String)) := __kayo_fn_collapsed_fuel defaultFuel th lone p
end
def __kayo_fn_element_writer (th : Theory) (s : KoreSort) : (Option String) :=
  Id.run ((do let __k_fl_0 ← (pure ((th).syms).entries); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let f := __k_p1_6; (let info := __k_p2_7; (let __k_scrut_4 := (acc, info); (match __k_scrut_4 with | (Option.none, (SymInfo.Sym [] [_] r)) => (do let __k_if_5 ← (if (r == s) then (pure ((KayoMap.get (th).hooks f) == (Option.some "LIST.element"))) else pure false); if __k_if_5 then (pure (Option.some f)) else (pure acc)) | _ => (pure acc))))))))) __k_fi_1) : Id (Option String))
def __kayo_fn_asserted (th : Theory) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_4 ← (match s with | (KoreSentence.Axiom _ p attrs) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_3 then (pure Option.none) else (pure (Option.some p))) | _ => (pure Option.none)); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_defined_empty (th : Theory) (s : KoreSort) : Outcome (Option KorePattern) :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_asserted th)); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc p => (let __k_scrut_2 := (acc, p); (match __k_scrut_2 with | (Option.none, (KorePattern.Equals t _ (KorePattern.App (KoreApp.App f [] [])) rhs)) => (do let __k_if_4 ← (if (t == s) then (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_list_count th rhs)); pure (__k_cmp_3 == (Option.some (0 : Int)))) else pure false); if __k_if_4 then (pure (Option.some (KorePattern.App (KoreApp.App f ([] : List KoreSort) ([] : List KorePattern))))) else (pure acc)) | _ => (pure acc)))) __k_fi_1) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_least_unit (th : Theory) (s : KoreSort) : Outcome (Option (String × (List String))) :=
  ((do let __k_lv_17 ← (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure (false, Option.none)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_15 := (__k_lv_2).1; let __k_p2_16 := (__k_lv_2).2; (let sole := __k_p1_15; (let acc := __k_p2_16; (let x := __fold_elem; (match x with | (KoreSentence.HookedSymbolDecl (KoreHead.Head f ps) [] r attrs) => (do let __k_if_6 ← (if (r == s) then (do let __k_fl_4 ← (KayoLift.kLift (__kayo_fn_hook_strings attrs)); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun hit one_item => (if hit then pure true else (pure (one_item == "LIST.unit")))) __k_fi_5) else pure false); if __k_if_6 then (do let __k_lv_9 ← (do let __k_cmp_8 ← (do let __k_l_7 ← (KayoLift.kLift (__kayo_fn_hook_strings attrs)); pure (UInt64.ofNat (__k_l_7).length)); pure (__k_cmp_8 == (1 : UInt64))); (let one := __k_lv_9; (do let __k_lv_14 ← (match acc with | Option.none => (pure true) | (Option.some held_by) => (do let __k_lv_10 ← (pure held_by); (let __k_p1_12 := (__k_lv_10).1; let __k_p2_13 := (__k_lv_10).2; (let g := __k_p1_12; (do let __k_sc_11 ← (if one then (pure (!sole)) else pure false); if __k_sc_11 then pure true else (if (one == sole) then (KayoBody.lift (__kayo_fn_str_lt f g)) else pure false)))))); (let ahead := __k_lv_14; (if ahead then (pure (one, (Option.some (f, ps)))) else (pure (sole, acc))))))) else (pure (sole, acc))) | _ => (pure (sole, acc))))))))) __k_fi_1); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let best := __k_p2_19; (pure best)))) : KayoBody Unit Unit Empty (Option (String × (List String)))).run (fun _ => .timeout)
def __kayo_fn_unit_term (th : Theory) (s : KoreSort) (fill : KoreSort) : Outcome (Option KorePattern) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_least_unit th s)); (match __k_scrut_0 with | (Option.some (f, ps)) => (do let __k_arg_6 ← (do let __k_ca_5 ← (do let __k_ca_4 ← (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure ([] : List KoreSort)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (pure (__fold_acc_0 ++ [fill])))) __k_fi_2); pure (KoreApp.App f __k_ca_4 ([] : List KorePattern))); pure (KorePattern.App __k_ca_5)); pure (Option.some __k_arg_6)) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_joined_units (th : Theory) (s : KoreSort) : Outcome (Option KorePattern) :=
  ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc x => (let __k_scrut_2 := (acc, x); (match __k_scrut_2 with | (Option.none, (KoreSentence.HookedSymbolDecl (KoreHead.Head f ps) (a :: [b]) r attrs)) => (do let __k_if_6 ← (do let __k_sc_3 ← (if (r == s) then (pure (a != s)) else pure false); if __k_sc_3 then (do let __k_fl_4 ← (KayoLift.kLift (__kayo_fn_hook_strings attrs)); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun hit one_item => (if hit then pure true else (pure (one_item == "LIST.concat")))) __k_fi_5) else pure false); if __k_if_6 then (do let __k_scrut_9 ← (do let __k_t1_7 ← (KayoBody.lift (__kayo_fn_unit_term th a a)); let __k_t2_8 ← (KayoBody.lift (__kayo_fn_unit_term th b a)); pure (__k_t1_7, __k_t2_8)); (match __k_scrut_9 with | ((Option.some u), (Option.some v)) => (do let __k_arg_15 ← (do let __k_ca_14 ← (do let __k_ca_13 ← (do let __k_fl_10 ← (pure ps); let __k_fi_11 ← (pure ([] : List KoreSort)); __k_fl_10.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_12 ← (pure __fold_el_1); (pure (__fold_acc_0 ++ [a])))) __k_fi_11); pure (KoreApp.App f __k_ca_13 [u, v])); pure (KorePattern.App __k_ca_14)); pure (Option.some __k_arg_15)) | _ => (pure acc))) else (pure acc)) | _ => (pure acc)))) __k_fi_1) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_empty_list (th : Theory) (s : KoreSort) (fill : KoreSort) : Outcome (Option KorePattern) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_unit_term th s fill)); (match __k_scrut_0 with | (Option.some u) => (pure (Option.some u)) | Option.none => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_joined_units th s)); (match __k_scrut_1 with | (Option.some u) => (pure (Option.some u)) | Option.none => (KayoBody.lift (__kayo_fn_defined_empty th s)))))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_int_sort_of (th : Theory) : KoreSort :=
  Id.run ((do let __k_fl_0 ← (pure ((th).sort_hooks).entries); let __k_fi_1 ← (pure (KoreSort.App "SortKItem" ([] : List KoreSort))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let n := __k_p1_4; (let h := __k_p2_5; (if (h == "INT.Int") then (pure (KoreSort.App n ([] : List KoreSort))) else (pure acc)))))))) __k_fi_1) : Id KoreSort)
@[expose] section
inductive kayo_filledIn where
  | call_filled (th : Theory) (p : KorePattern)
inductive kayo_filledOut where
  | ret_filled : KorePattern → kayo_filledOut
abbrev __kayo_req_filled {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_filledIn kayo_filledOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_filled th p)) fun
    | .ret_filled v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_filled (th : Theory) (p : KorePattern) : KayoBody kayo_filledIn kayo_filledOut Empty KorePattern :=
  (match p with | (KorePattern.App (KoreApp.App f ss xs)) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_unwritten_at th p)); (match __k_scrut_0 with | (Option.some s) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_list_parts th p)); (match __k_scrut_1 with | (Option.some []) => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_empty_list th s (__kayo_fn_int_sort_of th))); (match __k_scrut_2 with | (Option.some u) => (pure u) | Option.none => (pure p))) | (Option.some [x]) => (let __k_scrut_3 := (__kayo_fn_element_writer th s); (match __k_scrut_3 with | (Option.some e) => (pure (KorePattern.App (KoreApp.App e ([] : List KoreSort) [x]))) | Option.none => (pure p))) | _ => (pure p))) | Option.none => (do let __k_ca_9 ← (do let __k_ca_8 ← (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure ([] : List KorePattern)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_7 ← ((__kayo_req_filled th x)); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_5); pure (KoreApp.App f ss __k_ca_8)); pure (KorePattern.App __k_ca_9)))) | _ => (pure p))
def kayo_filled_body : kayo_filledIn → KayoBody kayo_filledIn kayo_filledOut Empty kayo_filledOut
  | .call_filled th p => do let v ← __kayo_body_filled th p; pure (.ret_filled v)
def kayo_filled_step (r : kayo_filledIn → Outcome kayo_filledOut) (s : kayo_filledIn) := (kayo_filled_body s).run r
theorem kayo_filled_fuel_mono : FuelMono (runFuel kayo_filled_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_filled_body)
def __kayo_fn_filled_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_filled_step fuel (.call_filled th p) with
  | .ret_filled v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_filled := @__kayo_fn_filled_fuel
def __kayo_fn_filled (th : Theory) (p : KorePattern) : Outcome KorePattern := __kayo_fn_filled_fuel defaultFuel th p
end
def __kayo_fn_sole_param (th : Theory) (f : String) : (Option (KoreSort × KoreSort)) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym [] [a] r)) => (pure (Option.some (a, r))) | _ => (pure Option.none))) : Id (Option (KoreSort × KoreSort)))
def __kayo_fn_called_head (p : KorePattern) : (Option String) :=
  (match p with | (KorePattern.App (KoreApp.App f _ (_ :: _))) => (Option.some f) | _ => Option.none)
def __kayo_fn_uw_apart_heads (p : KorePattern) : (Option (String × String)) :=
  (match p with | (KorePattern.Not _ (KorePattern.And _ (a :: [b]))) => (match ((__kayo_fn_called_head a), (__kayo_fn_called_head b)) with | ((Option.some f), (Option.some g)) => (if (f != g) then (Option.some (f, g)) else Option.none) | _ => Option.none) | _ => Option.none)
def __kayo_fn_bool_split (th : Theory) (ways : (List String)) (p : KorePattern) : Outcome (Option KoreSort) :=
  ((let __k_scrut_0 := (__kayo_fn_uw_apart_heads p); (match __k_scrut_0 with | (Option.some (f, g)) => (let __k_scrut_1 := ((__kayo_fn_sole_param th f), (__kayo_fn_sole_param th g)); (match __k_scrut_1 with | ((Option.some (a, (KoreSort.App n ss))), (Option.some (b, t))) => (do let __k_if_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (a == b) then (pure (t == (KoreSort.App n ss))) else pure false); if __k_sc_2 then (pure ((KayoMap.get (th).sort_hooks n) == (Option.some "BOOL.Bool"))) else pure false); if __k_sc_3 then (do let __k_fl_4 ← (pure ways); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun hit one_item => (if hit then pure true else (pure (one_item == f)))) __k_fi_5) else pure false); if __k_sc_6 then (KayoBody.lift (__kayo_fn_has_value th f)) else pure false); if __k_sc_7 then (KayoBody.lift (__kayo_fn_has_value th g)) else pure false); if __k_if_8 then (pure (Option.some a)) else (pure Option.none)) | _ => (pure Option.none))) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
def __kayo_fn_uw_joined (p : KorePattern) : Bool :=
  (match p with | (KorePattern.And _ ((KorePattern.ElemVar _) :: [(KorePattern.ElemVar _)])) => true | _ => false)
def __kayo_fn_one_way (p : KorePattern) : (Option String) :=
  Id.run ((match p with | (KorePattern.Implies _ (KorePattern.And _ (a :: [b])) (KorePattern.App (KoreApp.App f _ xs))) => (do let __k_if_4 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if ((__kayo_fn_called_head a) == (Option.some f)) then (pure ((__kayo_fn_called_head b) == (Option.some f))) else pure false); if __k_sc_0 then (pure (xs != ([] : List KorePattern))) else pure false); if __k_sc_1 then (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then (pure (__kayo_fn_uw_joined x)) else pure false)) __k_fi_3) else pure false); if __k_if_4 then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none)) : Id (Option String))
def __kayo_fn_hook_carried (th : Theory) (f : String) (key : String) : KayoRes Bool :=
  (if ((KayoMap.get (th).hooks f) == (Option.some key)) then pure true else (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head g _) _ _ attrs) => (if (g == f) then (do let __k_fl_2 ← (KayoLift.kLift (__kayo_fn_hook_strings attrs)); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun hit one_item => (if hit then pure true else (pure (one_item == key)))) __k_fi_3) else pure false) | _ => (pure false)))) __k_fi_1))
def __kayo_fn_payload_pinned (th : Theory) (f : String) : KayoRes (Option KoreSort) :=
  (do let __k_if_1 ← (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_hook_carried th f "LIST.make")); if __k_sc_0 then pure true else (KayoLift.kLift (__kayo_fn_hook_carried th f "MAP.lookup"))); if __k_if_1 then (let __k_scrut_2 := (KayoMap.get (th).syms f); (match __k_scrut_2 with | (Option.some (SymInfo.Sym [] (_ :: [x]) _)) => (pure (Option.some x)) | _ => (pure Option.none))) else (pure Option.none))
@[expose] section
inductive kayo_uw_mentionsIn where
  | call_uw_mentions (p : KorePattern) (v : KoreElemVar)
inductive kayo_uw_mentionsOut where
  | ret_uw_mentions : Bool → kayo_uw_mentionsOut
abbrev __kayo_req_uw_mentions {ε : Type} (p : KorePattern) (v : KoreElemVar) : KayoBody kayo_uw_mentionsIn kayo_uw_mentionsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_uw_mentions p v)) fun
    | .ret_uw_mentions v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_uw_mentions (p : KorePattern) (v : KoreElemVar) : KayoBody kayo_uw_mentionsIn kayo_uw_mentionsOut Empty Bool :=
  (match p with | (KorePattern.ElemVar w) => (pure (w == v)) | (KorePattern.App (KoreApp.App _ _ xs)) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_uw_mentions x v)))) __k_fi_1) | (KorePattern.Dv _ _) => (pure false) | _ => (pure true))
def kayo_uw_mentions_body : kayo_uw_mentionsIn → KayoBody kayo_uw_mentionsIn kayo_uw_mentionsOut Empty kayo_uw_mentionsOut
  | .call_uw_mentions p v => do let v ← __kayo_body_uw_mentions p v; pure (.ret_uw_mentions v)
def kayo_uw_mentions_step (r : kayo_uw_mentionsIn → Outcome kayo_uw_mentionsOut) (s : kayo_uw_mentionsIn) := (kayo_uw_mentions_body s).run r
theorem kayo_uw_mentions_fuel_mono : FuelMono (runFuel kayo_uw_mentions_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_uw_mentions_body)
def __kayo_fn_uw_mentions_fuel (fuel : Nat) (p : KorePattern) (v : KoreElemVar) : Outcome Bool := do
  match ← runFuel kayo_uw_mentions_step fuel (.call_uw_mentions p v) with
  | .ret_uw_mentions v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_uw_mentions := @__kayo_fn_uw_mentions_fuel
def __kayo_fn_uw_mentions (p : KorePattern) (v : KoreElemVar) : Outcome Bool := __kayo_fn_uw_mentions_fuel defaultFuel p v
end
def __kayo_fn_pinned (p : KorePattern) : Outcome (Option KoreSort) :=
  ((match p with | (KorePattern.Equals _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) t) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_uw_mentions t (KoreElemVar.ElemVar n s))); if __k_if_0 then (pure Option.none) else (pure (Option.some s))) | (KorePattern.Equals _ _ t (KorePattern.ElemVar (KoreElemVar.ElemVar n s))) => (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_uw_mentions t (KoreElemVar.ElemVar n s))); if __k_if_1 then (pure Option.none) else (pure (Option.some s))) | (KorePattern.Or s xs) => (do let __k_scrut_6 ← (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure ([] : List KorePattern)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_if_5 ← (match x with | (KorePattern.Bottom _) => (pure false) | _ => (pure true)); if __k_if_5 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_3); (match __k_scrut_6 with | [(KorePattern.App (KoreApp.App _ _ []))] => (pure (Option.some s)) | _ => (pure Option.none))) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
def __kayo_fn_sole_generator (th : Theory) (s : KoreSort) : Bool :=
  Id.run ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.SortDecl n [] attrs) => (if (s == (KoreSort.App n ([] : List KoreSort))) then (pure (!(__kayo_fn_has_attr attrs "hasDomainValues"))) else pure false) | _ => (pure false)))) __k_fi_1); (let plain := __k_lv_2; (do let __k_lv_9 ← (do let __k_fl_3 ← (pure (th).subsorts); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let up := __k_p2_8; (if acc then pure true else (pure (up == s)))))))) __k_fi_4); (let cast_into := __k_lv_9; (do let __k_sc_10 ← (if plain then (pure (!cast_into)) else pure false); if __k_sc_10 then (do let __k_scrut_15 ← (do let __k_fl_11 ← (pure (th).sentences); let __k_fi_12 ← (pure ([] : List (List KoreSort))); __k_fl_11.foldlM (fun acc x => (match x with | (KoreSentence.SymbolDecl (KoreHead.Head f []) args r attrs) => (do let __k_if_14 ← (do let __k_sc_13 ← (if (r == s) then (pure (__kayo_fn_has_attr attrs "constructor")) else pure false); if __k_sc_13 then (pure (KayoSet.contains (th).ctors f)) else pure false); if __k_if_14 then (pure (acc ++ [args])) else (pure acc)) | _ => (pure acc))) __k_fi_12); (match __k_scrut_15 with | [[]] => (pure true) | _ => (pure false))) else pure false))))) : Id Bool)
def __kayo_fn_uw_marked_injective (th : Theory) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_3 ← (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head f []) _ _ attrs) => (if (__kayo_fn_has_attr attrs "injective") then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List String))
def __kayo_fn_uw_noted (found : (List Lone)) (s : KoreSort) (ids : (List String)) : (List Lone) :=
  Id.run ((do let __k_if_2 ← (do let __k_fl_0 ← (pure found); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc l => (if acc then pure true else (pure ((l).sort == s)))) __k_fi_1); if __k_if_2 then (pure found) else (pure (found ++ [({ sort := s, ids := ids } : Lone)]))) : Id (List Lone))
@[expose] section
inductive kayo_uw_spreadIn where
  | call_uw_spread (th : Theory) (ways : (List String)) (found : (List Lone))
inductive kayo_uw_spreadOut where
  | ret_uw_spread : (List Lone) → kayo_uw_spreadOut
abbrev __kayo_req_uw_spread {ε : Type} (th : Theory) (ways : (List String)) (found : (List Lone)) : KayoBody kayo_uw_spreadIn kayo_uw_spreadOut ε (List Lone) :=
  KayoBody.bind (KayoBody.request (.call_uw_spread th ways found)) fun
    | .ret_uw_spread v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_uw_spread (th : Theory) (ways : (List String)) (found : (List Lone)) : KayoBody kayo_uw_spreadIn kayo_uw_spreadOut Empty (List Lone) :=
  (do let __k_lv_8 ← (do let __k_fl_0 ← (pure (th).subsorts); let __k_fi_1 ← (pure found); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let low := __k_p1_6; (let up := __k_p2_7; (do let __k_fl_4 ← (pure found); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun a l => (if ((l).sort == up) then (pure (__kayo_fn_uw_noted a low (l).ids)) else (pure a))) __k_fi_5))))))) __k_fi_1); (let by_cast := __k_lv_8; (do let __k_lv_15 ← (do let __k_fl_9 ← (pure ways); let __k_fi_10 ← (pure by_cast); __k_fl_9.foldlM (fun acc f => (let __k_scrut_11 := (__kayo_fn_sole_param th f); (match __k_scrut_11 with | (Option.some (a, r)) => (do let __k_fl_12 ← (pure found); let __k_fi_13 ← (pure acc); __k_fl_12.foldlM (fun b l => (do let __k_if_14 ← (if ((l).sort == r) then (KayoBody.lift (__kayo_fn_has_value th f)) else pure false); if __k_if_14 then (pure (__kayo_fn_uw_noted b a (l).ids)) else (pure b))) __k_fi_13) | Option.none => (pure acc)))) __k_fi_10); (let more := __k_lv_15; (if ((UInt64.ofNat (more).length) == (UInt64.ofNat (found).length)) then (pure found) else ((__kayo_req_uw_spread th ways more)))))))
def kayo_uw_spread_body : kayo_uw_spreadIn → KayoBody kayo_uw_spreadIn kayo_uw_spreadOut Empty kayo_uw_spreadOut
  | .call_uw_spread th ways found => do let v ← __kayo_body_uw_spread th ways found; pure (.ret_uw_spread v)
def kayo_uw_spread_step (r : kayo_uw_spreadIn → Outcome kayo_uw_spreadOut) (s : kayo_uw_spreadIn) := (kayo_uw_spread_body s).run r
theorem kayo_uw_spread_fuel_mono : FuelMono (runFuel kayo_uw_spread_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_uw_spread_body)
def __kayo_fn_uw_spread_fuel (fuel : Nat) (th : Theory) (ways : (List String)) (found : (List Lone)) : Outcome (List Lone) := do
  match ← runFuel kayo_uw_spread_step fuel (.call_uw_spread th ways found) with
  | .ret_uw_spread v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_uw_spread := @__kayo_fn_uw_spread_fuel
def __kayo_fn_uw_spread (th : Theory) (ways : (List String)) (found : (List Lone)) : Outcome (List Lone) := __kayo_fn_uw_spread_fuel defaultFuel th ways found
end
def __kayo_fn_whole_call (th : Theory) (p : KorePattern) : (Option KoreSort) :=
  Id.run ((match p with | (KorePattern.App (KoreApp.App f _ _)) => (if (KayoSet.contains (th).funcs f) then (let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym _ _ (KoreSort.App n ss))) => (pure (Option.some (KoreSort.App n ss))) | _ => (pure Option.none))) else (pure Option.none)) | _ => (pure Option.none)) : Id (Option KoreSort))
@[expose] def __kayo_fn_lone_sorts (th : Theory) : Outcome (List Lone) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_asserted th)); (let facts := __k_lv_0; (do let __k_lv_5 ← (do let __k_fl_1 ← (pure facts); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (let __k_scrut_4 := (__kayo_fn_one_way p); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_2); (let ways := __k_lv_5; (do let __k_lv_12 ← (do let __k_fl_6 ← (pure facts); let __k_fi_7 ← (pure ([] : List Lone)); __k_fl_6.foldlM (fun acc p => (do let __k_scrut_11 ← (do let __k_t1_8 ← (KayoBody.lift (__kayo_fn_pinned p)); let __k_t2_10 ← (do let __k_t2_9 ← (KayoBody.lift (__kayo_fn_bool_split th ways p)); pure ((__kayo_fn_whole_call th p), __k_t2_9)); pure (__k_t1_8, __k_t2_10)); (match __k_scrut_11 with | ((Option.some s), (_, _)) => (pure (__kayo_fn_uw_noted acc s ([] : List String))) | (_, ((Option.some s), _)) => (pure (__kayo_fn_uw_noted acc s ([] : List String))) | (_, (_, (Option.some s))) => (pure (__kayo_fn_uw_noted acc s ([] : List String))) | _ => (pure acc)))) __k_fi_7); (let told := __k_lv_12; (do let __k_lv_16 ← (do let __k_fl_13 ← (pure ways); let __k_fi_14 ← (pure told); __k_fl_13.foldlM (fun acc f => (do let __k_scrut_15 ← (KayoLift.kLift (__kayo_fn_payload_pinned th f)); (match __k_scrut_15 with | (Option.some s) => (pure (__kayo_fn_uw_noted acc s ([] : List String))) | Option.none => (pure acc)))) __k_fi_14); (let hooked := __k_lv_16; (do let __k_lv_20 ← (do let __k_fl_17 ← (if ((__kayo_fn_reading th "injective-function-symbol-meaning") == (Option.some "no-meaning")) then (pure ([] : List String)) else (pure (__kayo_fn_uw_marked_injective th))); let __k_fi_18 ← (pure hooked); __k_fl_17.foldlM (fun acc f => (do let __k_scrut_19 ← (KayoLift.kLift (__kayo_fn_payload_pinned th f)); (match __k_scrut_19 with | (Option.some s) => (pure (__kayo_fn_uw_noted acc s [LONE_BY_MARK])) | Option.none => (pure acc)))) __k_fi_18); (let marked := __k_lv_20; (do let __k_lv_24 ← (do let __k_fl_21 ← (pure (__kayo_fn_result_sorts th)); let __k_fi_22 ← (pure marked); __k_fl_21.foldlM (fun acc s => (do let __k_if_23 ← (if ((__kayo_fn_reading th "constructor-attribute-meaning") != (Option.some "stated-laws-only")) then (pure (__kayo_fn_sole_generator th s)) else pure false); if __k_if_23 then (pure (__kayo_fn_uw_noted acc s [LONE_BY_CTOR])) else (pure acc))) __k_fi_22); (let grown := __k_lv_24; (KayoBody.lift (__kayo_fn_uw_spread th ways grown)))))))))))))) : KayoBody Unit Unit Empty (List Lone)).run (fun _ => .timeout)
@[expose] def __kayo_fn_written_out (th : Theory) (p : KorePattern) : Outcome (KorePattern × (List String)) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_filled th p)); (let q := __k_lv_0; (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_holds_unwritten th q)); if __k_if_1 then (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_lone_sorts th)); KayoBody.lift (__kayo_fn_collapsed th __k_arg_2 q)) else (pure (q, ([] : List String)))))) : KayoBody Unit Unit Empty (KorePattern × (List String))).run (fun _ => .timeout)

end KayoSpec
