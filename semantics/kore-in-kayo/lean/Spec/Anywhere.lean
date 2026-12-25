module
public import Spec.AnywhereDecls
public import Spec.AnywhereCmp
public import Spec.AnywhereCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Signature
public import Spec.Theory
public import Spec.HookViews
public import Spec.Overload

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_aw_decls (ss : (List KoreSentence)) : (List Decl_m8anywhere) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List Decl_m8anywhere)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_3 ← (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) args r attrs) => (pure (Option.some ({ name := n, args := args, result := r, attrs := attrs } : Decl_m8anywhere))) | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) args r attrs) => (pure (Option.some ({ name := n, args := args, result := r, attrs := attrs } : Decl_m8anywhere))) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List Decl_m8anywhere))
def __kayo_fn_aw_asked (p : KorePattern) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_flatten_and p)); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let q := __fold_el_1; (do let __k_if_3 ← (match q with | (KorePattern.Top _) => (pure false) | _ => (pure true)); if __k_if_3 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
@[expose] section
inductive kayo_aw_sideIn where
  | call_aw_side (p : KorePattern)
inductive kayo_aw_sideOut where
  | ret_aw_side : KorePattern → kayo_aw_sideOut
abbrev __kayo_req_aw_side {ε : Type} (p : KorePattern) : KayoBody kayo_aw_sideIn kayo_aw_sideOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_aw_side p)) fun
    | .ret_aw_side v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_aw_side (p : KorePattern) : KayoBody kayo_aw_sideIn kayo_aw_sideOut Empty KorePattern :=
  (match p with | (KorePattern.And _ xs) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_aw_asked p)); (match __k_scrut_0 with | [x] => (do let __k_if_1 ← (if ((UInt64.ofNat (xs).length) == (1 : UInt64)) then (pure (x == p)) else pure false); if __k_if_1 then (pure p) else ((__kayo_req_aw_side x))) | _ => (pure p))) | _ => (pure p))
def kayo_aw_side_body : kayo_aw_sideIn → KayoBody kayo_aw_sideIn kayo_aw_sideOut Empty kayo_aw_sideOut
  | .call_aw_side p => do let v ← __kayo_body_aw_side p; pure (.ret_aw_side v)
def kayo_aw_side_step (r : kayo_aw_sideIn → Outcome kayo_aw_sideOut) (s : kayo_aw_sideIn) := (kayo_aw_side_body s).run r
theorem kayo_aw_side_fuel_mono : FuelMono (runFuel kayo_aw_side_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_aw_side_body)
def __kayo_fn_aw_side_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_aw_side_step fuel (.call_aw_side p) with
  | .ret_aw_side v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_aw_side := @__kayo_fn_aw_side_fuel
def __kayo_fn_aw_side (p : KorePattern) : Outcome KorePattern := __kayo_fn_aw_side_fuel defaultFuel p
end
def __kayo_fn_aw_equations (ss : (List KoreSentence)) : Outcome (List ((List KorePattern) × (KoreSort × (KorePattern × KorePattern)))) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List ((List KorePattern) × (KoreSort × (KorePattern × KorePattern))))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_15 ← (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_3 ← (if (!(__kayo_fn_bare attrs "anywhere")) then pure true else (KayoBody.lift (__kayo_fn_simplification_attr attrs))); if __k_if_3 then (pure Option.none) else (match body with | (KorePattern.Equals s _ l r) => (do let __k_arg_8 ← (do let __k_t2_7 ← (do let __k_t2_6 ← (do let __k_t1_4 ← (KayoBody.lift (__kayo_fn_aw_side l)); let __k_t2_5 ← (KayoBody.lift (__kayo_fn_aw_side r)); pure (__k_t1_4, __k_t2_5)); pure (s, __k_t2_6)); pure (([] : List KorePattern), __k_t2_7)); pure (Option.some __k_arg_8)) | (KorePattern.Implies _ p (KorePattern.Equals s _ l r)) => (do let __k_arg_14 ← (do let __k_t1_9 ← (KayoBody.lift (__kayo_fn_aw_asked p)); let __k_t2_13 ← (do let __k_t2_12 ← (do let __k_t1_10 ← (KayoBody.lift (__kayo_fn_aw_side l)); let __k_t2_11 ← (KayoBody.lift (__kayo_fn_aw_side r)); pure (__k_t1_10, __k_t2_11)); pure (s, __k_t2_12)); pure (__k_t1_9, __k_t2_13)); pure (Option.some __k_arg_14)) | _ => (pure Option.none))) | _ => (pure Option.none)); (match __k_scrut_15 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : KayoBody Unit Unit Empty (List ((List KorePattern) × (KoreSort × (KorePattern × KorePattern))))).run (fun _ => .timeout)
def __kayo_fn_aw_collapses (d : Decl_m8anywhere) : Bool :=
  Id.run ((if (__kayo_fn_has_unit (d).attrs) then pure true else (pure (__kayo_fn_bare (d).attrs "idem"))) : Id Bool)
def __kayo_fn_aw_free (named : (KayoSet String)) (d : Decl_m8anywhere) : Bool :=
  Id.run ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (!(__kayo_fn_has_attr (d).attrs "function")) then (pure (!(__kayo_fn_has_attr (d).attrs "hook"))) else pure false); if __k_sc_0 then (pure (!(__kayo_fn_has_attr (d).attrs "sortInjection"))) else pure false); if __k_sc_1 then (pure (!(__kayo_fn_aw_collapses d))) else pure false); if __k_sc_2 then (pure (!(KayoSet.contains named (d).name))) else pure false) : Id Bool)
def __kayo_fn_aw_identity (asked : (List KorePattern)) (l : KorePattern) (r : KorePattern) : (Option (String × String)) :=
  Id.run ((do let __k_lv_0 ← (match asked with | [(KorePattern.In _ _ (KorePattern.ElemVar v) (KorePattern.App (KoreApp.App c [] [])))] => (pure (Option.some (v, c))) | [(KorePattern.In _ _ (KorePattern.App (KoreApp.App c [] [])) (KorePattern.ElemVar v))] => (pure (Option.some (v, c))) | _ => (pure Option.none)); (let point := __k_lv_0; (let __k_scrut_1 := (point, (l, r)); (match __k_scrut_1 with | ((Option.some (v, c)), ((KorePattern.App (KoreApp.App f [] [x])), (KorePattern.App (KoreApp.App g [] [y])))) => (let here := (KorePattern.ElemVar v); (let there := (KorePattern.App (KoreApp.App c ([] : List KoreSort) ([] : List KorePattern))); (do let __k_if_5 ← (if (f == g) then (do let __k_sc_4 ← (if (x == here) then (pure (y == there)) else pure false); if __k_sc_4 then pure true else (if (x == there) then (pure (y == here)) else pure false)) else pure false); if __k_if_5 then (pure (Option.some (f, c))) else (pure Option.none)))) | _ => (pure Option.none))))) : Id (Option (String × String)))
@[expose] section
inductive kayo_aw_holdsIn where
  | call_aw_holds (v : KoreElemVar) (p : KorePattern)
inductive kayo_aw_holdsOut where
  | ret_aw_holds : Bool → kayo_aw_holdsOut
abbrev __kayo_req_aw_holds {ε : Type} (v : KoreElemVar) (p : KorePattern) : KayoBody kayo_aw_holdsIn kayo_aw_holdsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_aw_holds v p)) fun
    | .ret_aw_holds v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_aw_holds (v : KoreElemVar) (p : KorePattern) : KayoBody kayo_aw_holdsIn kayo_aw_holdsOut Empty Bool :=
  (match p with | (KorePattern.ElemVar w) => (pure (v == w)) | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_aw_holds v x)))) __k_fi_1) | (KorePattern.And _ ps) => (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_aw_holds v x)))) __k_fi_3) | _ => (pure false))
def kayo_aw_holds_body : kayo_aw_holdsIn → KayoBody kayo_aw_holdsIn kayo_aw_holdsOut Empty kayo_aw_holdsOut
  | .call_aw_holds v p => do let v ← __kayo_body_aw_holds v p; pure (.ret_aw_holds v)
def kayo_aw_holds_step (r : kayo_aw_holdsIn → Outcome kayo_aw_holdsOut) (s : kayo_aw_holdsIn) := (kayo_aw_holds_body s).run r
theorem kayo_aw_holds_fuel_mono : FuelMono (runFuel kayo_aw_holds_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_aw_holds_body)
def __kayo_fn_aw_holds_fuel (fuel : Nat) (v : KoreElemVar) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_aw_holds_step fuel (.call_aw_holds v p) with
  | .ret_aw_holds v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_aw_holds := @__kayo_fn_aw_holds_fuel
def __kayo_fn_aw_holds (v : KoreElemVar) (p : KorePattern) : Outcome Bool := __kayo_fn_aw_holds_fuel defaultFuel v p
end
def __kayo_fn_aw_named (p : KorePattern) (side : KorePattern) : Outcome Bool :=
  ((match p with | (KorePattern.ElemVar v) => (KayoBody.lift (__kayo_fn_aw_holds v side)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_aw_root (p : KorePattern) : (Option String) :=
  (match p with | (KorePattern.App (KoreApp.App f _ _)) => (Option.some f) | _ => Option.none)
def __kayo_fn_aw_binds (asked : (List KorePattern)) (side : KorePattern) : Outcome Bool :=
  ((if ((__kayo_fn_aw_root side) != Option.none) then (do let __k_fl_0 ← (pure asked); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc q => (if acc then (match q with | (KorePattern.In _ _ a b) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_aw_named a side)); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_aw_named b side))) | _ => (pure true)) else pure false)) __k_fi_1) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_aw_key (asked : (List KorePattern)) (l : KorePattern) (r : KorePattern) : Outcome (Option String) :=
  ((do let __k_lv_4 ← (do let __k_if_2 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_aw_binds asked l)); let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_aw_binds asked r)); pure (__k_cmp_0 != __k_cmp_1)); if __k_if_2 then (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_aw_binds asked l)); if __k_if_3 then (pure l) else (pure r)) else (if ((__kayo_fn_aw_root l) == (__kayo_fn_aw_root r)) then (pure l) else (pure (KorePattern.StrLit "")))); (let matched := __k_lv_4; (match matched with | (KorePattern.App (KoreApp.App f [] _)) => (pure (Option.some f)) | _ => (pure Option.none)))) : KayoBody Unit Unit Empty (Option String)).run (fun _ => .timeout)
def __kayo_fn_aw_same_sort (a : KoreSort) (b : KoreSort) : Outcome Bool :=
  ((do let __k_sc_0 ← (if (a == b) then pure true else (KayoBody.lift (__kayo_fn_open_sort a))); if __k_sc_0 then pure true else (KayoBody.lift (__kayo_fn_open_sort b))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_aw_bounded (free : (KayoSet String)) («class» : (KayoSet String)) («at» : KoreSort) (r : Root) : Outcome Bool :=
  ((let __k_scrut_0 := ((r).left, (r).right); (match __k_scrut_0 with | ((Option.some a), (Option.some b)) => (do let __k_sc_2 ← (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_aw_same_sort (r).sort «at»)); pure (!__k_nb_1)); if __k_sc_2 then pure true else (if (KayoSet.contains free a) then (pure (KayoSet.contains free b)) else pure false)) | ((Option.some a), Option.none) => (if (!(KayoSet.contains «class» a)) then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_aw_same_sort (r).sort «at»)); pure (!__k_nb_3)) else pure false) | (Option.none, (Option.some b)) => (if (!(KayoSet.contains «class» b)) then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_aw_same_sort (r).sort «at»)); pure (!__k_nb_4)) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_aw_classIn where
  | call_aw_class (roots : (List Root)) (work : (List String)) (seen : (KayoSet String))
inductive kayo_aw_classOut where
  | ret_aw_class : (KayoSet String) → kayo_aw_classOut
abbrev __kayo_req_aw_class {ε : Type} (roots : (List Root)) (work : (List String)) (seen : (KayoSet String)) : KayoBody kayo_aw_classIn kayo_aw_classOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_aw_class roots work seen)) fun
    | .ret_aw_class v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_aw_class (roots : (List Root)) (work : (List String)) (seen : (KayoSet String)) : KayoBody kayo_aw_classIn kayo_aw_classOut Empty (KayoSet String) :=
  (match work with | [] => (pure seen) | (f :: rest) => (if (KayoSet.contains seen f) then ((__kayo_req_aw_class roots rest seen)) else (do let __k_arg_3 ← (do let __k_fl_0 ← (pure roots); let __k_fi_1 ← (pure rest); __k_fl_0.foldlM (fun acc r => (let __k_scrut_2 := ((r).left, (r).right); (match __k_scrut_2 with | ((Option.some a), (Option.some b)) => (if (a == f) then (pure (acc ++ [b])) else (if (b == f) then (pure (acc ++ [a])) else (pure acc))) | _ => (pure acc)))) __k_fi_1); (__kayo_req_aw_class roots __k_arg_3 (KayoSet.insert seen f)))))
def kayo_aw_class_body : kayo_aw_classIn → KayoBody kayo_aw_classIn kayo_aw_classOut Empty kayo_aw_classOut
  | .call_aw_class roots work seen => do let v ← __kayo_body_aw_class roots work seen; pure (.ret_aw_class v)
def kayo_aw_class_step (r : kayo_aw_classIn → Outcome kayo_aw_classOut) (s : kayo_aw_classIn) := (kayo_aw_class_body s).run r
theorem kayo_aw_class_fuel_mono : FuelMono (runFuel kayo_aw_class_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_aw_class_body)
def __kayo_fn_aw_class_fuel (fuel : Nat) (roots : (List Root)) (work : (List String)) (seen : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_aw_class_step fuel (.call_aw_class roots work seen) with
  | .ret_aw_class v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_aw_class := @__kayo_fn_aw_class_fuel
def __kayo_fn_aw_class (roots : (List Root)) (work : (List String)) (seen : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_aw_class_fuel defaultFuel roots work seen
end
def __kayo_fn_aw_partner (named : (KayoSet String)) («at» : KoreSort) (d : Decl_m8anywhere) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if ((d).result == «at») then (pure (__kayo_fn_bare (d).attrs "constructor")) else pure false); if __k_sc_0 then (pure (__kayo_fn_aw_free named d)) else pure false); if __k_sc_1 then (do let __k_nb_2 ← (if ((d).args == [«at», «at»]) then (if (__kayo_fn_bare (d).attrs "comm") then pure true else (pure (__kayo_fn_bare (d).attrs "assoc"))) else pure false); pure (!__k_nb_2)) else pure false) : Id Bool)
def __kayo_fn_aw_pairs (roots : (List Root)) (decls : (List Decl_m8anywhere)) (named : (KayoSet String)) (free : (KayoSet String)) (f : Decl_m8anywhere) (acc : (List String)) : Outcome (List String) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_aw_class roots [(f).name] (KayoSet.empty : KayoSet String))); (let «class» := __k_lv_0; (do let __k_lv_8 ← (do let __k_sc_3 ← (do let __k_fl_1 ← (pure roots); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun ok r => (if ok then (KayoBody.lift (__kayo_fn_aw_bounded free «class» (f).result r)) else pure false)) __k_fi_2); if __k_sc_3 then (do let __k_fl_4 ← (pure decls); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun ok d => (do let __k_sc_6 ← (if ok then (if (!(KayoSet.contains «class» (d).name)) then pure true else (pure (__kayo_fn_aw_free named d))) else pure false); if __k_sc_6 then (do let __k_nb_7 ← (if (__kayo_fn_aw_collapses d) then (pure ((d).result == (f).result)) else pure false); pure (!__k_nb_7)) else pure false)) __k_fi_5) else pure false); (let bounded := __k_lv_8; (if bounded then (do let __k_fl_9 ← (pure decls); let __k_fi_10 ← (pure acc); __k_fl_9.foldlM (fun m d => (do let __k_if_11 ← (if (!(KayoSet.contains «class» (d).name)) then (pure (__kayo_fn_aw_partner named (f).result d)) else pure false); if __k_if_11 then (pure (m ++ [(__kayo_fn_apart_key_m8overload (f).name (d).name), (__kayo_fn_apart_key_m8overload (d).name (f).name)])) else (pure m))) __k_fi_10) else (pure acc)))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_anywhere_facts (ss : (List KoreSentence)) : Outcome Anywhere :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_aw_equations ss)); (let eqs := __k_lv_0; (if (eqs == ([] : List ((List KorePattern) × (KoreSort × (KorePattern × KorePattern))))) then (pure (__kayo_fn_no_anywhere )) else (do let __k_lv_3 ← (do let __k_fl_1 ← (pure ss); let __k_fi_2 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_1.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ _ attrs) => (pure (__kayo_fn_attr_names attrs acc)) | _ => (pure acc))) __k_fi_2); (let named := __k_lv_3; (let decls := (__kayo_fn_aw_decls ss); (do let __k_lv_7 ← (do let __k_fl_5 ← (pure decls); let __k_fi_6 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_5.foldlM (fun acc d => (if (__kayo_fn_aw_free named d) then (pure (KayoSet.insert acc (d).name)) else (pure acc))) __k_fi_6); (let free := __k_lv_7; (do let __k_lv_17 ← (do let __k_fl_8 ← (pure eqs); let __k_fi_9 ← (pure ([] : List Root)); __k_fl_8.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_10 ← (pure __fold_el_1); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let __k_p1_13 := (__k_p2_12).1; let __k_p2_14 := (__k_p2_12).2; (let s := __k_p1_13; (let __k_p1_15 := (__k_p2_14).1; let __k_p2_16 := (__k_p2_14).2; (let l := __k_p1_15; (let r := __k_p2_16; (pure (__fold_acc_0 ++ [({ left := (__kayo_fn_aw_root l), right := (__kayo_fn_aw_root r), sort := s } : Root)])))))))))) __k_fi_9); (let roots := __k_lv_17; (do let __k_lv_29 ← (do let __k_fl_18 ← (pure eqs); let __k_fi_19 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_18.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_21 ← (pure __fold_elem); (let __k_p1_23 := (__k_lv_21).1; let __k_p2_24 := (__k_lv_21).2; (let asked := __k_p1_23; (let __k_p1_25 := (__k_p2_24).1; let __k_p2_26 := (__k_p2_24).2; (let __k_p1_27 := (__k_p2_26).1; let __k_p2_28 := (__k_p2_26).2; (let l := __k_p1_27; (let r := __k_p2_28; (do let __k_scrut_22 ← (KayoBody.lift (__kayo_fn_aw_key asked l r)); (match __k_scrut_22 with | (Option.some f) => (pure (KayoSet.insert acc f)) | Option.none => (pure acc)))))))))))) __k_fi_19); (let keys := __k_lv_29; (do let __k_lv_34 ← (do let __k_fl_30 ← (pure decls); let __k_fi_31 ← (pure ([] : List String)); __k_fl_30.foldlM (fun acc d => (do let __k_if_33 ← (do let __k_sc_32 ← (if (KayoSet.contains keys (d).name) then (pure (!(__kayo_fn_has_attr (d).attrs "function"))) else pure false); if __k_sc_32 then (pure (!(__kayo_fn_bare (d).attrs "constructor"))) else pure false); if __k_if_33 then (KayoBody.lift (__kayo_fn_aw_pairs roots decls named free d acc)) else (pure acc))) __k_fi_31); (let pairs := __k_lv_34; (do let __k_lv_43 ← (match eqs with | [(asked, (_, (l, r)))] => (let __k_scrut_35 := (__kayo_fn_aw_identity asked l r); (match __k_scrut_35 with | (Option.some (f, c)) => (do let __k_if_42 ← (do let __k_sc_38 ← (do let __k_fl_36 ← (pure pairs); let __k_fi_37 ← (pure false); __k_fl_36.foldlM (fun acc k => (if acc then pure true else (pure (k == (__kayo_fn_apart_key_m8overload f c))))) __k_fi_37); if __k_sc_38 then (do let __k_nb_41 ← (do let __k_fl_39 ← (pure decls); let __k_fi_40 ← (pure false); __k_fl_39.foldlM (fun acc d => (if acc then pure true else (if ((d).name == f) then (if (__kayo_fn_bare (d).attrs "comm") then pure true else (pure (__kayo_fn_bare (d).attrs "assoc"))) else pure false))) __k_fi_40); pure (!__k_nb_41)) else pure false); if __k_if_42 then (pure (KayoSet.insert (KayoSet.empty : KayoSet String) f)) else (pure (KayoSet.empty : KayoSet String))) | Option.none => (pure (KayoSet.empty : KayoSet String)))) | _ => (pure (KayoSet.empty : KayoSet String))); (let fixed := __k_lv_43; (pure ({ apart := pairs, fixed := fixed } : Anywhere)))))))))))))))))) : KayoBody Unit Unit Empty Anywhere).run (fun _ => .timeout)

end KayoSpec
