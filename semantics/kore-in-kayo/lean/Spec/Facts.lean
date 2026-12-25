module
public import Spec.FactsDecls
public import Spec.FactsCmp
public import Spec.FactsCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Theory
public import Spec.Signature
public import Spec.Refute
public import Spec.Values
public import Spec.Pretty
public import Spec.HookViews
public import Spec.Unwritten

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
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
@[expose] def __kayo_fn_sort_of (th : Theory) (p : KorePattern) : Outcome (Option KoreSort) :=
  ((match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar _ s)) => (pure (Option.some s)) | (KorePattern.Dv s _) => (pure (Option.some s)) | (KorePattern.App (KoreApp.App f ss _)) => (let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym ps _ r)) => (if ((UInt64.ofNat (ps).length) == (UInt64.ofNat (ss).length)) then (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss r)); pure (Option.some __k_arg_1)) else (pure Option.none)) | Option.none => (pure Option.none))) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
def __kayo_fn_fc_add (th : Theory) (us : (KayoMap String (List KorePattern))) (p : KorePattern) : Outcome (KayoMap String (List KorePattern)) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_sort_of th p)); (match __k_scrut_0 with | (Option.some s) => (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_sort_key s)); (let key := __k_lv_1; (let old := (KayoMap.getOr us key ([] : List KorePattern)); (do let __k_if_8 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_fc_one th p)); pure (!__k_nb_3)); if __k_sc_4 then pure true else (pure (decide ((Int.ofNat (UInt64.ofNat (old).length).toNat) >= FC_TERMS)))); if __k_sc_5 then pure true else (do let __k_fl_6 ← (pure old); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc x => (if acc then pure true else (pure (x == p)))) __k_fi_7)); if __k_if_8 then (pure us) else (pure (KayoMap.insert us key (old ++ [p]))))))) | Option.none => (pure us))) : KayoBody Unit Unit Empty (KayoMap String (List KorePattern))).run (fun _ => .timeout)
def __kayo_fn_fc_apart_bodies (th : Theory) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_scrut_5 ← (match x with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_4 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_rf_asserted body attrs)); if __k_sc_3 then (pure ((__kayo_fn_apart_heads body) != Option.none)) else pure false); if __k_if_4 then (pure (Option.some body)) else (pure Option.none)) | _ => (pure Option.none)); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_fc_children (p : KorePattern) : (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => ps | (KorePattern.Not _ x) => [x] | (KorePattern.And _ xs) => xs | (KorePattern.Or _ xs) => xs | (KorePattern.Implies _ x y) => [x, y] | (KorePattern.Iff _ x y) => [x, y] | (KorePattern.Exists _ _ x) => [x] | (KorePattern.Forall _ _ x) => [x] | (KorePattern.Ceil _ _ x) => [x] | (KorePattern.Floor _ _ x) => [x] | (KorePattern.Equals _ _ x y) => [x, y] | (KorePattern.In _ _ x y) => [x, y] | _ => [])
@[expose] section
inductive kayo_fc_varsIn where
  | call_fc_vars (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar))
inductive kayo_fc_varsOut where
  | ret_fc_vars : (List KoreElemVar) → kayo_fc_varsOut
abbrev __kayo_req_fc_vars {ε : Type} (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) : KayoBody kayo_fc_varsIn kayo_fc_varsOut ε (List KoreElemVar) :=
  KayoBody.bind (KayoBody.request (.call_fc_vars p bound acc)) fun
    | .ret_fc_vars v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_vars (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) : KayoBody kayo_fc_varsIn kayo_fc_varsOut Empty (List KoreElemVar) :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_if_6 ← (do let __k_sc_3 ← (do let __k_fl_0 ← (pure bound); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun b k => (if b then pure true else (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (k == __k_cmp_2)))) __k_fi_1); if __k_sc_3 then pure true else (do let __k_fl_4 ← (pure acc); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b w => (if b then pure true else (pure (w == (KoreElemVar.ElemVar n s))))) __k_fi_5)); if __k_if_6 then (pure acc) else (pure (acc ++ [(KoreElemVar.ElemVar n s)]))) | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_8 ← (do let __k_e_7 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (bound ++ [__k_e_7])); (__kayo_req_fc_vars x __k_arg_8 acc)) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_10 ← (do let __k_e_9 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (bound ++ [__k_e_9])); (__kayo_req_fc_vars x __k_arg_10 acc)) | _ => (do let __k_fl_11 ← (pure (__kayo_fn_fc_children p)); let __k_fi_12 ← (pure acc); __k_fl_11.foldlM (fun a x => ((__kayo_req_fc_vars x bound a))) __k_fi_12))
def kayo_fc_vars_body : kayo_fc_varsIn → KayoBody kayo_fc_varsIn kayo_fc_varsOut Empty kayo_fc_varsOut
  | .call_fc_vars p bound acc => do let v ← __kayo_body_fc_vars p bound acc; pure (.ret_fc_vars v)
def kayo_fc_vars_step (r : kayo_fc_varsIn → Outcome kayo_fc_varsOut) (s : kayo_fc_varsIn) := (kayo_fc_vars_body s).run r
theorem kayo_fc_vars_fuel_mono : FuelMono (runFuel kayo_fc_vars_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_vars_body)
def __kayo_fn_fc_vars_fuel (fuel : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) : Outcome (List KoreElemVar) := do
  match ← runFuel kayo_fc_vars_step fuel (.call_fc_vars p bound acc) with
  | .ret_fc_vars v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_vars := @__kayo_fn_fc_vars_fuel
def __kayo_fn_fc_vars (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) : Outcome (List KoreElemVar) := __kayo_fn_fc_vars_fuel defaultFuel p bound acc
end
def __kayo_fn_fc_law (r : KoreSort) (l : KorePattern) (m : KorePattern) : Outcome KorePattern :=
  ((let p := (KorePattern.Equals r (KoreSort.Var "R") l m); (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_fc_vars p ([] : List String) ([] : List KoreElemVar))); let __k_fi_2 ← (pure p); __k_fl_1.foldlM (fun b v => (pure (KorePattern.Forall (KoreSort.Var "R") v b))) __k_fi_2)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_fc_law_app (f : String) (x : KorePattern) (y : KorePattern) : KorePattern :=
  (KorePattern.App (KoreApp.App f [] [x, y]))
def __kayo_fn_fc_law_var (r : KoreSort) (n : String) : KorePattern :=
  (KorePattern.ElemVar (KoreElemVar.ElemVar n r))
def __kayo_fn_fc_laws (f : String) (r : KoreSort) (attrs : (List KoreApp)) : Outcome (List KorePattern) :=
  ((let x := (__kayo_fn_fc_law_var r "VarLaw0"); (let y := (__kayo_fn_fc_law_var r "VarLaw1"); (let z := (__kayo_fn_fc_law_var r "VarLaw2"); (do let __k_lv_4 ← (if (__kayo_fn_bare attrs "comm") then (do let __k_el_3 ← (KayoBody.lift (__kayo_fn_fc_law r (__kayo_fn_fc_law_app f x y) (__kayo_fn_fc_law_app f y x))); pure [__k_el_3]) else (pure ([] : List KorePattern))); (let comm := __k_lv_4; (do let __k_lv_6 ← (if (__kayo_fn_bare attrs "assoc") then (do let __k_el_5 ← (KayoBody.lift (__kayo_fn_fc_law r (__kayo_fn_fc_law_app f (__kayo_fn_fc_law_app f x y) z) (__kayo_fn_fc_law_app f x (__kayo_fn_fc_law_app f y z)))); pure [__k_el_5]) else (pure ([] : List KorePattern))); (let assoc := __k_lv_6; (do let __k_lv_8 ← (if (__kayo_fn_bare attrs "idem") then (do let __k_el_7 ← (KayoBody.lift (__kayo_fn_fc_law r (__kayo_fn_fc_law_app f x x) x)); pure [__k_el_7]) else (pure ([] : List KorePattern))); (let idem := __k_lv_8; (pure ((comm ++ assoc) ++ idem))))))))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_fc_units (th : Theory) (f : String) (r : KoreSort) : Outcome (List KorePattern) :=
  ((let __k_scrut_0 := (KayoMap.get (th).units f); (match __k_scrut_0 with | (Option.some e) => (let x := (__kayo_fn_fc_law_var r "VarLaw0"); (let one := (KorePattern.App (KoreApp.App e ([] : List KoreSort) ([] : List KorePattern))); (do let __k_el_3 ← (KayoBody.lift (__kayo_fn_fc_law r (__kayo_fn_fc_law_app f x one) x)); let __k_el_4 ← (KayoBody.lift (__kayo_fn_fc_law r (__kayo_fn_fc_law_app f one x) x)); pure [__k_el_3, __k_el_4]))) | Option.none => (pure ([] : List KorePattern)))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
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
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar _ s)) => (pure (acc ++ [s])) | (KorePattern.Exists _ (KoreElemVar.ElemVar _ s) x) => ((__kayo_req_fc_all_vars x (acc ++ [s]))) | (KorePattern.Forall _ (KoreElemVar.ElemVar _ s) x) => ((__kayo_req_fc_all_vars x (acc ++ [s]))) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_fc_children p)); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun a x => ((__kayo_req_fc_all_vars x a))) __k_fi_1))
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
  Id.run ((do let __k_lv_0 ← (match body with | (KorePattern.Equals _ _ l _) => (pure (Option.some l)) | (KorePattern.Implies _ _ (KorePattern.Equals _ _ l _)) => (pure (Option.some l)) | _ => (pure Option.none)); (let side := __k_lv_0; (match side with | (Option.some (KorePattern.App (KoreApp.App f _ _))) => (if (KayoSet.contains (th).funcs f) then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none)))) : Id (Option String))
def __kayo_fn_fc_prio (th : Theory) (attrs : (List KoreApp)) : Outcome Int :=
  ((do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_priority_of (th).readings "equation-owise-beside-priority" T425 attrs)); KayoLift.kLift (__kayo_checked_prio_value __k_arg_0)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_fc_outranked (th : Theory) (body : KorePattern) (attrs : (List KoreApp)) : Outcome Bool :=
  ((let __k_scrut_0 := (__kayo_fn_fc_head th body); (match __k_scrut_0 with | Option.none => (pure false) | (Option.some f) => (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_fc_prio th attrs)); (let mine := __k_lv_1; (if (decide (mine < (0 : Int))) then pure true else (do let __k_fl_2 ← (pure (th).sentences); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ other more) => (do let __k_sc_5 ← (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_rf_asserted other more)); if __k_sc_4 then (pure ((__kayo_fn_fc_head th other) == (Option.some f))) else pure false); if __k_sc_5 then (do let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_fc_prio th more)); pure (decide (__k_cmp_6 < mine))) else pure false) | _ => (pure false)))) __k_fi_3)))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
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
  (match p with | (KorePattern.Not s x) => (do let __k_scrut_0 ← ((__kayo_req_fc_simple x)); (match __k_scrut_0 with | (KorePattern.Not _ y) => (pure y) | (KorePattern.Top _) => (pure (KorePattern.Bottom s)) | (KorePattern.Bottom _) => (pure (KorePattern.Top s)) | y => (pure (KorePattern.Not s y)))) | (KorePattern.And s xs) => (do let __k_scrut_9 ← (do let __k_fl_1 ← (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure ([] : List KorePattern)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_6 ← ((__kayo_req_fc_simple x)); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_4); let __k_fi_2 ← (pure ([] : List KorePattern)); __k_fl_1.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_if_8 ← (match x with | (KorePattern.Top _) => (pure false) | _ => (pure true)); if __k_if_8 then (pure (__fold_acc_2 ++ [__fold_el_3])) else (pure __fold_acc_2)))) __k_fi_2); (match __k_scrut_9 with | [] => (pure (KorePattern.Top s)) | [x] => (pure x) | ys => (pure (KorePattern.And s ys)))) | (KorePattern.Or s xs) => (do let __k_scrut_18 ← (do let __k_fl_10 ← (do let __k_fl_12 ← (pure xs); let __k_fi_13 ← (pure ([] : List KorePattern)); __k_fl_12.foldlM (fun __fold_acc_4 __fold_el_5 => (let x := __fold_el_5; (do let __k_e_15 ← ((__kayo_req_fc_simple x)); pure (__fold_acc_4 ++ [__k_e_15])))) __k_fi_13); let __k_fi_11 ← (pure ([] : List KorePattern)); __k_fl_10.foldlM (fun __fold_acc_6 __fold_el_7 => (let x := __fold_el_7; (do let __k_if_17 ← (match x with | (KorePattern.Bottom _) => (pure false) | _ => (pure true)); if __k_if_17 then (pure (__fold_acc_6 ++ [__fold_el_7])) else (pure __fold_acc_6)))) __k_fi_11); (match __k_scrut_18 with | [] => (pure (KorePattern.Bottom s)) | [x] => (pure x) | ys => (pure (KorePattern.Or s ys)))) | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_ca_24 ← (do let __k_ca_23 ← (do let __k_fl_19 ← (pure ps); let __k_fi_20 ← (pure ([] : List KorePattern)); __k_fl_19.foldlM (fun __fold_acc_8 __fold_el_9 => (let x := __fold_el_9; (do let __k_e_22 ← ((__kayo_req_fc_simple x)); pure (__fold_acc_8 ++ [__k_e_22])))) __k_fi_20); pure (KoreApp.App f ss __k_ca_23)); pure (KorePattern.App __k_ca_24)) | (KorePattern.Equals a r x y) => (do let __k_ca_25 ← ((__kayo_req_fc_simple x)); let __k_ca_26 ← ((__kayo_req_fc_simple y)); pure (KorePattern.Equals a r __k_ca_25 __k_ca_26)) | (KorePattern.In a r x y) => (do let __k_ca_27 ← ((__kayo_req_fc_simple x)); let __k_ca_28 ← ((__kayo_req_fc_simple y)); pure (KorePattern.In a r __k_ca_27 __k_ca_28)) | (KorePattern.Ceil a r x) => (do let __k_ca_29 ← ((__kayo_req_fc_simple x)); pure (KorePattern.Ceil a r __k_ca_29)) | (KorePattern.Implies s x y) => (do let __k_ca_30 ← ((__kayo_req_fc_simple x)); let __k_ca_31 ← ((__kayo_req_fc_simple y)); pure (KorePattern.Implies s __k_ca_30 __k_ca_31)) | _ => (pure p))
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
def __kayo_fn_fc_written (th : Theory) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (do let __k_b_5 ← (do let __k_fl_2 ← (pure (th).aside); let __k_fi_3 ← (pure ([] : List KoreSentence)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (pure (__fold_acc_0 ++ [(KoreSentence.Axiom ([] : List String) p ([] : List KoreApp))])))) __k_fi_3); pure ((th).sentences ++ __k_b_5)); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_scrut_22 ← (match x with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_13 ← (do let __k_sc_12 ← (do let __k_sc_11 ← (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_rf_asserted body attrs)); pure (!__k_nb_7)); if __k_sc_8 then pure true else (KayoBody.lift (__kayo_fn_fc_outranked th body attrs))); if __k_sc_9 then pure true else (pure (__kayo_fn_rf_is_rule body))); if __k_sc_10 then pure true else (pure ((__kayo_fn_one_value_app body) != Option.none))); if __k_sc_11 then pure true else (pure ((__kayo_fn_apart_heads body) != Option.none))); if __k_sc_12 then pure true else (pure ((__kayo_fn_injective_app body) != Option.none))); if __k_if_13 then (pure Option.none) else (do let __k_lv_14 ← (KayoBody.lift (__kayo_fn_fc_simple body)); (let p := __k_lv_14; (do let __k_lv_17 ← (do let __k_fl_15 ← (KayoBody.lift (__kayo_fn_fc_vars p ([] : List String) ([] : List KoreElemVar))); let __k_fi_16 ← (pure p); __k_fl_15.foldlM (fun b v => (pure (KorePattern.Forall (KoreSort.Var "R") v b))) __k_fi_16); (let closed := __k_lv_17; (do let __k_lv_18 ← (KayoBody.lift (__kayo_fn_fc_all_vars p ([] : List KoreSort))); (let sorts := __k_lv_18; (do let __k_if_21 ← (do let __k_fl_19 ← (pure sorts); let __k_fi_20 ← (pure true); __k_fl_19.foldlM (fun acc s => (if acc then (KayoBody.lift (__kayo_fn_ground s)) else pure false)) __k_fi_20); if __k_if_21 then (pure (Option.some closed)) else (pure Option.none))))))))) | _ => (pure Option.none)); (match __k_scrut_22 with | (Option.some __fm_val_4) => (pure (__fold_acc_2 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_2))))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_fc_axioms (th : Theory) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (KayoBody.lift (__kayo_fn_fc_written th)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f []) args r attrs) => (do let __k_if_3 ← (do let __k_sc_2 ← (if (args == [r, r]) then (pure (!(KayoSet.contains (th).funcs f))) else pure false); if __k_sc_2 then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_if_3 then (do let __k_a_5 ← (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_fc_laws f r attrs)); pure (acc ++ __k_b_4)); let __k_b_6 ← (KayoBody.lift (__kayo_fn_fc_units th f r)); pure (__k_a_5 ++ __k_b_6)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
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
inductive kayo_fc_groundIn where
  | call_fc_ground (p : KorePattern) (acc : (List KorePattern))
inductive kayo_fc_groundOut where
  | ret_fc_ground : (List KorePattern) → kayo_fc_groundOut
abbrev __kayo_req_fc_ground {ε : Type} (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_fc_groundIn kayo_fc_groundOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_fc_ground p acc)) fun
    | .ret_fc_ground v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_ground (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_fc_groundIn kayo_fc_groundOut Empty (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_lv_2 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun a x => ((__kayo_req_fc_ground x a))) __k_fi_1); (let inner := __k_lv_2; (do let __k_if_5 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_fc_term p)); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_4)) else pure false); if __k_if_5 then (pure (inner ++ [p])) else (pure inner)))) | (KorePattern.Dv _ _) => (pure (acc ++ [p])) | _ => (do let __k_fl_6 ← (pure (__kayo_fn_fc_children p)); let __k_fi_7 ← (pure acc); __k_fl_6.foldlM (fun a x => ((__kayo_req_fc_ground x a))) __k_fi_7))
def kayo_fc_ground_body : kayo_fc_groundIn → KayoBody kayo_fc_groundIn kayo_fc_groundOut Empty kayo_fc_groundOut
  | .call_fc_ground p acc => do let v ← __kayo_body_fc_ground p acc; pure (.ret_fc_ground v)
def kayo_fc_ground_step (r : kayo_fc_groundIn → Outcome kayo_fc_groundOut) (s : kayo_fc_groundIn) := (kayo_fc_ground_body s).run r
theorem kayo_fc_ground_fuel_mono : FuelMono (runFuel kayo_fc_ground_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_ground_body)
def __kayo_fn_fc_ground_fuel (fuel : Nat) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_fc_ground_step fuel (.call_fc_ground p acc) with
  | .ret_fc_ground v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_ground := @__kayo_fn_fc_ground_fuel
def __kayo_fn_fc_ground (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_fc_ground_fuel defaultFuel p acc
end
def __kayo_fn_fc_at (us : (KayoMap String (List KorePattern))) (s : KoreSort) : Outcome (List KorePattern) :=
  ((do let __k_k_0 ← (KayoBody.lift (__kayo_fn_sort_key s)); pure (KayoMap.getOr us __k_k_0 ([] : List KorePattern))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
@[expose] def __kayo_fn_injective_head (th : Theory) (f : String) (fs : (List KoreSort)) : Outcome Bool :=
  ((if (!(KayoSet.contains ((th).ovl).lawful f)) then (do let __k_sc_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); if __k_sc_0 then pure true else (do let __k_e_1 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (KayoSet.contains (th).injective __k_e_1))); if __k_sc_2 then pure true else (if (__kayo_fn_ctors_rigid th) then (pure (KayoSet.contains (th).ctors f)) else pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_fc_images (th : Theory) (sorts : (List KoreSort)) (us : (KayoMap String (List KorePattern))) : Outcome (KayoMap String (List KorePattern)) :=
  ((do let __k_lv_13 ← (do let __k_fl_0 ← (pure (th).subsorts); let __k_fi_1 ← (pure us); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_11 := (__k_lv_3).1; let __k_p2_12 := (__k_lv_3).2; (let lo := __k_p1_11; (let hi := __k_p2_12; (do let __k_if_8 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_ground lo)); if __k_sc_4 then (KayoBody.lift (__kayo_fn_ground hi)) else pure false); if __k_sc_5 then (do let __k_fl_6 ← (pure sorts); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun b s => (if b then pure true else (pure (s == hi)))) __k_fi_7) else pure false); if __k_if_8 then (do let __k_fl_9 ← (KayoBody.lift (__kayo_fn_fc_at us lo)); let __k_fi_10 ← (pure acc); __k_fl_9.foldlM (fun a x => (KayoBody.lift (__kayo_fn_fc_add th a (KorePattern.App (KoreApp.App "inj" [lo, hi] [x]))))) __k_fi_10) else (pure acc)))))))) __k_fi_1); (let casts := __k_lv_13; (do let __k_fl_14 ← (pure ((th).syms).entries); let __k_fi_15 ← (pure casts); __k_fl_14.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_17 ← (pure __fold_elem); (let __k_p1_36 := (__k_lv_17).1; let __k_p2_37 := (__k_lv_17).2; (let f := __k_p1_36; (let info := __k_p2_37; (match info with | (SymInfo.Sym [] [lo] hi) => (do let __k_if_22 ← (do let __k_sc_21 ← (do let __k_sc_18 ← (if (!(KayoSet.contains (th).funcs f)) then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_sc_18 then (do let __k_fl_19 ← (pure sorts); let __k_fi_20 ← (pure false); __k_fl_19.foldlM (fun b s => (if b then pure true else (pure (s == hi)))) __k_fi_20) else pure false); if __k_sc_21 then (KayoBody.lift (__kayo_fn_injective_head th f ([] : List KoreSort))) else pure false); if __k_if_22 then (do let __k_fl_23 ← (KayoBody.lift (__kayo_fn_fc_at us lo)); let __k_fi_24 ← (pure acc); __k_fl_23.foldlM (fun a x => (KayoBody.lift (__kayo_fn_fc_add th a (KorePattern.App (KoreApp.App f ([] : List KoreSort) [x]))))) __k_fi_24) else (pure acc)) | (SymInfo.Sym [v] [(KoreSort.Var w)] hi) => (do let __k_if_31 ← (do let __k_sc_30 ← (do let __k_sc_29 ← (do let __k_sc_26 ← (do let __k_sc_25 ← (if (v == w) then (pure (!(KayoSet.contains (th).funcs f))) else pure false); if __k_sc_25 then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_sc_26 then (do let __k_fl_27 ← (pure sorts); let __k_fi_28 ← (pure false); __k_fl_27.foldlM (fun b s => (if b then pure true else (pure (s == hi)))) __k_fi_28) else pure false); if __k_sc_29 then (pure (__kayo_fn_ctors_rigid th)) else pure false); if __k_sc_30 then (pure (KayoSet.contains (th).ctors f)) else pure false); if __k_if_31 then (do let __k_fl_32 ← (pure (__kayo_fn_result_sorts th)); let __k_fi_33 ← (pure acc); __k_fl_32.foldlM (fun a lo => (if (lo == hi) then (pure a) else (do let __k_fl_34 ← (KayoBody.lift (__kayo_fn_fc_at us lo)); let __k_fi_35 ← (pure a); __k_fl_34.foldlM (fun b x => (KayoBody.lift (__kayo_fn_fc_add th b (KorePattern.App (KoreApp.App f [lo] [x]))))) __k_fi_35))) __k_fi_33) else (pure acc)) | _ => (pure acc)))))))) __k_fi_15))) : KayoBody Unit Unit Empty (KayoMap String (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_fc_nodeIn where
  | call_fc_node (th : Theory) (p : KorePattern) (m : (KayoMap String Node))
inductive kayo_fc_nodeOut where
  | ret_fc_node : (KayoMap String Node) → kayo_fc_nodeOut
abbrev __kayo_req_fc_node {ε : Type} (th : Theory) (p : KorePattern) (m : (KayoMap String Node)) : KayoBody kayo_fc_nodeIn kayo_fc_nodeOut ε (KayoMap String Node) :=
  KayoBody.bind (KayoBody.request (.call_fc_node th p m)) fun
    | .ret_fc_node v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_node (th : Theory) (p : KorePattern) (m : (KayoMap String Node)) : KayoBody kayo_fc_nodeIn kayo_fc_nodeOut Empty (KayoMap String Node) :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_print_pat p)); (let key := __k_lv_0; (if (KayoMap.contains m key) then (pure m) else (match p with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_m_3 ← (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure m); __k_fl_1.foldlM (fun a x => ((__kayo_req_fc_node th x a))) __k_fi_2); let __k_v_12 ← (do let __k_sf_4 ← (KayoBody.lift (__kayo_fn_head_key f fs)); let __k_sf_9 ← (do let __k_fl_5 ← (pure ps); let __k_fi_6 ← (pure ([] : List String)); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_8 ← (KayoBody.lift (__kayo_fn_print_pat x)); pure (__fold_acc_0 ++ [__k_e_8])))) __k_fi_6); let __k_sf_10 ← (KayoBody.lift (__kayo_fn_fc_one th p)); let __k_sf_11 ← (KayoBody.lift (__kayo_fn_injective_head th f fs)); pure ({ key := key, head := __k_sf_4, args := __k_sf_9, pat := p, one := __k_sf_10, way := __k_sf_11 } : Node)); pure (KayoMap.insert __k_m_3 key __k_v_12)) | _ => (pure (KayoMap.insert m key ({ key := key, head := "", args := ([] : List String), pat := p, one := true, way := false } : Node)))))))
def kayo_fc_node_body : kayo_fc_nodeIn → KayoBody kayo_fc_nodeIn kayo_fc_nodeOut Empty kayo_fc_nodeOut
  | .call_fc_node th p m => do let v ← __kayo_body_fc_node th p m; pure (.ret_fc_node v)
def kayo_fc_node_step (r : kayo_fc_nodeIn → Outcome kayo_fc_nodeOut) (s : kayo_fc_nodeIn) := (kayo_fc_node_body s).run r
theorem kayo_fc_node_fuel_mono : FuelMono (runFuel kayo_fc_node_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_node_body)
def __kayo_fn_fc_node_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (m : (KayoMap String Node)) : Outcome (KayoMap String Node) := do
  match ← runFuel kayo_fc_node_step fuel (.call_fc_node th p m) with
  | .ret_fc_node v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_node := @__kayo_fn_fc_node_fuel
def __kayo_fn_fc_node (th : Theory) (p : KorePattern) (m : (KayoMap String Node)) : Outcome (KayoMap String Node) := __kayo_fn_fc_node_fuel defaultFuel th p m
end
@[expose] section
inductive kayo_fc_nodesIn where
  | call_fc_nodes (th : Theory) (f : Fm) (m : (KayoMap String Node))
inductive kayo_fc_nodesOut where
  | ret_fc_nodes : (KayoMap String Node) → kayo_fc_nodesOut
abbrev __kayo_req_fc_nodes {ε : Type} (th : Theory) (f : Fm) (m : (KayoMap String Node)) : KayoBody kayo_fc_nodesIn kayo_fc_nodesOut ε (KayoMap String Node) :=
  KayoBody.bind (KayoBody.request (.call_fc_nodes th f m)) fun
    | .ret_fc_nodes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_nodes (th : Theory) (f : Fm) (m : (KayoMap String Node)) : KayoBody kayo_fc_nodesIn kayo_fc_nodesOut Empty (KayoMap String Node) :=
  (match f with | (Fm.Same _ _ a b) => (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_fc_node th a m)); KayoBody.lift (__kayo_fn_fc_node th b __k_arg_0)) | (Fm.Neg x) => ((__kayo_req_fc_nodes th x m)) | (Fm.All xs) => (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure m); __k_fl_1.foldlM (fun a x => ((__kayo_req_fc_nodes th x a))) __k_fi_2) | (Fm.Any xs) => (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure m); __k_fl_3.foldlM (fun a x => ((__kayo_req_fc_nodes th x a))) __k_fi_4) | _ => (pure m))
def kayo_fc_nodes_body : kayo_fc_nodesIn → KayoBody kayo_fc_nodesIn kayo_fc_nodesOut Empty kayo_fc_nodesOut
  | .call_fc_nodes th f m => do let v ← __kayo_body_fc_nodes th f m; pure (.ret_fc_nodes v)
def kayo_fc_nodes_step (r : kayo_fc_nodesIn → Outcome kayo_fc_nodesOut) (s : kayo_fc_nodesIn) := (kayo_fc_nodes_body s).run r
theorem kayo_fc_nodes_fuel_mono : FuelMono (runFuel kayo_fc_nodes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_nodes_body)
def __kayo_fn_fc_nodes_fuel (fuel : Nat) (th : Theory) (f : Fm) (m : (KayoMap String Node)) : Outcome (KayoMap String Node) := do
  match ← runFuel kayo_fc_nodes_step fuel (.call_fc_nodes th f m) with
  | .ret_fc_nodes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_nodes := @__kayo_fn_fc_nodes_fuel
def __kayo_fn_fc_nodes (th : Theory) (f : Fm) (m : (KayoMap String Node)) : Outcome (KayoMap String Node) := __kayo_fn_fc_nodes_fuel defaultFuel th f m
end
@[expose] section
inductive kayo_fc_pushIn where
  | call_fc_push (f : Fm) (neg : Bool)
inductive kayo_fc_pushOut where
  | ret_fc_push : Fm → kayo_fc_pushOut
abbrev __kayo_req_fc_push {ε : Type} (f : Fm) (neg : Bool) : KayoBody kayo_fc_pushIn kayo_fc_pushOut ε Fm :=
  KayoBody.bind (KayoBody.request (.call_fc_push f neg)) fun
    | .ret_fc_push v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_push (f : Fm) (neg : Bool) : KayoBody kayo_fc_pushIn kayo_fc_pushOut Empty Fm :=
  (match f with | (Fm.True ) => (if neg then (pure Fm.False) else (pure f)) | (Fm.False ) => (if neg then (pure Fm.True) else (pure f)) | (Fm.Neg x) => ((__kayo_req_fc_push x (!neg))) | (Fm.All xs) => (if neg then (do let __k_ca_4 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List Fm)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_fc_push x true)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (Fm.Any __k_ca_4)) else (do let __k_ca_9 ← (do let __k_fl_5 ← (pure xs); let __k_fi_6 ← (pure ([] : List Fm)); __k_fl_5.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_8 ← ((__kayo_req_fc_push x false)); pure (__fold_acc_2 ++ [__k_e_8])))) __k_fi_6); pure (Fm.All __k_ca_9))) | (Fm.Any xs) => (if neg then (do let __k_ca_14 ← (do let __k_fl_10 ← (pure xs); let __k_fi_11 ← (pure ([] : List Fm)); __k_fl_10.foldlM (fun __fold_acc_4 __fold_el_5 => (let x := __fold_el_5; (do let __k_e_13 ← ((__kayo_req_fc_push x true)); pure (__fold_acc_4 ++ [__k_e_13])))) __k_fi_11); pure (Fm.All __k_ca_14)) else (do let __k_ca_19 ← (do let __k_fl_15 ← (pure xs); let __k_fi_16 ← (pure ([] : List Fm)); __k_fl_15.foldlM (fun __fold_acc_6 __fold_el_7 => (let x := __fold_el_7; (do let __k_e_18 ← ((__kayo_req_fc_push x false)); pure (__fold_acc_6 ++ [__k_e_18])))) __k_fi_16); pure (Fm.Any __k_ca_19))) | _ => (if neg then (pure (Fm.Neg f)) else (pure f)))
def kayo_fc_push_body : kayo_fc_pushIn → KayoBody kayo_fc_pushIn kayo_fc_pushOut Empty kayo_fc_pushOut
  | .call_fc_push f neg => do let v ← __kayo_body_fc_push f neg; pure (.ret_fc_push v)
def kayo_fc_push_step (r : kayo_fc_pushIn → Outcome kayo_fc_pushOut) (s : kayo_fc_pushIn) := (kayo_fc_push_body s).run r
theorem kayo_fc_push_fuel_mono : FuelMono (runFuel kayo_fc_push_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_push_body)
def __kayo_fn_fc_push_fuel (fuel : Nat) (f : Fm) (neg : Bool) : Outcome Fm := do
  match ← runFuel kayo_fc_push_step fuel (.call_fc_push f neg) with
  | .ret_fc_push v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_push := @__kayo_fn_fc_push_fuel
def __kayo_fn_fc_push (f : Fm) (neg : Bool) : Outcome Fm := __kayo_fn_fc_push_fuel defaultFuel f neg
end
def __kayo_fn_fc_rep (reps : (KayoMap String String)) (k : String) : String :=
  Id.run ((pure (KayoMap.getOr reps k k)) : Id String)
def __kayo_fn_fc_sig (reps : (KayoMap String String)) (n : Node) : String :=
  Id.run ((do let __k_fl_0 ← (pure (n).args); let __k_fi_1 ← (pure (n).head); __k_fl_0.foldlM (fun acc k => (pure (KayoConcat.kConcat (KayoConcat.kConcat acc ",") (__kayo_fn_fc_rep reps k)))) __k_fi_1) : Id String)
def __kayo_fn_fc_union (reps : (KayoMap String String)) (a : String) (b : String) : (KayoMap String String) :=
  Id.run ((let ra := (__kayo_fn_fc_rep reps a); (let rb := (__kayo_fn_fc_rep reps b); (if (ra == rb) then (pure reps) else (do let __k_m_8 ← (do let __k_fl_2 ← (pure (reps).entries); let __k_fi_3 ← (pure reps); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let k := __k_p1_6; (let r := __k_p2_7; (if (r == ra) then (pure (KayoMap.insert acc k rb)) else (pure acc)))))))) __k_fi_3); pure (KayoMap.insert __k_m_8 ra rb))))) : Id (KayoMap String String))
@[expose] section
inductive kayo_fc_union_allIn where
  | call_fc_union_all (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String))
inductive kayo_fc_union_allOut where
  | ret_fc_union_all : (KayoMap String String) → kayo_fc_union_allOut
abbrev __kayo_req_fc_union_all {ε : Type} (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String)) : KayoBody kayo_fc_union_allIn kayo_fc_union_allOut ε (KayoMap String String) :=
  KayoBody.bind (KayoBody.request (.call_fc_union_all reps xs ys)) fun
    | .ret_fc_union_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_union_all (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String)) : KayoBody kayo_fc_union_allIn kayo_fc_union_allOut Empty (KayoMap String String) :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ((x :: xr), (y :: yr)) => ((__kayo_req_fc_union_all (__kayo_fn_fc_union reps x y) xr yr)) | _ => (pure reps)))
def kayo_fc_union_all_body : kayo_fc_union_allIn → KayoBody kayo_fc_union_allIn kayo_fc_union_allOut Empty kayo_fc_union_allOut
  | .call_fc_union_all reps xs ys => do let v ← __kayo_body_fc_union_all reps xs ys; pure (.ret_fc_union_all v)
def kayo_fc_union_all_step (r : kayo_fc_union_allIn → Outcome kayo_fc_union_allOut) (s : kayo_fc_union_allIn) := (kayo_fc_union_all_body s).run r
theorem kayo_fc_union_all_fuel_mono : FuelMono (runFuel kayo_fc_union_all_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_union_all_body)
def __kayo_fn_fc_union_all_fuel (fuel : Nat) (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String)) : Outcome (KayoMap String String) := do
  match ← runFuel kayo_fc_union_all_step fuel (.call_fc_union_all reps xs ys) with
  | .ret_fc_union_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_union_all := @__kayo_fn_fc_union_all_fuel
def __kayo_fn_fc_union_all (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String)) : Outcome (KayoMap String String) := __kayo_fn_fc_union_all_fuel defaultFuel reps xs ys
end
@[expose] section
inductive kayo_fc_closeIn where
  | call_fc_close (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int)
inductive kayo_fc_closeOut where
  | ret_fc_close : Classes → kayo_fc_closeOut
abbrev __kayo_req_fc_close {ε : Type} (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int) : KayoBody kayo_fc_closeIn kayo_fc_closeOut ε Classes :=
  KayoBody.bind (KayoBody.request (.call_fc_close th nodes reps rounds)) fun
    | .ret_fc_close v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_close (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int) : KayoBody kayo_fc_closeIn kayo_fc_closeOut Empty Classes :=
  (do let __k_lv_26 ← (do let __k_fl_0 ← (pure nodes); let __k_fi_1 ← (pure ({ reps := reps, sigs := (KayoMap.empty : KayoMap String String), held := (KayoMap.empty : KayoMap String (List Node)), clash := false } : Pass)); __k_fl_0.foldlM (fun a n => (if (a).clash then (pure a) else (do let __k_lv_3 ← (if ((n).args == ([] : List String)) then (pure (a).reps) else (let __k_scrut_2 := (KayoMap.get (a).sigs (__kayo_fn_fc_sig (a).reps n)); (match __k_scrut_2 with | (Option.some k) => (pure (__kayo_fn_fc_union (a).reps (n).key k)) | Option.none => (pure (a).reps)))); (let joined := __k_lv_3; (let r := (__kayo_fn_fc_rep joined (n).key); (let mates := (KayoMap.getOr (a).held r ([] : List Node)); (do let __k_lv_19 ← (do let __k_fl_6 ← (pure mates); let __k_fi_7 ← (pure (joined, (a).clash)); __k_fl_6.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_8 ← (pure __fold_acc); (let __k_p1_17 := (__k_lv_8).1; let __k_p2_18 := (__k_lv_8).2; (let m := __k_p1_17; (let bad := __k_p2_18; (let o := __fold_elem; (if bad then (pure (m, bad)) else (do let __k_if_13 ← (do let __k_sc_12 ← (do let __k_sc_11 ← (do let __k_sc_10 ← (if ((o).head != "") then (pure ((o).head == (n).head)) else pure false); if __k_sc_10 then (pure (n).way) else pure false); if __k_sc_11 then (pure (n).one) else pure false); if __k_sc_12 then (pure (o).one) else pure false); if __k_if_13 then (do let __k_t1_14 ← (KayoBody.lift (__kayo_fn_fc_union_all m (n).args (o).args)); pure (__k_t1_14, bad)) else (do let __k_t2_16 ← (do let __k_sc_15 ← (if (n).one then pure true else (pure (o).one)); if __k_sc_15 then (KayoBody.lift (__kayo_fn_apart th (n).pat (o).pat)) else pure false); pure (m, __k_t2_16)))))))))) __k_fi_7); (let folded := __k_lv_19; (do let __k_lv_20 ← (pure folded); (let __k_p1_24 := (__k_lv_20).1; let __k_p2_25 := (__k_lv_20).2; (let reps2 := __k_p1_24; (let bad := __k_p2_25; (do let __k_sf_21 ← (if ((n).args == ([] : List String)) then (pure (a).sigs) else (pure (KayoMap.insert (a).sigs (__kayo_fn_fc_sig (a).reps n) (n).key))); let __k_sf_23 ← (do let __k_if_22 ← (if ((n).head == "") then (pure (!(__kayo_fn_is_literal (n).pat))) else pure false); if __k_if_22 then (pure (a).held) else (pure (KayoMap.insert (a).held r (mates ++ [n])))); pure ({ reps := reps2, sigs := __k_sf_21, held := __k_sf_23, clash := bad } : Pass)))))))))))))) __k_fi_1); (let out := __k_lv_26; (if (out).clash then (pure ({ reps := (out).reps, clash := true } : Classes)) else (do let __k_if_27 ← (if ((out).reps == reps) then pure true else (pure (decide (rounds <= (0 : Int))))); if __k_if_27 then (pure ({ reps := (out).reps, clash := false } : Classes)) else (do let __k_arg_28 ← (KayoLift.kLift (KayoInt.kSub rounds (1 : Int))); (__kayo_req_fc_close th nodes (out).reps __k_arg_28))))))
def kayo_fc_close_body : kayo_fc_closeIn → KayoBody kayo_fc_closeIn kayo_fc_closeOut Empty kayo_fc_closeOut
  | .call_fc_close th nodes reps rounds => do let v ← __kayo_body_fc_close th nodes reps rounds; pure (.ret_fc_close v)
def kayo_fc_close_step (r : kayo_fc_closeIn → Outcome kayo_fc_closeOut) (s : kayo_fc_closeIn) := (kayo_fc_close_body s).run r
theorem kayo_fc_close_fuel_mono : FuelMono (runFuel kayo_fc_close_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_close_body)
def __kayo_fn_fc_close_fuel (fuel : Nat) (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int) : Outcome Classes := do
  match ← runFuel kayo_fc_close_step fuel (.call_fc_close th nodes reps rounds) with
  | .ret_fc_close v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_close := @__kayo_fn_fc_close_fuel
def __kayo_fn_fc_close (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int) : Outcome Classes := __kayo_fn_fc_close_fuel defaultFuel th nodes reps rounds
end
def __kayo_fn_fc_parted (k : Known) (reps : (KayoMap String String)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure (k).apart); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let x := __k_p1_6; (let y := __k_p2_7; (let a := (__kayo_fn_fc_rep reps x); (let b := (__kayo_fn_fc_rep reps y); (pure (KayoSet.insert (KayoSet.insert acc (KayoConcat.kConcat (KayoConcat.kConcat a "|") b)) (KayoConcat.kConcat (KayoConcat.kConcat b "|") a))))))))))) __k_fi_1) : Id (KayoSet String))
@[expose] section
inductive kayo_fc_reduceIn where
  | call_fc_reduce (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm)
inductive kayo_fc_reduceOut where
  | ret_fc_reduce : Fm → kayo_fc_reduceOut
abbrev __kayo_req_fc_reduce {ε : Type} (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm) : KayoBody kayo_fc_reduceIn kayo_fc_reduceOut ε Fm :=
  KayoBody.bind (KayoBody.request (.call_fc_reduce props reps parted f)) fun
    | .ret_fc_reduce v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_reduce (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm) : KayoBody kayo_fc_reduceIn kayo_fc_reduceOut Empty Fm :=
  (match f with | (Fm.Same a b _ _) => (let ra := (__kayo_fn_fc_rep reps a); (let rb := (__kayo_fn_fc_rep reps b); (if (ra == rb) then (pure Fm.True) else (if (KayoSet.contains parted (KayoConcat.kConcat (KayoConcat.kConcat ra "|") rb)) then (pure Fm.False) else (pure f))))) | (Fm.Free n) => (let __k_scrut_2 := (KayoMap.get props n); (match __k_scrut_2 with | (Option.some b) => (if b then (pure Fm.True) else (pure Fm.False)) | Option.none => (pure f))) | (Fm.Neg x) => (do let __k_scrut_3 ← ((__kayo_req_fc_reduce props reps parted x)); (match __k_scrut_3 with | (Fm.True ) => (pure Fm.False) | (Fm.False ) => (pure Fm.True) | y => (pure (Fm.Neg y)))) | (Fm.All xs) => (do let __k_lv_11 ← (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure (false, ([] : List Fm))); __k_fl_4.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_6 ← (pure __fold_acc); (let __k_p1_9 := (__k_lv_6).1; let __k_p2_10 := (__k_lv_6).2; (let shut := __k_p1_9; (let ys := __k_p2_10; (let x := __fold_elem; (if shut then (pure (shut, ys)) else (do let __k_scrut_8 ← ((__kayo_req_fc_reduce props reps parted x)); (match __k_scrut_8 with | (Fm.True ) => (pure (false, ys)) | (Fm.False ) => (pure (true, ([] : List Fm))) | (Fm.All zs) => (pure (false, (ys ++ zs))) | y => (pure (false, (ys ++ [y])))))))))))) __k_fi_5); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let shut := __k_p1_12; (let out := __k_p2_13; (if shut then (pure Fm.False) else (match out with | [] => (pure Fm.True) | [y] => (pure y) | ys => (pure (Fm.All ys)))))))) | (Fm.Any xs) => (do let __k_lv_21 ← (do let __k_fl_14 ← (pure xs); let __k_fi_15 ← (pure (false, ([] : List Fm))); __k_fl_14.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_16 ← (pure __fold_acc); (let __k_p1_19 := (__k_lv_16).1; let __k_p2_20 := (__k_lv_16).2; (let met := __k_p1_19; (let ys := __k_p2_20; (let x := __fold_elem; (if met then (pure (met, ys)) else (do let __k_scrut_18 ← ((__kayo_req_fc_reduce props reps parted x)); (match __k_scrut_18 with | (Fm.False ) => (pure (false, ys)) | (Fm.True ) => (pure (true, ([] : List Fm))) | (Fm.Any zs) => (pure (false, (ys ++ zs))) | y => (pure (false, (ys ++ [y])))))))))))) __k_fi_15); (let __k_p1_22 := (__k_lv_21).1; let __k_p2_23 := (__k_lv_21).2; (let met := __k_p1_22; (let out := __k_p2_23; (if met then (pure Fm.True) else (match out with | [] => (pure Fm.False) | [y] => (pure y) | ys => (pure (Fm.Any ys)))))))) | _ => (pure f))
def kayo_fc_reduce_body : kayo_fc_reduceIn → KayoBody kayo_fc_reduceIn kayo_fc_reduceOut Empty kayo_fc_reduceOut
  | .call_fc_reduce props reps parted f => do let v ← __kayo_body_fc_reduce props reps parted f; pure (.ret_fc_reduce v)
def kayo_fc_reduce_step (r : kayo_fc_reduceIn → Outcome kayo_fc_reduceOut) (s : kayo_fc_reduceIn) := (kayo_fc_reduce_body s).run r
theorem kayo_fc_reduce_fuel_mono : FuelMono (runFuel kayo_fc_reduce_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_reduce_body)
def __kayo_fn_fc_reduce_fuel (fuel : Nat) (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm) : Outcome Fm := do
  match ← runFuel kayo_fc_reduce_step fuel (.call_fc_reduce props reps parted f) with
  | .ret_fc_reduce v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_reduce := @__kayo_fn_fc_reduce_fuel
def __kayo_fn_fc_reduce (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm) : Outcome Fm := __kayo_fn_fc_reduce_fuel defaultFuel props reps parted f
end
@[expose] section
inductive kayo_fc_branchIn where
  | call_fc_branch (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int)
  | call_fc_refuted (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int)
inductive kayo_fc_branchOut where
  | ret_fc_branch : (Bool × Int) → kayo_fc_branchOut
  | ret_fc_refuted : (Bool × Int) → kayo_fc_branchOut
abbrev __kayo_req_fc_branch {ε : Type} (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) : KayoBody kayo_fc_branchIn kayo_fc_branchOut ε (Bool × Int) :=
  KayoBody.bind (KayoBody.request (.call_fc_branch th nodes fs k steps)) fun
    | .ret_fc_branch v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_fc_refuted {ε : Type} (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) : KayoBody kayo_fc_branchIn kayo_fc_branchOut ε (Bool × Int) :=
  KayoBody.bind (KayoBody.request (.call_fc_refuted th nodes fs k steps)) fun
    | .ret_fc_refuted v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_branch (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) : KayoBody kayo_fc_branchIn kayo_fc_branchOut Empty (Bool × Int) :=
  (do let __k_lv_3 ← (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc f => (let __k_scrut_2 := (acc, f); (match __k_scrut_2 with | (Option.none, (Fm.Any xs)) => (pure (Option.some xs)) | ((Option.some ys), (Fm.Any xs)) => (if (decide ((UInt64.ofNat (xs).length) < (UInt64.ofNat (ys).length))) then (pure (Option.some xs)) else (pure acc)) | _ => (pure acc)))) __k_fi_1); (let least := __k_lv_3; (match least with | Option.none => (pure (false, steps)) | (Option.some xs) => (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure (true, steps)); __k_fl_4.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_6 ← (pure __fold_acc); (let __k_p1_13 := (__k_lv_6).1; let __k_p2_14 := (__k_lv_6).2; (let shut := __k_p1_13; (let spare := __k_p2_14; (let x := __fold_elem; (if shut then (do let __k_arg_12 ← (do let __k_l_11 ← (do let __k_fl_8 ← (pure fs); let __k_fi_9 ← (pure ([] : List Fm)); __k_fl_8.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (if (f != (Fm.Any xs)) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_9); pure (__k_l_11 ++ [x])); (__kayo_req_fc_refuted th nodes __k_arg_12 k spare)) else (pure (shut, spare))))))))) __k_fi_5))))
def __kayo_body_fc_refuted (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) : KayoBody kayo_fc_branchIn kayo_fc_branchOut Empty (Bool × Int) :=
  (if (decide (steps <= (0 : Int))) then (pure (false, (0 : Int))) else (do let __k_lv_0 ← (if (k).joined then (KayoBody.lift (__kayo_fn_fc_close th nodes (k).reps (24 : Int))) else (pure ({ reps := (k).reps, clash := false } : Classes))); (let cls := __k_lv_0; (do let __k_if_7 ← (if (cls).clash then pure true else (do let __k_fl_1 ← (pure (k).apart); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let a := __k_p1_5; (let b := __k_p2_6; (if acc then pure true else (pure ((__kayo_fn_fc_rep (cls).reps a) == (__kayo_fn_fc_rep (cls).reps b)))))))))) __k_fi_2)); if __k_if_7 then (do let __k_t2_8 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); pure (true, __k_t2_8)) else (do let __k_scrut_9 ← (KayoBody.lift (__kayo_fn_fc_reduce (k).props (cls).reps (__kayo_fn_fc_parted k (cls).reps) (Fm.All fs))); (match __k_scrut_9 with | (Fm.True ) => (do let __k_t2_10 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); pure (false, __k_t2_10)) | (Fm.False ) => (do let __k_t2_11 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); pure (true, __k_t2_11)) | f => (do let __k_lv_12 ← (match f with | (Fm.All xs) => (pure xs) | _ => (pure [f])); (let parts := __k_lv_12; (do let __k_lv_21 ← (do let __k_fl_13 ← (pure parts); let __k_fi_14 ← (pure (({ k with reps := (cls).reps, joined := false } : Known), ([] : List Fm))); __k_fl_13.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_15 ← (pure __fold_acc); (let __k_p1_19 := (__k_lv_15).1; let __k_p2_20 := (__k_lv_15).2; (let m := __k_p1_19; (let out := __k_p2_20; (let x := __fold_elem; (match x with | (Fm.Same a b _ _) => (pure (({ m with reps := (__kayo_fn_fc_union (m).reps a b), joined := true } : Known), out)) | (Fm.Neg (Fm.Same a b _ _)) => (pure (({ m with apart := ((m).apart ++ [(a, b)]) } : Known), out)) | (Fm.Free n) => (do let __k_t2_17 ← (if ((KayoMap.get (m).props n) == (Option.some false)) then (pure (out ++ [Fm.False])) else (pure out)); pure (({ m with props := (KayoMap.insert (m).props n true) } : Known), __k_t2_17)) | (Fm.Neg (Fm.Free n)) => (do let __k_t2_18 ← (if ((KayoMap.get (m).props n) == (Option.some true)) then (pure (out ++ [Fm.False])) else (pure out)); pure (({ m with props := (KayoMap.insert (m).props n false) } : Known), __k_t2_18)) | _ => (pure (m, (out ++ [x])))))))))) __k_fi_14); (let __k_p1_24 := (__k_lv_21).1; let __k_p2_25 := (__k_lv_21).2; (let more := __k_p1_24; (let rest := __k_p2_25; (if ((UInt64.ofNat (rest).length) != (UInt64.ofNat (parts).length)) then (do let __k_arg_22 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); (__kayo_req_fc_refuted th nodes rest more __k_arg_22)) else (do let __k_arg_23 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); (__kayo_req_fc_branch th nodes rest more __k_arg_23)))))))))))))))
def kayo_fc_branch_body : kayo_fc_branchIn → KayoBody kayo_fc_branchIn kayo_fc_branchOut Empty kayo_fc_branchOut
  | .call_fc_branch th nodes fs k steps => do let v ← __kayo_body_fc_branch th nodes fs k steps; pure (.ret_fc_branch v)
  | .call_fc_refuted th nodes fs k steps => do let v ← __kayo_body_fc_refuted th nodes fs k steps; pure (.ret_fc_refuted v)
def kayo_fc_branch_step (r : kayo_fc_branchIn → Outcome kayo_fc_branchOut) (s : kayo_fc_branchIn) := (kayo_fc_branch_body s).run r
theorem kayo_fc_branch_fuel_mono : FuelMono (runFuel kayo_fc_branch_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_branch_body)
theorem kayo_fc_branch_step_eq (__r : kayo_fc_branchIn → Outcome kayo_fc_branchOut) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    kayo_fc_branch_step __r (.call_fc_branch th nodes fs k steps) =
      KayoProg.run (do let v ← __kayo_body_fc_branch th nodes fs k steps; pure (.ret_fc_branch v)) __r := rfl
abbrev kayo_fc_refutedIn := kayo_fc_branchIn
abbrev kayo_fc_refutedOut := kayo_fc_branchOut
abbrev kayo_fc_refuted_step := kayo_fc_branch_step
theorem kayo_fc_refuted_fuel_mono : FuelMono (runFuel kayo_fc_refuted_step) := kayo_fc_branch_fuel_mono
theorem kayo_fc_refuted_step_eq (__r : kayo_fc_branchIn → Outcome kayo_fc_branchOut) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) :
    kayo_fc_refuted_step __r (.call_fc_refuted th nodes fs k steps) =
      KayoProg.run (do let v ← __kayo_body_fc_refuted th nodes fs k steps; pure (.ret_fc_refuted v)) __r := rfl
def __kayo_fn_fc_branch_fuel (fuel : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) : Outcome (Bool × Int) := do
  match ← runFuel kayo_fc_branch_step fuel (.call_fc_branch th nodes fs k steps) with
  | .ret_fc_branch v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_branch := @__kayo_fn_fc_branch_fuel
def __kayo_fn_fc_branch (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) : Outcome (Bool × Int) := __kayo_fn_fc_branch_fuel defaultFuel th nodes fs k steps
def __kayo_fn_fc_refuted_fuel (fuel : Nat) (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) : Outcome (Bool × Int) := do
  match ← runFuel kayo_fc_branch_step fuel (.call_fc_refuted th nodes fs k steps) with
  | .ret_fc_refuted v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_refuted := @__kayo_fn_fc_refuted_fuel
def __kayo_fn_fc_refuted (th : Theory) (nodes : (List Node)) (fs : (List Fm)) (k : Known) (steps : Int) : Outcome (Bool × Int) := __kayo_fn_fc_refuted_fuel defaultFuel th nodes fs k steps
end
def __kayo_fn_fc_impossible (th : Theory) (base : (List Fm)) (more : Fm) : Outcome Bool :=
  ((do let __k_lv_1 ← (do let __k_e_0 ← (KayoBody.lift (__kayo_fn_fc_push more false)); pure (base ++ [__k_e_0])); (let fs := __k_lv_1; (do let __k_lv_10 ← (do let __k_fl_2 ← (do let __k_m_6 ← (do let __k_fl_4 ← (pure fs); let __k_fi_5 ← (pure (KayoMap.empty : KayoMap String Node)); __k_fl_4.foldlM (fun m f => (KayoBody.lift (__kayo_fn_fc_nodes th f m))) __k_fi_5); pure (__k_m_6).entries); let __k_fi_3 ← (pure ([] : List Node)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_7 ← (pure __fold_el_1); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let n := __k_p2_9; (pure (__fold_acc_0 ++ [n])))))) __k_fi_3); (let nodes := __k_lv_10; (do let __k_lv_11 ← (KayoBody.lift (__kayo_fn_fc_refuted th nodes fs ({ reps := (KayoMap.empty : KayoMap String String), joined := true, apart := ([] : List (String × String)), props := (KayoMap.empty : KayoMap String Bool) } : Known) FC_STEPS)); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let shut := __k_p1_12; (pure shut)))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_fc_skolems (th : Theory) (us : (KayoMap String (List KorePattern))) (fs : (List Fm)) : Outcome (KayoMap String (List KorePattern)) :=
  ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String Node)); __k_fl_0.foldlM (fun m f => (KayoBody.lift (__kayo_fn_fc_nodes th f m))) __k_fi_1); (let nodes := __k_lv_2; (do let __k_fl_3 ← (pure (nodes).entries); let __k_fi_4 ← (pure us); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_8 := (__k_lv_6).1; let __k_p2_9 := (__k_lv_6).2; (let n := __k_p2_9; (let __k_scrut_7 := (n).pat; (match __k_scrut_7 with | (KorePattern.ElemVar _) => (KayoBody.lift (__kayo_fn_fc_add th acc (n).pat)) | _ => (pure acc)))))))) __k_fi_4))) : KayoBody Unit Unit Empty (KayoMap String (List KorePattern))).run (fun _ => .timeout)
def __kayo_fn_fc_body_sort (p : KorePattern) : (Option KoreSort) :=
  (match p with | (KorePattern.Not s _) => (Option.some s) | (KorePattern.And s _) => (Option.some s) | (KorePattern.Or s _) => (Option.some s) | (KorePattern.Implies s _ _) => (Option.some s) | (KorePattern.Exists s _ _) => (Option.some s) | (KorePattern.Forall s _ _) => (Option.some s) | _ => Option.none)
def __kayo_fn_fc_sorts (ps : (List KorePattern)) : Outcome (List KoreSort) :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun acc p => (do let __k_lv_6 ← (let __k_scrut_2 := (__kayo_fn_fc_body_sort p); (match __k_scrut_2 with | (Option.some s) => (do let __k_if_5 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_is_predicate p)); if __k_sc_3 then pure true else (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_ground s)); pure (!__k_nb_4))); if __k_if_5 then (pure ([] : List KoreSort)) else (pure [s])) | Option.none => (pure ([] : List KoreSort)))); (let mine := __k_lv_6; (do let __k_fl_7 ← (KayoBody.lift (__kayo_fn_fc_all_vars p mine)); let __k_fi_8 ← (pure acc); __k_fl_7.foldlM (fun a s => (do let __k_if_11 ← (do let __k_fl_9 ← (pure a); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun b t => (if b then pure true else (pure (t == s)))) __k_fi_10); if __k_if_11 then (pure a) else (pure (a ++ [s])))) __k_fi_8)))) __k_fi_1) : KayoBody Unit Unit Empty (List KoreSort)).run (fun _ => .timeout)
def __kayo_fn_fc_each (us : (KayoMap String (List KorePattern))) (v : KoreElemVar) (path : String) : Outcome (List (KorePattern × String)) :=
  ((match v with | (KoreElemVar.ElemVar _ s) => (do let __k_lv_6 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_fc_at us s)); let __k_fi_1 ← (pure (([] : List (KorePattern × String)), (KayoConcat.kConcat path "u"))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_4 := (__k_lv_2).1; let __k_p2_5 := (__k_lv_2).2; (let acc := __k_p1_4; (let step := __k_p2_5; (let u := __fold_elem; (pure ((acc ++ [(u, step)]), (KayoConcat.kConcat step "u"))))))))) __k_fi_1); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let out := __k_p1_7; (pure out))))) : KayoBody Unit Unit Empty (List (KorePattern × String))).run (fun _ => .timeout)
def __kayo_fn_fc_fresh (v : KoreElemVar) (path : String) : KorePattern :=
  Id.run ((match v with | (KoreElemVar.ElemVar n s) => (pure (KorePattern.ElemVar (KoreElemVar.ElemVar (KayoConcat.kConcat (KayoConcat.kConcat "#" path) n) s)))) : Id KorePattern)
def __kayo_fn_fc_opaque (x : KorePattern) (p : KorePattern) : Outcome Fm :=
  ((do let __k_ca_3 ← (do let __k_a_1 ← (do let __k_a_0 ← (KayoBody.lift (__kayo_fn_print_pat x)); pure (KayoConcat.kConcat __k_a_0 " in ")); let __k_b_2 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (KayoConcat.kConcat __k_a_1 __k_b_2)); pure (Fm.Free __k_ca_3)) : KayoBody Unit Unit Empty Fm).run (fun _ => .timeout)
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
  (match p with | (KorePattern.And _ (x :: ys)) => (do let __k_if_2 ← (do let __k_fl_0 ← (pure ys); let __k_fi_1 ← (KayoBody.lift (__kayo_fn_fc_term x)); __k_fl_0.foldlM (fun acc y => (if acc then (KayoBody.lift (__kayo_fn_fc_term y)) else pure false)) __k_fi_1); if __k_if_2 then (do let __k_arg_7 ← (do let __k_t2_6 ← (do let __k_fl_3 ← (pure ys); let __k_fi_4 ← (pure ([] : List (KorePattern × KorePattern))); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let y := __fold_el_1; (pure (__fold_acc_0 ++ [(x, y)])))) __k_fi_4); pure (x, __k_t2_6)); pure (Option.some __k_arg_7)) else (pure Option.none)) | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_scrut_11 ← (do let __k_fl_8 ← (pure ps); let __k_fi_9 ← (pure (Option.some (([] : List KorePattern), ([] : List (KorePattern × KorePattern))))); __k_fl_8.foldlM (fun acc x => (match acc with | Option.none => (pure acc) | (Option.some (qs, es)) => (do let __k_scrut_10 ← ((__kayo_req_fc_parts x)); (match __k_scrut_10 with | (Option.some (q, more)) => (pure (Option.some ((qs ++ [q]), (es ++ more)))) | Option.none => (pure Option.none))))) __k_fi_9); (match __k_scrut_11 with | (Option.some (qs, es)) => (pure (Option.some ((KorePattern.App (KoreApp.App f ss qs)), es))) | Option.none => (pure Option.none))) | _ => (do let __k_if_12 ← (KayoBody.lift (__kayo_fn_fc_term p)); if __k_if_12 then (pure (Option.some (p, ([] : List (KorePattern × KorePattern))))) else (pure Option.none)))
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
def __kayo_fn_fc_same (a : KorePattern) (b : KorePattern) : Outcome Fm :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_print_pat a)); (let ka := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_print_pat b)); (let kb := __k_lv_1; (if (ka == kb) then (pure Fm.True) else (pure (Fm.Same ka kb a b))))))) : KayoBody Unit Unit Empty Fm).run (fun _ => .timeout)
def __kayo_fn_fc_joined (th : Theory) (x : KorePattern) (p : KorePattern) : Outcome Fm :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_fc_parts p)); (match __k_scrut_0 with | (Option.some (q, es)) => (do let __k_if_10 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_fc_one th x)); if __k_sc_1 then (KayoBody.lift (__kayo_fn_fc_one th q)) else pure false); if __k_sc_2 then (do let __k_fl_3 ← (pure es); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_8 := (__k_lv_6).1; let __k_p2_9 := (__k_lv_6).2; (let a := __k_p1_8; (let b := __k_p2_9; (do let __k_sc_7 ← (if acc then (KayoBody.lift (__kayo_fn_fc_one th a)) else pure false); if __k_sc_7 then (KayoBody.lift (__kayo_fn_fc_one th b)) else pure false))))))) __k_fi_4) else pure false); if __k_if_10 then (do let __k_ca_19 ← (do let __k_l_17 ← (do let __k_fl_11 ← (pure es); let __k_fi_12 ← (pure ([] : List Fm)); __k_fl_11.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_13 ← (pure __fold_el_1); (let __k_p1_15 := (__k_lv_13).1; let __k_p2_16 := (__k_lv_13).2; (let a := __k_p1_15; (let b := __k_p2_16; (do let __k_e_14 ← (KayoBody.lift (__kayo_fn_fc_same a b)); pure (__fold_acc_0 ++ [__k_e_14]))))))) __k_fi_12); let __k_e_18 ← (KayoBody.lift (__kayo_fn_fc_same x q)); pure (__k_l_17 ++ [__k_e_18])); pure (Fm.All __k_ca_19)) else (KayoBody.lift (__kayo_fn_fc_opaque x p))) | Option.none => (KayoBody.lift (__kayo_fn_fc_opaque x p)))) : KayoBody Unit Unit Empty Fm).run (fun _ => .timeout)
def __kayo_fn_fc_put (v : KoreElemVar) (x : KorePattern) (body : KorePattern) : Outcome KorePattern :=
  ((match v with | (KoreElemVar.ElemVar n s) => (do let __k_arg_1 ← (do let __k_k_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) __k_k_0 x)); KayoBody.lift (__kayo_fn_replace_vars __k_arg_1 body))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_fc_holdsIn where
  | call_fc_holds (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern)
  | call_fc_meets (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern))
  | call_fc_member (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern)
inductive kayo_fc_holdsOut where
  | ret_fc_holds : Fm → kayo_fc_holdsOut
  | ret_fc_meets : Fm → kayo_fc_holdsOut
  | ret_fc_member : Fm → kayo_fc_holdsOut
abbrev __kayo_req_fc_holds {ε : Type} (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) : KayoBody kayo_fc_holdsIn kayo_fc_holdsOut ε Fm :=
  KayoBody.bind (KayoBody.request (.call_fc_holds th us pos path p)) fun
    | .ret_fc_holds v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_fc_meets {ε : Type} (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) : KayoBody kayo_fc_holdsIn kayo_fc_holdsOut ε Fm :=
  KayoBody.bind (KayoBody.request (.call_fc_meets th us pos path p xs)) fun
    | .ret_fc_meets v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_fc_member {ε : Type} (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) : KayoBody kayo_fc_holdsIn kayo_fc_holdsOut ε Fm :=
  KayoBody.bind (KayoBody.request (.call_fc_member th us pos path x p)) fun
    | .ret_fc_member v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_holds (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) : KayoBody kayo_fc_holdsIn kayo_fc_holdsOut Empty Fm :=
  (match p with | (KorePattern.Top _) => (pure Fm.True) | (KorePattern.Bottom _) => (pure Fm.False) | (KorePattern.Not _ y) => (do let __k_ca_0 ← ((__kayo_req_fc_holds th us (!pos) path y)); pure (Fm.Neg __k_ca_0)) | (KorePattern.And _ ys) => (do let __k_lv_9 ← (do let __k_fl_1 ← (pure ys); let __k_fi_2 ← (pure (([] : List Fm), path)); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_3 ← (pure __fold_acc); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let acc := __k_p1_7; (let step := __k_p2_8; (let y := __fold_elem; (do let __k_t1_6 ← (do let __k_e_5 ← ((__kayo_req_fc_holds th us pos step y)); pure (acc ++ [__k_e_5])); pure (__k_t1_6, (KayoConcat.kConcat step "a"))))))))) __k_fi_2); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let out := __k_p1_10; (pure (Fm.All out))))) | (KorePattern.Or _ ys) => (do let __k_lv_20 ← (do let __k_fl_12 ← (pure ys); let __k_fi_13 ← (pure (([] : List Fm), path)); __k_fl_12.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_14 ← (pure __fold_acc); (let __k_p1_18 := (__k_lv_14).1; let __k_p2_19 := (__k_lv_14).2; (let acc := __k_p1_18; (let step := __k_p2_19; (let y := __fold_elem; (do let __k_t1_17 ← (do let __k_e_16 ← ((__kayo_req_fc_holds th us pos step y)); pure (acc ++ [__k_e_16])); pure (__k_t1_17, (KayoConcat.kConcat step "o"))))))))) __k_fi_13); (let __k_p1_21 := (__k_lv_20).1; let __k_p2_22 := (__k_lv_20).2; (let out := __k_p1_21; (pure (Fm.Any out))))) | (KorePattern.Implies _ y z) => (do let __k_ca_26 ← (do let __k_el_24 ← (do let __k_ca_23 ← ((__kayo_req_fc_holds th us (!pos) (KayoConcat.kConcat path "l") y)); pure (Fm.Neg __k_ca_23)); let __k_el_25 ← ((__kayo_req_fc_holds th us pos (KayoConcat.kConcat path "r") z)); pure [__k_el_24, __k_el_25]); pure (Fm.Any __k_ca_26)) | (KorePattern.Exists _ v y) => (if pos then (do let __k_arg_27 ← (KayoBody.lift (__kayo_fn_fc_put v (__kayo_fn_fc_fresh v path) y)); (__kayo_req_fc_holds th us pos (KayoConcat.kConcat path "e") __k_arg_27)) else (do let __k_ca_35 ← (do let __k_fl_28 ← (KayoBody.lift (__kayo_fn_fc_each us v path)); let __k_fi_29 ← (pure ([] : List Fm)); __k_fl_28.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_30 ← (pure __fold_el_1); (let __k_p1_33 := (__k_lv_30).1; let __k_p2_34 := (__k_lv_30).2; (let u := __k_p1_33; (let step := __k_p2_34; (do let __k_e_32 ← (do let __k_arg_31 ← (KayoBody.lift (__kayo_fn_fc_put v u y)); (__kayo_req_fc_holds th us pos step __k_arg_31)); pure (__fold_acc_0 ++ [__k_e_32]))))))) __k_fi_29); pure (Fm.Any __k_ca_35))) | (KorePattern.Forall _ v y) => (if pos then (do let __k_ca_43 ← (do let __k_fl_36 ← (KayoBody.lift (__kayo_fn_fc_each us v path)); let __k_fi_37 ← (pure ([] : List Fm)); __k_fl_36.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_38 ← (pure __fold_el_3); (let __k_p1_41 := (__k_lv_38).1; let __k_p2_42 := (__k_lv_38).2; (let u := __k_p1_41; (let step := __k_p2_42; (do let __k_e_40 ← (do let __k_arg_39 ← (KayoBody.lift (__kayo_fn_fc_put v u y)); (__kayo_req_fc_holds th us pos step __k_arg_39)); pure (__fold_acc_2 ++ [__k_e_40]))))))) __k_fi_37); pure (Fm.All __k_ca_43)) else (do let __k_arg_44 ← (KayoBody.lift (__kayo_fn_fc_put v (__kayo_fn_fc_fresh v path) y)); (__kayo_req_fc_holds th us pos (KayoConcat.kConcat path "f") __k_arg_44))) | (KorePattern.Equals _ _ x y) => (do let __k_if_46 ← (do let __k_sc_45 ← (KayoBody.lift (__kayo_fn_fc_term x)); if __k_sc_45 then (KayoBody.lift (__kayo_fn_fc_term y)) else pure false); if __k_if_46 then (KayoBody.lift (__kayo_fn_fc_same x y)) else (do let __k_ca_47 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (Fm.Free __k_ca_47))) | (KorePattern.In _ _ x y) => ((__kayo_req_fc_meets th us pos path p [x, y])) | (KorePattern.Ceil _ _ (KorePattern.And _ xs)) => ((__kayo_req_fc_meets th us pos path p xs)) | (KorePattern.Ceil _ _ x) => (do let __k_if_49 ← (do let __k_sc_48 ← (KayoBody.lift (__kayo_fn_fc_term x)); if __k_sc_48 then (KayoBody.lift (__kayo_fn_fc_one th x)) else pure false); if __k_if_49 then (pure Fm.True) else (do let __k_ca_50 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (Fm.Free __k_ca_50))) | _ => (do let __k_ca_51 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (Fm.Free __k_ca_51)))
def __kayo_body_fc_meets (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) : KayoBody kayo_fc_holdsIn kayo_fc_holdsOut Empty Fm :=
  (do let __k_scrut_5 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_if_4 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_fc_term x)); if __k_sc_3 then (KayoBody.lift (__kayo_fn_fc_one th x)) else pure false); if __k_if_4 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); (match __k_scrut_5 with | (x :: _) => (do let __k_lv_17 ← (do let __k_fl_6 ← (pure xs); let __k_fi_7 ← (pure (([] : List Fm), (path, false))); __k_fl_6.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_8 ← (pure __fold_acc); (let __k_p1_13 := (__k_lv_8).1; let __k_p2_14 := (__k_lv_8).2; (let acc := __k_p1_13; (let __k_p1_15 := (__k_p2_14).1; let __k_p2_16 := (__k_p2_14).2; (let step := __k_p1_15; (let done := __k_p2_16; (let y := __fold_elem; (do let __k_if_10 ← (if (!done) then (pure (y == x)) else pure false); if __k_if_10 then (pure (acc, (step, true))) else (do let __k_t1_12 ← (do let __k_e_11 ← ((__kayo_req_fc_member th us pos step x y)); pure (acc ++ [__k_e_11])); pure (__k_t1_12, ((KayoConcat.kConcat step "m"), done)))))))))))) __k_fi_7); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let out := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (pure (Fm.All out)))))) | [] => (do let __k_ca_22 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (Fm.Free __k_ca_22))))
def __kayo_body_fc_member (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) : KayoBody kayo_fc_holdsIn kayo_fc_holdsOut Empty Fm :=
  (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_is_predicate p)); if __k_if_0 then ((__kayo_req_fc_holds th us pos path p)) else (match p with | (KorePattern.Top _) => (pure Fm.True) | (KorePattern.Bottom _) => (pure Fm.False) | (KorePattern.Not _ y) => (do let __k_ca_1 ← ((__kayo_req_fc_member th us (!pos) path x y)); pure (Fm.Neg __k_ca_1)) | (KorePattern.And _ ys) => (do let __k_lv_10 ← (do let __k_fl_2 ← (pure ys); let __k_fi_3 ← (pure (([] : List Fm), path)); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_4 ← (pure __fold_acc); (let __k_p1_8 := (__k_lv_4).1; let __k_p2_9 := (__k_lv_4).2; (let acc := __k_p1_8; (let step := __k_p2_9; (let y := __fold_elem; (do let __k_t1_7 ← (do let __k_e_6 ← ((__kayo_req_fc_member th us pos step x y)); pure (acc ++ [__k_e_6])); pure (__k_t1_7, (KayoConcat.kConcat step "a"))))))))) __k_fi_3); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let out := __k_p1_11; (pure (Fm.All out))))) | (KorePattern.Or _ ys) => (do let __k_lv_21 ← (do let __k_fl_13 ← (pure ys); let __k_fi_14 ← (pure (([] : List Fm), path)); __k_fl_13.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_15 ← (pure __fold_acc); (let __k_p1_19 := (__k_lv_15).1; let __k_p2_20 := (__k_lv_15).2; (let acc := __k_p1_19; (let step := __k_p2_20; (let y := __fold_elem; (do let __k_t1_18 ← (do let __k_e_17 ← ((__kayo_req_fc_member th us pos step x y)); pure (acc ++ [__k_e_17])); pure (__k_t1_18, (KayoConcat.kConcat step "o"))))))))) __k_fi_14); (let __k_p1_22 := (__k_lv_21).1; let __k_p2_23 := (__k_lv_21).2; (let out := __k_p1_22; (pure (Fm.Any out))))) | (KorePattern.Implies _ y z) => (do let __k_ca_27 ← (do let __k_el_25 ← (do let __k_ca_24 ← ((__kayo_req_fc_member th us (!pos) (KayoConcat.kConcat path "l") x y)); pure (Fm.Neg __k_ca_24)); let __k_el_26 ← ((__kayo_req_fc_member th us pos (KayoConcat.kConcat path "r") x z)); pure [__k_el_25, __k_el_26]); pure (Fm.Any __k_ca_27)) | (KorePattern.Exists _ v y) => (if pos then (do let __k_arg_28 ← (KayoBody.lift (__kayo_fn_fc_put v (__kayo_fn_fc_fresh v path) y)); (__kayo_req_fc_member th us pos (KayoConcat.kConcat path "e") x __k_arg_28)) else (do let __k_ca_36 ← (do let __k_fl_29 ← (KayoBody.lift (__kayo_fn_fc_each us v path)); let __k_fi_30 ← (pure ([] : List Fm)); __k_fl_29.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_31 ← (pure __fold_el_1); (let __k_p1_34 := (__k_lv_31).1; let __k_p2_35 := (__k_lv_31).2; (let u := __k_p1_34; (let step := __k_p2_35; (do let __k_e_33 ← (do let __k_arg_32 ← (KayoBody.lift (__kayo_fn_fc_put v u y)); (__kayo_req_fc_member th us pos step x __k_arg_32)); pure (__fold_acc_0 ++ [__k_e_33]))))))) __k_fi_30); pure (Fm.Any __k_ca_36))) | (KorePattern.Forall _ v y) => (if pos then (do let __k_ca_44 ← (do let __k_fl_37 ← (KayoBody.lift (__kayo_fn_fc_each us v path)); let __k_fi_38 ← (pure ([] : List Fm)); __k_fl_37.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_39 ← (pure __fold_el_3); (let __k_p1_42 := (__k_lv_39).1; let __k_p2_43 := (__k_lv_39).2; (let u := __k_p1_42; (let step := __k_p2_43; (do let __k_e_41 ← (do let __k_arg_40 ← (KayoBody.lift (__kayo_fn_fc_put v u y)); (__kayo_req_fc_member th us pos step x __k_arg_40)); pure (__fold_acc_2 ++ [__k_e_41]))))))) __k_fi_38); pure (Fm.All __k_ca_44)) else (do let __k_arg_45 ← (KayoBody.lift (__kayo_fn_fc_put v (__kayo_fn_fc_fresh v path) y)); (__kayo_req_fc_member th us pos (KayoConcat.kConcat path "f") x __k_arg_45))) | (KorePattern.App _) => (KayoBody.lift (__kayo_fn_fc_joined th x p)) | (KorePattern.Dv _ _) => (KayoBody.lift (__kayo_fn_fc_joined th x p)) | (KorePattern.ElemVar _) => (KayoBody.lift (__kayo_fn_fc_joined th x p)) | _ => (KayoBody.lift (__kayo_fn_fc_opaque x p))))
def kayo_fc_holds_body : kayo_fc_holdsIn → KayoBody kayo_fc_holdsIn kayo_fc_holdsOut Empty kayo_fc_holdsOut
  | .call_fc_holds th us pos path p => do let v ← __kayo_body_fc_holds th us pos path p; pure (.ret_fc_holds v)
  | .call_fc_meets th us pos path p xs => do let v ← __kayo_body_fc_meets th us pos path p xs; pure (.ret_fc_meets v)
  | .call_fc_member th us pos path x p => do let v ← __kayo_body_fc_member th us pos path x p; pure (.ret_fc_member v)
def kayo_fc_holds_step (r : kayo_fc_holdsIn → Outcome kayo_fc_holdsOut) (s : kayo_fc_holdsIn) := (kayo_fc_holds_body s).run r
theorem kayo_fc_holds_fuel_mono : FuelMono (runFuel kayo_fc_holds_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_holds_body)
theorem kayo_fc_holds_step_eq (__r : kayo_fc_holdsIn → Outcome kayo_fc_holdsOut) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) :
    kayo_fc_holds_step __r (.call_fc_holds th us pos path p) =
      KayoProg.run (do let v ← __kayo_body_fc_holds th us pos path p; pure (.ret_fc_holds v)) __r := rfl
abbrev kayo_fc_meetsIn := kayo_fc_holdsIn
abbrev kayo_fc_meetsOut := kayo_fc_holdsOut
abbrev kayo_fc_meets_step := kayo_fc_holds_step
theorem kayo_fc_meets_fuel_mono : FuelMono (runFuel kayo_fc_meets_step) := kayo_fc_holds_fuel_mono
theorem kayo_fc_meets_step_eq (__r : kayo_fc_holdsIn → Outcome kayo_fc_holdsOut) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) :
    kayo_fc_meets_step __r (.call_fc_meets th us pos path p xs) =
      KayoProg.run (do let v ← __kayo_body_fc_meets th us pos path p xs; pure (.ret_fc_meets v)) __r := rfl
abbrev kayo_fc_memberIn := kayo_fc_holdsIn
abbrev kayo_fc_memberOut := kayo_fc_holdsOut
abbrev kayo_fc_member_step := kayo_fc_holds_step
theorem kayo_fc_member_fuel_mono : FuelMono (runFuel kayo_fc_member_step) := kayo_fc_holds_fuel_mono
theorem kayo_fc_member_step_eq (__r : kayo_fc_holdsIn → Outcome kayo_fc_holdsOut) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) :
    kayo_fc_member_step __r (.call_fc_member th us pos path x p) =
      KayoProg.run (do let v ← __kayo_body_fc_member th us pos path x p; pure (.ret_fc_member v)) __r := rfl
def __kayo_fn_fc_holds_fuel (fuel : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) : Outcome Fm := do
  match ← runFuel kayo_fc_holds_step fuel (.call_fc_holds th us pos path p) with
  | .ret_fc_holds v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_holds := @__kayo_fn_fc_holds_fuel
def __kayo_fn_fc_holds (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) : Outcome Fm := __kayo_fn_fc_holds_fuel defaultFuel th us pos path p
def __kayo_fn_fc_meets_fuel (fuel : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) : Outcome Fm := do
  match ← runFuel kayo_fc_holds_step fuel (.call_fc_meets th us pos path p xs) with
  | .ret_fc_meets v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_meets := @__kayo_fn_fc_meets_fuel
def __kayo_fn_fc_meets (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (p : KorePattern) (xs : (List KorePattern)) : Outcome Fm := __kayo_fn_fc_meets_fuel defaultFuel th us pos path p xs
def __kayo_fn_fc_member_fuel (fuel : Nat) (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) : Outcome Fm := do
  match ← runFuel kayo_fc_holds_step fuel (.call_fc_member th us pos path x p) with
  | .ret_fc_member v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_member := @__kayo_fn_fc_member_fuel
def __kayo_fn_fc_member (th : Theory) (us : (KayoMap String (List KorePattern))) (pos : Bool) (path : String) (x : KorePattern) (p : KorePattern) : Outcome Fm := __kayo_fn_fc_member_fuel defaultFuel th us pos path x p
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
def __kayo_fn_fc_value_sort (th : Theory) (p : KorePattern) : Outcome (Option KoreSort) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_sort_of th p)); (match __k_scrut_0 with | (Option.some s) => (pure (Option.some s)) | Option.none => (pure (__kayo_fn_fc_body_sort p)))) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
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
  (match p with | (KorePattern.Forall _ (KoreElemVar.ElemVar _ s) x) => (do let __k_a_2 ← (do let __k_w0_1 ← (do let __k_l_0 ← (KayoBody.lift (__kayo_fn_fc_at us s)); pure (UInt64.ofNat (__k_l_0).length)); pure (Int.ofNat __k_w0_1.toNat)); let __k_b_3 ← ((__kayo_req_fc_width x us)); KayoLift.kLift (KayoInt.kMul __k_a_2 __k_b_3)) | (KorePattern.Exists _ (KoreElemVar.ElemVar _ s) x) => (do let __k_a_7 ← (do let __k_a_6 ← (do let __k_w0_5 ← (do let __k_l_4 ← (KayoBody.lift (__kayo_fn_fc_at us s)); pure (UInt64.ofNat (__k_l_4).length)); pure (Int.ofNat __k_w0_5.toNat)); KayoLift.kLift (KayoInt.kAdd __k_a_6 (1 : Int))); let __k_b_8 ← ((__kayo_req_fc_width x us)); KayoLift.kLift (KayoInt.kMul __k_a_7 __k_b_8)) | (KorePattern.App _) => (pure (1 : Int)) | _ => (do let __k_fl_9 ← (pure (__kayo_fn_fc_children p)); let __k_fi_10 ← (pure (1 : Int)); __k_fl_9.foldlM (fun acc x => (do let __k_lv_11 ← ((__kayo_req_fc_width x us)); (let n := __k_lv_11; (if (decide (n > acc)) then (pure n) else (pure acc))))) __k_fi_10))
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
  ((do let __k_lv_31 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (([] : List Fm), (0 : Int))); __k_fl_0.foldlM (fun __fold_acc_1 __fold_elem_1 => (do let __k_lv_2 ← (pure __fold_acc_1); (let __k_p1_29 := (__k_lv_2).1; let __k_p2_30 := (__k_lv_2).2; (let acc := __k_p1_29; (let n := __k_p2_30; (let p := __fold_elem_1; (let path := (KayoConcat.kConcat (toString (n : Int)) "x"); (do let __k_lv_7 ← (do let __k_if_6 ← (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_fc_width p wide)); pure (decide (__k_cmp_5 > FC_INSTANCES))); if __k_if_6 then (pure narrow) else (pure wide)); (let us := __k_lv_7; (do let __k_if_9 ← (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_fc_width p us)); pure (decide (__k_cmp_8 > FC_INSTANCES))); if __k_if_9 then (do let __k_t2_10 ← (KayoLift.kLift (KayoInt.kAdd n (1 : Int))); pure (acc, __k_t2_10)) else (do let __k_lv_27 ← (do let __k_if_12 ← (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_fc_open_body p)); KayoBody.lift (__kayo_fn_is_predicate __k_arg_11)); if __k_if_12 then (do let __k_el_13 ← (KayoBody.lift (__kayo_fn_fc_holds th us true path p)); pure [__k_el_13]) else (do let __k_scrut_15 ← (do let __k_arg_14 ← (KayoBody.lift (__kayo_fn_fc_open_body p)); KayoBody.lift (__kayo_fn_fc_value_sort th __k_arg_14)); (match __k_scrut_15 with | (Option.some s) => (do let __k_lv_24 ← (do let __k_fl_16 ← (KayoBody.lift (__kayo_fn_fc_at us s)); let __k_fi_17 ← (pure (([] : List Fm), path)); __k_fl_16.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_18 ← (pure __fold_acc); (let __k_p1_22 := (__k_lv_18).1; let __k_p2_23 := (__k_lv_18).2; (let hs := __k_p1_22; (let step := __k_p2_23; (let x := __fold_elem; (do let __k_t1_21 ← (do let __k_e_20 ← (KayoBody.lift (__kayo_fn_fc_member th us true step x p)); pure (hs ++ [__k_e_20])); pure (__k_t1_21, (KayoConcat.kConcat step "x"))))))))) __k_fi_17); (let __k_p1_25 := (__k_lv_24).1; let __k_p2_26 := (__k_lv_24).2; (let each := __k_p1_25; (pure each)))) | Option.none => (pure ([] : List Fm))))); (let more := __k_lv_27; (do let __k_t2_28 ← (KayoLift.kLift (KayoInt.kAdd n (1 : Int))); pure ((acc ++ more), __k_t2_28)))))))))))))) __k_fi_1); (let __k_p1_32 := (__k_lv_31).1; let __k_p2_33 := (__k_lv_31).2; (let out := __k_p1_32; (pure out)))) : KayoBody Unit Unit Empty (List Fm)).run (fun _ => .timeout)
@[expose] def __kayo_fn_void_facts (th : Theory) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_fc_axioms th)); (let axs := __k_lv_0; (if (decide ((UInt64.ofNat ((th).sentences).length) <= FC_SENTENCES)) then (do let __k_lv_4 ← (do let __k_fl_1 ← (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_fc_apart_bodies th)); pure (axs ++ __k_b_3)); let __k_fi_2 ← (pure ([] : List KorePattern)); __k_fl_1.foldlM (fun acc p => (KayoBody.lift (__kayo_fn_fc_ground p acc))) __k_fi_2); (let seeds := __k_lv_4; (do let __k_lv_7 ← (do let __k_fl_5 ← (pure seeds); let __k_fi_6 ← (pure (KayoMap.empty : KayoMap String (List KorePattern))); __k_fl_5.foldlM (fun m x => (KayoBody.lift (__kayo_fn_fc_add th m x))) __k_fi_6); (let us0 := __k_lv_7; (do let __k_lv_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_fc_sorts axs)); KayoBody.lift (__kayo_fn_fc_images th __k_arg_8 us0)); (let us1 := __k_lv_9; (do let __k_lv_11 ← (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_fc_stated th us1 us1 axs)); KayoBody.lift (__kayo_fn_fc_skolems th us1 __k_arg_10)); (let us := __k_lv_11; (do let __k_arg_16 ← (do let __k_fl_12 ← (KayoBody.lift (__kayo_fn_fc_stated th us us1 axs)); let __k_fi_13 ← (pure ([] : List Fm)); __k_fl_12.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_15 ← (KayoBody.lift (__kayo_fn_fc_push f false)); pure (__fold_acc_0 ++ [__k_e_15])))) __k_fi_13); KayoBody.lift (__kayo_fn_fc_impossible th __k_arg_16 Fm.True)))))))))) else pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_fc_builtIn where
  | call_fc_built (p : KorePattern) (acc : (List KorePattern))
inductive kayo_fc_builtOut where
  | ret_fc_built : (List KorePattern) → kayo_fc_builtOut
abbrev __kayo_req_fc_built {ε : Type} (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_fc_builtIn kayo_fc_builtOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_fc_built p acc)) fun
    | .ret_fc_built v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fc_built (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_fc_builtIn kayo_fc_builtOut Empty (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_lv_2 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun a x => ((__kayo_req_fc_built x a))) __k_fi_1); (let inner := __k_lv_2; (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_fc_term p)); if __k_if_3 then (pure (inner ++ [p])) else (pure inner)))) | _ => (do let __k_fl_4 ← (pure (__kayo_fn_fc_children p)); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun a x => ((__kayo_req_fc_built x a))) __k_fi_5))
def kayo_fc_built_body : kayo_fc_builtIn → KayoBody kayo_fc_builtIn kayo_fc_builtOut Empty kayo_fc_builtOut
  | .call_fc_built p acc => do let v ← __kayo_body_fc_built p acc; pure (.ret_fc_built v)
def kayo_fc_built_step (r : kayo_fc_builtIn → Outcome kayo_fc_builtOut) (s : kayo_fc_builtIn) := (kayo_fc_built_body s).run r
theorem kayo_fc_built_fuel_mono : FuelMono (runFuel kayo_fc_built_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fc_built_body)
def __kayo_fn_fc_built_fuel (fuel : Nat) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_fc_built_step fuel (.call_fc_built p acc) with
  | .ret_fc_built v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fc_built := @__kayo_fn_fc_built_fuel
def __kayo_fn_fc_built (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_fc_built_fuel defaultFuel p acc
end
def __kayo_fn_fc_some (s : KoreSort) : KorePattern :=
  (KorePattern.ElemVar (KoreElemVar.ElemVar "#some" s))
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
  (match q with | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_fc_put (KoreElemVar.ElemVar n s) (__kayo_fn_fc_some s) x)); (__kayo_req_fc_somewhere __k_arg_0)) | (KorePattern.And s xs) => (do let __k_ca_5 ← (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure ([] : List KorePattern)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_4 ← ((__kayo_req_fc_somewhere x)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_2); pure (KorePattern.And s __k_ca_5)) | (KorePattern.Ceil a r x) => (do let __k_ca_6 ← ((__kayo_req_fc_somewhere x)); pure (KorePattern.Ceil a r __k_ca_6)) | _ => (pure q))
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
def __kayo_fn_fc_inhabited (th : Theory) (q : KorePattern) (axs : (List KorePattern)) (us : (KayoMap String (List KorePattern))) : Outcome (KayoMap String (List KorePattern)) :=
  ((do let __k_lv_8 ← (do let __k_fl_0 ← (do let __k_fl_2 ← (pure axs); let __k_fi_3 ← (KayoBody.lift (__kayo_fn_fc_all_vars q ([] : List KoreSort))); __k_fl_2.foldlM (fun acc p => (KayoBody.lift (__kayo_fn_fc_all_vars p acc))) __k_fi_3); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_if_7 ← (do let __k_sc_5 ← (KayoBody.lift (__kayo_fn_ground s)); if __k_sc_5 then (do let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_fc_at us s)); pure (__k_cmp_6 == ([] : List KorePattern))) else pure false); if __k_if_7 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); (let bare_sorts := __k_lv_8; (if (bare_sorts == ([] : List KoreSort)) then (pure us) else (do let __k_lv_11 ← (do let __k_fl_9 ← (pure bare_sorts); let __k_fi_10 ← (pure us); __k_fl_9.foldlM (fun acc s => (KayoBody.lift (__kayo_fn_fc_add th acc (__kayo_fn_fc_some s)))) __k_fi_10); (let met := __k_lv_11; (do let __k_fl_12 ← (do let __k_arg_14 ← (KayoBody.lift (__kayo_fn_fc_somewhere q)); KayoBody.lift (__kayo_fn_fc_built __k_arg_14 ([] : List KorePattern))); let __k_fi_13 ← (pure met); __k_fl_12.foldlM (fun acc x => (KayoBody.lift (__kayo_fn_fc_add th acc x))) __k_fi_13)))))) : KayoBody Unit Unit Empty (KayoMap String (List KorePattern))).run (fun _ => .timeout)
@[expose] def __kayo_fn_entailed (th : Theory) (q : KorePattern) : Outcome (Option Bool) :=
  ((if (decide ((UInt64.ofNat ((th).sentences).length) > FC_SENTENCES)) then (pure Option.none) else (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_fc_axioms th)); (let axs := __k_lv_0; (do let __k_lv_4 ← (do let __k_fl_1 ← (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_fc_apart_bodies th)); pure (([q] ++ axs) ++ __k_b_3)); let __k_fi_2 ← (pure ([] : List KorePattern)); __k_fl_1.foldlM (fun acc p => (KayoBody.lift (__kayo_fn_fc_ground p acc))) __k_fi_2); (let seeds := __k_lv_4; (do let __k_lv_7 ← (do let __k_fl_5 ← (pure seeds); let __k_fi_6 ← (pure (KayoMap.empty : KayoMap String (List KorePattern))); __k_fl_5.foldlM (fun m x => (KayoBody.lift (__kayo_fn_fc_add th m x))) __k_fi_6); (let us0 := __k_lv_7; (do let __k_lv_10 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_fc_sorts axs)); let __k_arg_9 ← (KayoBody.lift (__kayo_fn_fc_inhabited th q axs us0)); KayoBody.lift (__kayo_fn_fc_images th __k_arg_8 __k_arg_9)); (let us1 := __k_lv_10; (do let __k_lv_12 ← (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_fc_stated th us1 us1 axs)); KayoBody.lift (__kayo_fn_fc_skolems th us1 __k_arg_11)); (let us := __k_lv_12; (do let __k_lv_17 ← (do let __k_fl_13 ← (KayoBody.lift (__kayo_fn_fc_stated th us us1 axs)); let __k_fi_14 ← (pure ([] : List Fm)); __k_fl_13.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_16 ← (KayoBody.lift (__kayo_fn_fc_push f false)); pure (__fold_acc_0 ++ [__k_e_16])))) __k_fi_14); (let base := __k_lv_17; (do let __k_if_20 ← (do let __k_arg_19 ← (do let __k_ca_18 ← (KayoBody.lift (__kayo_fn_fc_holds th us false "q" q)); pure (Fm.Neg __k_ca_18)); KayoBody.lift (__kayo_fn_fc_impossible th base __k_arg_19)); if __k_if_20 then (do let __k_if_21 ← (KayoBody.lift (__kayo_fn_fc_impossible th base Fm.True)); if __k_if_21 then (pure Option.none) else (pure (Option.some true))) else (do let __k_if_23 ← (do let __k_arg_22 ← (KayoBody.lift (__kayo_fn_fc_holds th us true "q" q)); KayoBody.lift (__kayo_fn_fc_impossible th base __k_arg_22)); if __k_if_23 then (pure (Option.some false)) else (pure Option.none)))))))))))))))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)

end KayoSpec
