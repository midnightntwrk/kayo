module
public import Spec.RefuteGroundDecls
public import Spec.RefuteGroundCmp
public import Spec.RefuteGroundCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Domain
public import Spec.Theory
public import Spec.Signature
public import Spec.Eval
public import Spec.Values
public import Spec.Refute
public import Spec.RefuteHooks
public import Spec.BuiltinsColl
public import Spec.HookViews
public import Spec.BuiltinsInt
public import Spec.Overload
public import Spec.Families
public import Spec.MintWidth

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_gk_token_real (cx : GkCx) (s : KoreSort) : Bool :=
  Id.run ((match s with | (KoreSort.App n []) => (if (KayoMap.contains ((cx).th).sort_hooks n) then pure true else (pure ((__kayo_fn_reading (cx).th "dv-outside-domain") == (Option.some "no-sentence")))) | _ => (pure false)) : Id Bool)
@[expose] section
inductive kayo_gk_singleIn where
  | call_gk_single (cx : GkCx) (p : KorePattern)
inductive kayo_gk_singleOut where
  | ret_gk_single : Bool → kayo_gk_singleOut
abbrev __kayo_req_gk_single {ε : Type} (cx : GkCx) (p : KorePattern) : KayoBody kayo_gk_singleIn kayo_gk_singleOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_single cx p)) fun
    | .ret_gk_single v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_single (cx : GkCx) (p : KorePattern) : KayoBody kayo_gk_singleIn kayo_gk_singleOut Empty Bool :=
  (match p with | (KorePattern.ElemVar _) => (pure true) | (KorePattern.Dv s _) => (pure (__kayo_fn_gk_token_real cx s)) | (KorePattern.App (KoreApp.App h hs xs)) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_rf_functional (cx).kb h hs)); if __k_sc_0 then (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc x => (if acc then ((__kayo_req_gk_single cx x)) else pure false)) __k_fi_2) else pure false) | _ => (pure false))
def kayo_gk_single_body : kayo_gk_singleIn → KayoBody kayo_gk_singleIn kayo_gk_singleOut Empty kayo_gk_singleOut
  | .call_gk_single cx p => do let v ← __kayo_body_gk_single cx p; pure (.ret_gk_single v)
def kayo_gk_single_step (r : kayo_gk_singleIn → Outcome kayo_gk_singleOut) (s : kayo_gk_singleIn) := (kayo_gk_single_body s).run r
theorem kayo_gk_single_fuel_mono : FuelMono (runFuel kayo_gk_single_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_single_body)
def __kayo_fn_gk_single_fuel (fuel : Nat) (cx : GkCx) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_single_step fuel (.call_gk_single cx p) with
  | .ret_gk_single v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_single := @__kayo_fn_gk_single_fuel
def __kayo_fn_gk_single (cx : GkCx) (p : KorePattern) : Outcome Bool := __kayo_fn_gk_single_fuel defaultFuel cx p
end
def __kayo_fn_gk_binding (cx : GkCx) (prem : KorePattern) : Outcome (Option (String × KorePattern)) :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_flatten_and prem)); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc c => (match acc with | (Option.some _) => (pure acc) | Option.none => (match c with | (KorePattern.In _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) t) => (do let __k_if_5 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_gk_single cx t)); if __k_sc_2 then (do let __k_nb_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_var_key n s)); KayoBody.lift (__kayo_fn_free_in __k_arg_3 t)); pure (!__k_nb_4)) else pure false); if __k_if_5 then (do let __k_arg_7 ← (do let __k_t1_6 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__k_t1_6, t)); pure (Option.some __k_arg_7)) else (pure Option.none)) | _ => (pure Option.none)))) __k_fi_1) : KayoBody Unit Unit Empty (Option (String × KorePattern))).run (fun _ => .timeout)
def __kayo_fn_gk_bound_once (key : String) (prem : KorePattern) : Outcome Bool :=
  ((do let __k_cmp_4 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_flatten_and prem)); let __k_fi_1 ← (pure (0 : Int)); __k_fl_0.foldlM (fun n c => (match c with | (KorePattern.In _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar m t)) _) => (do let __k_if_3 ← (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_var_key m t)); pure (__k_cmp_2 == key)); if __k_if_3 then (KayoLift.kLift (KayoInt.kAdd n (1 : Int))) else (pure n)) | _ => (pure n))) __k_fi_1); pure (__k_cmp_4 == (1 : Int))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_without (s : KoreSort) (key : String) (prem : KorePattern) : Outcome KorePattern :=
  ((do let __k_ca_5 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_flatten_and prem)); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let c := __fold_el_1; (do let __k_if_4 ← (match c with | (KorePattern.In _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar n t)) _) => (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_var_key n t)); pure (__k_cmp_3 != key)) | _ => (pure true)); if __k_if_4 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); pure (KorePattern.And s __k_ca_5)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_inlineIn where
  | call_gk_inline (cx : GkCx) (fuel : Int) (p : KorePattern)
inductive kayo_gk_inlineOut where
  | ret_gk_inline : KorePattern → kayo_gk_inlineOut
abbrev __kayo_req_gk_inline {ε : Type} (cx : GkCx) (fuel : Int) (p : KorePattern) : KayoBody kayo_gk_inlineIn kayo_gk_inlineOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_gk_inline cx fuel p)) fun
    | .ret_gk_inline v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_inline (cx : GkCx) (fuel : Int) (p : KorePattern) : KayoBody kayo_gk_inlineIn kayo_gk_inlineOut Empty KorePattern :=
  (match p with | (KorePattern.Implies s prem concl) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_gk_binding cx prem)); (match __k_scrut_0 with | (Option.some (key, t)) => (do let __k_if_2 ← (if (decide (fuel <= (0 : Int))) then pure true else (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_gk_bound_once key prem)); pure (!__k_nb_1))); if __k_if_2 then (pure p) else (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); let __k_arg_6 ← (do let __k_arg_5 ← (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_gk_without s key prem)); pure (KorePattern.Implies s __k_ca_4 concl)); KayoBody.lift (__kayo_fn_replace_vars (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) key t) __k_arg_5)); (__kayo_req_gk_inline cx __k_arg_3 __k_arg_6))) | Option.none => (pure p))) | _ => (pure p))
def kayo_gk_inline_body : kayo_gk_inlineIn → KayoBody kayo_gk_inlineIn kayo_gk_inlineOut Empty kayo_gk_inlineOut
  | .call_gk_inline cx fuel p => do let v ← __kayo_body_gk_inline cx fuel p; pure (.ret_gk_inline v)
def kayo_gk_inline_step (r : kayo_gk_inlineIn → Outcome kayo_gk_inlineOut) (s : kayo_gk_inlineIn) := (kayo_gk_inline_body s).run r
theorem kayo_gk_inline_fuel_mono : FuelMono (runFuel kayo_gk_inline_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_inline_body)
def __kayo_fn_gk_inline_fuel (fuel' : Nat) (cx : GkCx) (fuel : Int) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_gk_inline_step fuel' (.call_gk_inline cx fuel p) with
  | .ret_gk_inline v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_inline := @__kayo_fn_gk_inline_fuel
def __kayo_fn_gk_inline (cx : GkCx) (fuel : Int) (p : KorePattern) : Outcome KorePattern := __kayo_fn_gk_inline_fuel defaultFuel cx fuel p
end
@[expose] section
inductive kayo_gk_calls_onlyIn where
  | call_gk_calls_only (p : KorePattern)
inductive kayo_gk_calls_onlyOut where
  | ret_gk_calls_only : Bool → kayo_gk_calls_onlyOut
abbrev __kayo_req_gk_calls_only {ε : Type} (p : KorePattern) : KayoBody kayo_gk_calls_onlyIn kayo_gk_calls_onlyOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_calls_only p)) fun
    | .ret_gk_calls_only v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_calls_only (p : KorePattern) : KayoBody kayo_gk_calls_onlyIn kayo_gk_calls_onlyOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App _ _ xs)) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_gk_calls_only x)) else pure false)) __k_fi_1) | (KorePattern.ElemVar _) => (pure true) | (KorePattern.Dv _ _) => (pure true) | _ => (pure false))
def kayo_gk_calls_only_body : kayo_gk_calls_onlyIn → KayoBody kayo_gk_calls_onlyIn kayo_gk_calls_onlyOut Empty kayo_gk_calls_onlyOut
  | .call_gk_calls_only p => do let v ← __kayo_body_gk_calls_only p; pure (.ret_gk_calls_only v)
def kayo_gk_calls_only_step (r : kayo_gk_calls_onlyIn → Outcome kayo_gk_calls_onlyOut) (s : kayo_gk_calls_onlyIn) := (kayo_gk_calls_only_body s).run r
theorem kayo_gk_calls_only_fuel_mono : FuelMono (runFuel kayo_gk_calls_only_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_calls_only_body)
def __kayo_fn_gk_calls_only_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_calls_only_step fuel (.call_gk_calls_only p) with
  | .ret_gk_calls_only v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_calls_only := @__kayo_fn_gk_calls_only_fuel
def __kayo_fn_gk_calls_only (p : KorePattern) : Outcome Bool := __kayo_fn_gk_calls_only_fuel defaultFuel p
end
def __kayo_fn_gk_linear (vs : (List (String × KoreSort))) (p : KorePattern) : Outcome Bool :=
  ((match p with | (KorePattern.Equals _ _ l r) => (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_gk_calls_only l)); if __k_sc_0 then (KayoBody.lift (__kayo_fn_gk_calls_only r)) else pure false); if __k_sc_1 then (do let __k_fl_2 ← (pure vs); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_11 := (__k_lv_5).1; let __k_p2_12 := (__k_lv_5).2; (let n := __k_p1_11; (let s := __k_p2_12; (do let __k_sc_8 ← (if acc then (do let __k_cmp_7 ← (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_var_key n s)); KayoBody.lift (__kayo_fn_count_var __k_arg_6 l)); pure (decide (__k_cmp_7 <= (1 : Int)))) else pure false); if __k_sc_8 then (do let __k_cmp_10 ← (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_var_key n s)); KayoBody.lift (__kayo_fn_count_var __k_arg_9 r)); pure (decide (__k_cmp_10 <= (1 : Int)))) else pure false))))))) __k_fi_3) else pure false) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_no_setsIn where
  | call_gk_no_sets (p : KorePattern)
inductive kayo_gk_no_setsOut where
  | ret_gk_no_sets : KorePattern → kayo_gk_no_setsOut
abbrev __kayo_req_gk_no_sets {ε : Type} (p : KorePattern) : KayoBody kayo_gk_no_setsIn kayo_gk_no_setsOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_gk_no_sets p)) fun
    | .ret_gk_no_sets v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_no_sets (p : KorePattern) : KayoBody kayo_gk_no_setsIn kayo_gk_no_setsOut Empty KorePattern :=
  (match p with | (KorePattern.SetVar (KoreSetVar.SetVar _ s)) => (pure (KorePattern.Bottom s)) | (KorePattern.App (KoreApp.App f ss xs)) => (do let __k_ca_5 ← (do let __k_ca_4 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_gk_no_sets x)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (KoreApp.App f ss __k_ca_4)); pure (KorePattern.App __k_ca_5)) | (KorePattern.And s xs) => (do let __k_ca_10 ← (do let __k_fl_6 ← (pure xs); let __k_fi_7 ← (pure ([] : List KorePattern)); __k_fl_6.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_9 ← ((__kayo_req_gk_no_sets x)); pure (__fold_acc_2 ++ [__k_e_9])))) __k_fi_7); pure (KorePattern.And s __k_ca_10)) | (KorePattern.Or s xs) => (do let __k_ca_15 ← (do let __k_fl_11 ← (pure xs); let __k_fi_12 ← (pure ([] : List KorePattern)); __k_fl_11.foldlM (fun __fold_acc_4 __fold_el_5 => (let x := __fold_el_5; (do let __k_e_14 ← ((__kayo_req_gk_no_sets x)); pure (__fold_acc_4 ++ [__k_e_14])))) __k_fi_12); pure (KorePattern.Or s __k_ca_15)) | (KorePattern.Not s x) => (do let __k_ca_16 ← ((__kayo_req_gk_no_sets x)); pure (KorePattern.Not s __k_ca_16)) | (KorePattern.Next s x) => (do let __k_ca_17 ← ((__kayo_req_gk_no_sets x)); pure (KorePattern.Next s __k_ca_17)) | (KorePattern.Ceil s r x) => (do let __k_ca_18 ← ((__kayo_req_gk_no_sets x)); pure (KorePattern.Ceil s r __k_ca_18)) | (KorePattern.Floor s r x) => (do let __k_ca_19 ← ((__kayo_req_gk_no_sets x)); pure (KorePattern.Floor s r __k_ca_19)) | (KorePattern.Implies s x y) => (do let __k_ca_20 ← ((__kayo_req_gk_no_sets x)); let __k_ca_21 ← ((__kayo_req_gk_no_sets y)); pure (KorePattern.Implies s __k_ca_20 __k_ca_21)) | (KorePattern.Iff s x y) => (do let __k_ca_22 ← ((__kayo_req_gk_no_sets x)); let __k_ca_23 ← ((__kayo_req_gk_no_sets y)); pure (KorePattern.Iff s __k_ca_22 __k_ca_23)) | (KorePattern.Equals s r x y) => (do let __k_ca_24 ← ((__kayo_req_gk_no_sets x)); let __k_ca_25 ← ((__kayo_req_gk_no_sets y)); pure (KorePattern.Equals s r __k_ca_24 __k_ca_25)) | (KorePattern.In s r x y) => (do let __k_ca_26 ← ((__kayo_req_gk_no_sets x)); let __k_ca_27 ← ((__kayo_req_gk_no_sets y)); pure (KorePattern.In s r __k_ca_26 __k_ca_27)) | (KorePattern.Exists s v x) => (do let __k_ca_28 ← ((__kayo_req_gk_no_sets x)); pure (KorePattern.Exists s v __k_ca_28)) | (KorePattern.Forall s v x) => (do let __k_ca_29 ← ((__kayo_req_gk_no_sets x)); pure (KorePattern.Forall s v __k_ca_29)) | _ => (pure p))
def kayo_gk_no_sets_body : kayo_gk_no_setsIn → KayoBody kayo_gk_no_setsIn kayo_gk_no_setsOut Empty kayo_gk_no_setsOut
  | .call_gk_no_sets p => do let v ← __kayo_body_gk_no_sets p; pure (.ret_gk_no_sets v)
def kayo_gk_no_sets_step (r : kayo_gk_no_setsIn → Outcome kayo_gk_no_setsOut) (s : kayo_gk_no_setsIn) := (kayo_gk_no_sets_body s).run r
theorem kayo_gk_no_sets_fuel_mono : FuelMono (runFuel kayo_gk_no_sets_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_no_sets_body)
def __kayo_fn_gk_no_sets_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_gk_no_sets_step fuel (.call_gk_no_sets p) with
  | .ret_gk_no_sets v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_no_sets := @__kayo_fn_gk_no_sets_fuel
def __kayo_fn_gk_no_sets (p : KorePattern) : Outcome KorePattern := __kayo_fn_gk_no_sets_fuel defaultFuel p
end
def __kayo_fn_gk_imply (s : KoreSort) (x : KorePattern) (y : KorePattern) : KorePattern :=
  Id.run ((do let __k_if_0 ← (if (__kayo_fn_is_bottom x) then pure true else (pure (__kayo_fn_is_top_m12refute_hooks y))); if __k_if_0 then (pure (KorePattern.Top s)) else (if (__kayo_fn_is_top_m12refute_hooks x) then (pure y) else (pure (KorePattern.Implies s x y)))) : Id KorePattern)
@[expose] section
inductive kayo_gk_slimIn where
  | call_gk_slim (p : KorePattern)
inductive kayo_gk_slimOut where
  | ret_gk_slim : KorePattern → kayo_gk_slimOut
abbrev __kayo_req_gk_slim {ε : Type} (p : KorePattern) : KayoBody kayo_gk_slimIn kayo_gk_slimOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_gk_slim p)) fun
    | .ret_gk_slim v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_slim (p : KorePattern) : KayoBody kayo_gk_slimIn kayo_gk_slimOut Empty KorePattern :=
  (match p with | (KorePattern.And s xs) => (do let __k_scrut_7 ← (do let __k_fl_0 ← (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure ([] : List KorePattern)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_5 ← ((__kayo_req_gk_slim x)); pure (__fold_acc_0 ++ [__k_e_5])))) __k_fi_3); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (if (!(__kayo_fn_is_top_m12refute_hooks x)) then (pure (__fold_acc_2 ++ [__fold_el_3])) else (pure __fold_acc_2)))) __k_fi_1); (match __k_scrut_7 with | [] => (pure (KorePattern.Top s)) | [x] => (pure x) | ys => (pure (KorePattern.And s ys)))) | (KorePattern.Implies s x y) => (do let __k_arg_8 ← ((__kayo_req_gk_slim x)); let __k_arg_9 ← ((__kayo_req_gk_slim y)); pure (__kayo_fn_gk_imply s __k_arg_8 __k_arg_9)) | (KorePattern.Equals s r x y) => (do let __k_ca_10 ← ((__kayo_req_gk_slim x)); let __k_ca_11 ← ((__kayo_req_gk_slim y)); pure (KorePattern.Equals s r __k_ca_10 __k_ca_11)) | _ => (pure p))
def kayo_gk_slim_body : kayo_gk_slimIn → KayoBody kayo_gk_slimIn kayo_gk_slimOut Empty kayo_gk_slimOut
  | .call_gk_slim p => do let v ← __kayo_body_gk_slim p; pure (.ret_gk_slim v)
def kayo_gk_slim_step (r : kayo_gk_slimIn → Outcome kayo_gk_slimOut) (s : kayo_gk_slimIn) := (kayo_gk_slim_body s).run r
theorem kayo_gk_slim_fuel_mono : FuelMono (runFuel kayo_gk_slim_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_slim_body)
def __kayo_fn_gk_slim_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_gk_slim_step fuel (.call_gk_slim p) with
  | .ret_gk_slim v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_slim := @__kayo_fn_gk_slim_fuel
def __kayo_fn_gk_slim (p : KorePattern) : Outcome KorePattern := __kayo_fn_gk_slim_fuel defaultFuel p
end
@[expose] section
inductive kayo_gk_var_listIn where
  | call_gk_var_list (bound : (List String)) (p : KorePattern)
inductive kayo_gk_var_listOut where
  | ret_gk_var_list : (List (String × KoreSort)) → kayo_gk_var_listOut
abbrev __kayo_req_gk_var_list {ε : Type} (bound : (List String)) (p : KorePattern) : KayoBody kayo_gk_var_listIn kayo_gk_var_listOut ε (List (String × KoreSort)) :=
  KayoBody.bind (KayoBody.request (.call_gk_var_list bound p)) fun
    | .ret_gk_var_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_var_list (bound : (List String)) (p : KorePattern) : KayoBody kayo_gk_var_listIn kayo_gk_var_listOut Empty (List (String × KoreSort)) :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_if_3 ← (do let __k_fl_0 ← (pure bound); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc k => (if acc then pure true else (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (k == __k_cmp_2)))) __k_fi_1); if __k_if_3 then (pure ([] : List (String × KoreSort))) else (pure [(n, s)])) | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_5 ← (do let __k_e_4 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (bound ++ [__k_e_4])); (__kayo_req_gk_var_list __k_arg_5 x)) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_7 ← (do let __k_e_6 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (bound ++ [__k_e_6])); (__kayo_req_gk_var_list __k_arg_7 x)) | _ => (do let __k_fl_8 ← (pure (__kayo_fn_direct_children p)); let __k_fi_9 ← (pure ([] : List (String × KoreSort))); __k_fl_8.foldlM (fun acc x => (do let __k_fl_10 ← ((__kayo_req_gk_var_list bound x)); let __k_fi_11 ← (pure acc); __k_fl_10.foldlM (fun __fold_acc_1 __fold_elem_1 => (let a := __fold_acc_1; (do let __k_lv_13 ← (pure __fold_elem_1); (let __k_p1_21 := (__k_lv_13).1; let __k_p2_22 := (__k_lv_13).2; (let n := __k_p1_21; (let s := __k_p2_22; (do let __k_if_20 ← (do let __k_fl_14 ← (pure a); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_17 ← (pure __fold_elem); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let m := __k_p1_18; (let t := __k_p2_19; (if b then pure true else (if (m == n) then (pure (t == s)) else pure false)))))))) __k_fi_15); if __k_if_20 then (pure a) else (pure (a ++ [(n, s)]))))))))) __k_fi_11)) __k_fi_9))
def kayo_gk_var_list_body : kayo_gk_var_listIn → KayoBody kayo_gk_var_listIn kayo_gk_var_listOut Empty kayo_gk_var_listOut
  | .call_gk_var_list bound p => do let v ← __kayo_body_gk_var_list bound p; pure (.ret_gk_var_list v)
def kayo_gk_var_list_step (r : kayo_gk_var_listIn → Outcome kayo_gk_var_listOut) (s : kayo_gk_var_listIn) := (kayo_gk_var_list_body s).run r
theorem kayo_gk_var_list_fuel_mono : FuelMono (runFuel kayo_gk_var_list_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_var_list_body)
def __kayo_fn_gk_var_list_fuel (fuel : Nat) (bound : (List String)) (p : KorePattern) : Outcome (List (String × KoreSort)) := do
  match ← runFuel kayo_gk_var_list_step fuel (.call_gk_var_list bound p) with
  | .ret_gk_var_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_var_list := @__kayo_fn_gk_var_list_fuel
def __kayo_fn_gk_var_list (bound : (List String)) (p : KorePattern) : Outcome (List (String × KoreSort)) := __kayo_fn_gk_var_list_fuel defaultFuel bound p
end
def __kayo_fn_gk_law (cx : GkCx) (body : KorePattern) (least : Bool) (source : String) : Outcome GkLaw :=
  ((do let __k_lv_3 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_stated_body body)); KayoBody.lift (__kayo_fn_gk_no_sets __k_arg_0)); KayoBody.lift (__kayo_fn_gk_inline cx (8 : Int) __k_arg_1)); KayoBody.lift (__kayo_fn_gk_slim __k_arg_2)); (let q := __k_lv_3; (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_gk_var_list ([] : List String) q)); (let vs := __k_lv_4; (do let __k_sf_5 ← (if (vs != ([] : List (String × KoreSort))) then (KayoBody.lift (__kayo_fn_gk_linear vs q)) else pure false); pure ({ vars := vs, body := q, least := least, spread := __k_sf_5, source := source } : GkLaw)))))) : KayoBody Unit Unit Empty GkLaw).run (fun _ => .timeout)
def __kayo_fn_gk_pair (c : String) (x : KorePattern) (y : KorePattern) : KorePattern :=
  (KorePattern.App (KoreApp.App c [] [x, y]))
def __kayo_fn_gk_twin_side (kb : RfKb) (c : String) (l : KorePattern) (r : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (l, r); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App f [] (x :: [y]))), (KorePattern.App (KoreApp.App g gs []))) => (do let __k_sc_1 ← (if (f == c) then (pure (x == y)) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_rf_total kb g gs)) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_twin_valued (kb : RfKb) (ss : (List KoreSentence)) (c : String) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Equals _ _ l r) attrs) => (do let __k_sc_3 ← (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_2)); if __k_sc_3 then (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_gk_twin_side kb c l r)); if __k_sc_4 then pure true else (KayoBody.lift (__kayo_fn_gk_twin_side kb c r l))) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_valued (kb : RfKb) (c : String) : Outcome Bool :=
  ((do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_rf_total kb c ([] : List KoreSort))); if __k_sc_0 then (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_rf_known (kb).wfun c ([] : List KoreSort))); if __k_sc_1 then pure true else (pure (KayoSet.contains (kb).ctor_mark c))); if __k_sc_2 then pure true else (pure (KayoSet.contains (kb).fattr c))); if __k_sc_3 then pure true else (pure (KayoSet.contains (kb).paired c))); if __k_sc_4 then pure true else (pure (KayoSet.contains (kb).tattr c))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_attr_laws (cx : GkCx) (ss : (List KoreSentence)) : Outcome (List GkLaw) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List GkLaw)); __k_fl_0.foldlM (fun acc x => (match x with | (KoreSentence.SymbolDecl (KoreHead.Head c []) (a :: [b]) r attrs) => (do let __k_if_5 ← (do let __k_sc_4 ← (do let __k_sc_2 ← (if (a != r) then pure true else (pure (b != r))); if __k_sc_2 then pure true else (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_ground r)); pure (!__k_nb_3))); if __k_sc_4 then pure true else (pure (__kayo_fn_has_attr attrs "hook"))); if __k_if_5 then (pure acc) else (do let __k_lv_6 ← (KayoBody.lift (__kayo_fn_gk_valued (cx).kb c)); (let valued := __k_lv_6; (let k1 := (KorePattern.ElemVar (KoreElemVar.ElemVar "Gk1" r)); (let k2 := (KorePattern.ElemVar (KoreElemVar.ElemVar "Gk2" r)); (let k3 := (KorePattern.ElemVar (KoreElemVar.ElemVar "Gk3" r)); (do let __k_lv_11 ← (if (__kayo_fn_bare attrs "comm") then (do let __k_el_10 ← (KayoBody.lift (__kayo_fn_gk_law cx (KorePattern.Equals r r (__kayo_fn_gk_pair c k1 k2) (__kayo_fn_gk_pair c k2 k1)) true GK_T406)); pure [__k_el_10]) else (pure ([] : List GkLaw))); (let comm := __k_lv_11; (do let __k_lv_13 ← (if (__kayo_fn_bare attrs "assoc") then (do let __k_el_12 ← (KayoBody.lift (__kayo_fn_gk_law cx (KorePattern.Equals r r (__kayo_fn_gk_pair c (__kayo_fn_gk_pair c k1 k2) k3) (__kayo_fn_gk_pair c k1 (__kayo_fn_gk_pair c k2 k3))) true GK_T406)); pure [__k_el_12]) else (pure ([] : List GkLaw))); (let assoc := __k_lv_13; (do let __k_lv_17 ← (do let __k_if_15 ← (do let __k_sc_14 ← (if valued then pure true else (KayoBody.lift (__kayo_fn_gk_twin_valued (cx).kb ss c))); if __k_sc_14 then (pure (__kayo_fn_bare attrs "idem")) else pure false); if __k_if_15 then (do let __k_el_16 ← (KayoBody.lift (__kayo_fn_gk_law cx (KorePattern.Equals r r (__kayo_fn_gk_pair c k1 k1) k1) true GK_T406)); pure [__k_el_16]) else (pure ([] : List GkLaw))); (let idem := __k_lv_17; (do let __k_lv_24 ← (do let __k_fl_18 ← (pure attrs); let __k_fi_19 ← (pure ([] : List GkLaw)); __k_fl_18.foldlM (fun us t => (match t with | (KoreApp.App "unit" [] [(KorePattern.App (KoreApp.App e [] []))]) => (let one := (KorePattern.App (KoreApp.App e ([] : List KoreSort) ([] : List KorePattern))); (do let __k_b_23 ← (do let __k_el_21 ← (KayoBody.lift (__kayo_fn_gk_law cx (KorePattern.Equals r r (__kayo_fn_gk_pair c k1 one) k1) true GK_T100)); let __k_el_22 ← (KayoBody.lift (__kayo_fn_gk_law cx (KorePattern.Equals r r (__kayo_fn_gk_pair c one k1) k1) true GK_T100)); pure [__k_el_21, __k_el_22]); pure (us ++ __k_b_23))) | _ => (pure us))) __k_fi_19); (let unit := __k_lv_24; (pure (acc ++ (comm ++ (assoc ++ (idem ++ unit))))))))))))))))))) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (List GkLaw)).run (fun _ => .timeout)
def __kayo_fn_gk_covered_heads (ss : (List KoreSentence)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f _ _)) _) attrs) => (do let __k_if_2 ← (if (__kayo_fn_has_attr attrs "symbol-overload") then pure true else (pure (__kayo_fn_has_attr attrs "overload"))); if __k_if_2 then (pure (KayoSet.insert acc f)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id (KayoSet String))
@[expose] section
inductive kayo_gk_plain_formIn where
  | call_gk_plain_form (p : KorePattern)
inductive kayo_gk_plain_formOut where
  | ret_gk_plain_form : Bool → kayo_gk_plain_formOut
abbrev __kayo_req_gk_plain_form {ε : Type} (p : KorePattern) : KayoBody kayo_gk_plain_formIn kayo_gk_plain_formOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_plain_form p)) fun
    | .ret_gk_plain_form v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_plain_form (p : KorePattern) : KayoBody kayo_gk_plain_formIn kayo_gk_plain_formOut Empty Bool :=
  (match p with | (KorePattern.Mu _ _) => (pure false) | (KorePattern.Nu _ _) => (pure false) | (KorePattern.Rewrites _ _ _) => (pure false) | (KorePattern.StrLit _) => (pure false) | (KorePattern.App (KoreApp.App _ ss xs)) => (do let __k_sc_2 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc s => (if acc then (KayoBody.lift (__kayo_fn_ground s)) else pure false)) __k_fi_1); if __k_sc_2 then (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun acc x => (if acc then ((__kayo_req_gk_plain_form x)) else pure false)) __k_fi_4) else pure false) | _ => (do let __k_fl_5 ← (pure (__kayo_fn_direct_children p)); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc x => (if acc then ((__kayo_req_gk_plain_form x)) else pure false)) __k_fi_6))
def kayo_gk_plain_form_body : kayo_gk_plain_formIn → KayoBody kayo_gk_plain_formIn kayo_gk_plain_formOut Empty kayo_gk_plain_formOut
  | .call_gk_plain_form p => do let v ← __kayo_body_gk_plain_form p; pure (.ret_gk_plain_form v)
def kayo_gk_plain_form_step (r : kayo_gk_plain_formIn → Outcome kayo_gk_plain_formOut) (s : kayo_gk_plain_formIn) := (kayo_gk_plain_form_body s).run r
theorem kayo_gk_plain_form_fuel_mono : FuelMono (runFuel kayo_gk_plain_form_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_plain_form_body)
def __kayo_fn_gk_plain_form_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_plain_form_step fuel (.call_gk_plain_form p) with
  | .ret_gk_plain_form v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_plain_form := @__kayo_fn_gk_plain_form_fuel
def __kayo_fn_gk_plain_form (p : KorePattern) : Outcome Bool := __kayo_fn_gk_plain_form_fuel defaultFuel p
end
@[expose] section
inductive kayo_gk_generatorsIn where
  | call_gk_generators (bound : (List KorePattern)) (p : KorePattern)
inductive kayo_gk_generatorsOut where
  | ret_gk_generators : (Option (List KorePattern)) → kayo_gk_generatorsOut
abbrev __kayo_req_gk_generators {ε : Type} (bound : (List KorePattern)) (p : KorePattern) : KayoBody kayo_gk_generatorsIn kayo_gk_generatorsOut ε (Option (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_gk_generators bound p)) fun
    | .ret_gk_generators v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_generators (bound : (List KorePattern)) (p : KorePattern) : KayoBody kayo_gk_generatorsIn kayo_gk_generatorsOut Empty (Option (List KorePattern)) :=
  (match p with | (KorePattern.Bottom _) => (pure (Option.some ([] : List KorePattern))) | (KorePattern.Or _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (Option.some ([] : List KorePattern))); __k_fl_0.foldlM (fun acc x => (do let __k_scrut_3 ← (do let __k_t2_2 ← ((__kayo_req_gk_generators bound x)); pure (acc, __k_t2_2)); (match __k_scrut_3 with | ((Option.some gs), (Option.some more)) => (pure (Option.some (gs ++ more))) | _ => (pure Option.none)))) __k_fi_1) | (KorePattern.Exists _ v x) => ((__kayo_req_gk_generators (bound ++ [(KorePattern.ElemVar v)]) x)) | (KorePattern.App (KoreApp.App _ _ xs)) => (do let __k_if_8 ← (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_gk_plain_form p)); if __k_sc_4 then (do let __k_fl_5 ← (pure xs); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc x => (if acc then (if (__kayo_fn_has_pat bound x) then pure true else (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_has_vars x)); pure (!__k_nb_7))) else pure false)) __k_fi_6) else pure false); if __k_if_8 then (pure (Option.some [p])) else (pure Option.none)) | _ => (pure Option.none))
def kayo_gk_generators_body : kayo_gk_generatorsIn → KayoBody kayo_gk_generatorsIn kayo_gk_generatorsOut Empty kayo_gk_generatorsOut
  | .call_gk_generators bound p => do let v ← __kayo_body_gk_generators bound p; pure (.ret_gk_generators v)
def kayo_gk_generators_step (r : kayo_gk_generatorsIn → Outcome kayo_gk_generatorsOut) (s : kayo_gk_generatorsIn) := (kayo_gk_generators_body s).run r
theorem kayo_gk_generators_fuel_mono : FuelMono (runFuel kayo_gk_generators_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_generators_body)
def __kayo_fn_gk_generators_fuel (fuel : Nat) (bound : (List KorePattern)) (p : KorePattern) : Outcome (Option (List KorePattern)) := do
  match ← runFuel kayo_gk_generators_step fuel (.call_gk_generators bound p) with
  | .ret_gk_generators v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_generators := @__kayo_fn_gk_generators_fuel
def __kayo_fn_gk_generators (bound : (List KorePattern)) (p : KorePattern) : Outcome (Option (List KorePattern)) := __kayo_fn_gk_generators_fuel defaultFuel bound p
end
def __kayo_fn_gk_listed_cover (body : KorePattern) : Outcome (Option GkCover) :=
  ((do let __k_lv_0 ← (match body with | (KorePattern.Or t _) => (pure (Option.some t)) | (KorePattern.Exists t _ _) => (pure (Option.some t)) | _ => (pure Option.none)); (let s := __k_lv_0; (do let __k_scrut_2 ← (do let __k_t2_1 ← (KayoBody.lift (__kayo_fn_gk_generators ([] : List KorePattern) body)); pure (s, __k_t2_1)); (match __k_scrut_2 with | ((Option.some t), (Option.some gs)) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_ground t)); if __k_if_3 then (pure (Option.some ({ sort := t, gens := gs } : GkCover))) else (pure Option.none)) | _ => (pure Option.none))))) : KayoBody Unit Unit Empty (Option GkCover)).run (fun _ => .timeout)
def __kayo_fn_gk_whole_side (p : KorePattern) : Outcome (Option (List KorePattern)) :=
  ((match p with | (KorePattern.Top _) => (pure (Option.some ([] : List KorePattern))) | (KorePattern.Exists _ v (KorePattern.ElemVar w)) => (if (v == w) then (pure (Option.some ([] : List KorePattern))) else (pure Option.none)) | (KorePattern.Not _ x) => (match x with | (KorePattern.App _) => (do let __k_if_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_gk_plain_form x)); if __k_sc_0 then (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_has_vars x)); pure (!__k_nb_1)) else pure false); if __k_if_2 then (pure (Option.some [x])) else (pure Option.none)) | _ => (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
def __kayo_fn_gk_side_cover (s : KoreSort) (a : KorePattern) (b : KorePattern) : Outcome (Option GkCover) :=
  ((do let __k_scrut_1 ← (do let __k_t2_0 ← (KayoBody.lift (__kayo_fn_gk_whole_side b)); pure (a, __k_t2_0)); (match __k_scrut_1 with | ((KorePattern.App _), (Option.some rest)) => (do let __k_if_5 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_ground s)); if __k_sc_2 then (KayoBody.lift (__kayo_fn_gk_plain_form a)) else pure false); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_has_vars a)); pure (!__k_nb_4)) else pure false); if __k_if_5 then (pure (Option.some ({ sort := s, gens := ([a] ++ rest) } : GkCover))) else (pure Option.none)) | _ => (pure Option.none))) : KayoBody Unit Unit Empty (Option GkCover)).run (fun _ => .timeout)
def __kayo_fn_gk_cover_of (body : KorePattern) : Outcome (Option GkCover) :=
  ((match body with | (KorePattern.Equals s _ a b) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_gk_side_cover s a b)); (match __k_scrut_0 with | Option.none => (KayoBody.lift (__kayo_fn_gk_side_cover s b a)) | found => (pure found))) | _ => (KayoBody.lift (__kayo_fn_gk_listed_cover body))) : KayoBody Unit Unit Empty (Option GkCover)).run (fun _ => .timeout)
def __kayo_fn_gk_covers (ss : (List KoreSentence)) : Outcome (List GkCover) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List GkCover)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_4 ← (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_rf_asserted body attrs)); if __k_if_3 then (KayoBody.lift (__kayo_fn_gk_cover_of body)) else (pure Option.none)) | _ => (pure Option.none)); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : KayoBody Unit Unit Empty (List GkCover)).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_all_belowIn where
  | call_gk_all_below (th : Theory) (a : (List KoreSort)) (b : (List KoreSort))
inductive kayo_gk_all_belowOut where
  | ret_gk_all_below : Bool → kayo_gk_all_belowOut
abbrev __kayo_req_gk_all_below {ε : Type} (th : Theory) (a : (List KoreSort)) (b : (List KoreSort)) : KayoBody kayo_gk_all_belowIn kayo_gk_all_belowOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_all_below th a b)) fun
    | .ret_gk_all_below v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_all_below (th : Theory) (a : (List KoreSort)) (b : (List KoreSort)) : KayoBody kayo_gk_all_belowIn kayo_gk_all_belowOut Empty Bool :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ([], []) => (pure true) | ((x :: xr), (y :: yr)) => (do let __k_sc_3 ← (if (x == y) then pure true else (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_sorts_below th y)); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc z => (if acc then pure true else (pure (z == x)))) __k_fi_2)); if __k_sc_3 then ((__kayo_req_gk_all_below th xr yr)) else pure false) | _ => (pure false)))
def kayo_gk_all_below_body : kayo_gk_all_belowIn → KayoBody kayo_gk_all_belowIn kayo_gk_all_belowOut Empty kayo_gk_all_belowOut
  | .call_gk_all_below th a b => do let v ← __kayo_body_gk_all_below th a b; pure (.ret_gk_all_below v)
def kayo_gk_all_below_step (r : kayo_gk_all_belowIn → Outcome kayo_gk_all_belowOut) (s : kayo_gk_all_belowIn) := (kayo_gk_all_below_body s).run r
theorem kayo_gk_all_below_fuel_mono : FuelMono (runFuel kayo_gk_all_below_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_all_below_body)
def __kayo_fn_gk_all_below_fuel (fuel : Nat) (th : Theory) (a : (List KoreSort)) (b : (List KoreSort)) : Outcome Bool := do
  match ← runFuel kayo_gk_all_below_step fuel (.call_gk_all_below th a b) with
  | .ret_gk_all_below v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_all_below := @__kayo_fn_gk_all_below_fuel
def __kayo_fn_gk_all_below (th : Theory) (a : (List KoreSort)) (b : (List KoreSort)) : Outcome Bool := __kayo_fn_gk_all_below_fuel defaultFuel th a b
end
def __kayo_fn_gk_heads (ss : (List KoreSentence)) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_3 ← (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ _) => (pure (Option.some n)) | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) _ _ _) => (pure (Option.some n)) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List String))
def __kayo_fn_gk_family_closed (th : Theory) (ss : (List KoreSentence)) (family : (KayoSet String)) : Outcome Bool :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List (List KoreSort))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_3 ← (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) args _ _) => (if (KayoSet.contains family n) then (pure (Option.some args)) else (pure Option.none)) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); (let shapes := __k_lv_4; (do let __k_sc_10 ← (do let __k_cmp_9 ← (do let __k_l_8 ← (do let __k_fl_5 ← (pure (__kayo_fn_gk_heads ss)); let __k_fi_6 ← (pure ([] : List String)); __k_fl_5.foldlM (fun __fold_acc_3 __fold_el_4 => (let f := __fold_el_4; (if (KayoSet.contains family f) then (pure (__fold_acc_3 ++ [__fold_el_4])) else (pure __fold_acc_3)))) __k_fi_6); pure (UInt64.ofNat (__k_l_8).length)); pure ((UInt64.ofNat (shapes).length) == __k_cmp_9)); if __k_sc_10 then (do let __k_fl_11 ← (pure shapes); let __k_fi_12 ← (pure true); __k_fl_11.foldlM (fun acc a => (if acc then (do let __k_fl_13 ← (pure shapes); let __k_fi_14 ← (pure true); __k_fl_13.foldlM (fun ok b => (if ok then (do let __k_sc_15 ← (if ((UInt64.ofNat (a).length) != (UInt64.ofNat (b).length)) then pure true else (KayoBody.lift (__kayo_fn_gk_all_below th a b))); if __k_sc_15 then pure true else (KayoBody.lift (__kayo_fn_gk_all_below th b a))) else pure false)) __k_fi_14) else pure false)) __k_fi_12) else pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_lawful (ss : (List KoreSentence)) (f : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (n == f) then (pure (__kayo_fn_rf_law_form attrs)) else pure false) | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (n == f) then (pure (__kayo_fn_rf_law_form attrs)) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_gk_family_plain (ss : (List KoreSentence)) (kb : RfKb) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (__kayo_fn_gk_heads ss)); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc f => (if acc then (if (!(KayoSet.contains (kb).family f)) then pure true else (do let __k_nb_3 ← (do let __k_sc_2 ← (if (KayoSet.contains (kb).fmark f) then pure true else (pure (KayoSet.contains (kb).hooked f))); if __k_sc_2 then pure true else (pure (__kayo_fn_gk_lawful ss f))); pure (!__k_nb_3))) else pure false)) __k_fi_1) : Id Bool)
@[expose] section
inductive kayo_gk_equated_inIn where
  | call_gk_equated_in (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern)
inductive kayo_gk_equated_inOut where
  | ret_gk_equated_in : (KayoSet String) → kayo_gk_equated_inOut
abbrev __kayo_req_gk_equated_in {ε : Type} (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern) : KayoBody kayo_gk_equated_inIn kayo_gk_equated_inOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_gk_equated_in funcs acc p)) fun
    | .ret_gk_equated_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_equated_in (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern) : KayoBody kayo_gk_equated_inIn kayo_gk_equated_inOut Empty (KayoSet String) :=
  (match p with | (KorePattern.Exists _ _ (KorePattern.Equals _ _ (KorePattern.ElemVar _) _)) => (pure acc) | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f _ _)) (KorePattern.App (KoreApp.App g _ _))) => (do let __k_if_0 ← (if (KayoSet.contains funcs f) then pure true else (pure (KayoSet.contains funcs g))); if __k_if_0 then (pure acc) else (pure (KayoSet.insert (KayoSet.insert acc f) g))) | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f _ _)) _) => (pure (KayoSet.insert acc f)) | (KorePattern.Equals _ _ _ (KorePattern.App (KoreApp.App f _ _))) => (pure (KayoSet.insert acc f)) | _ => (do let __k_fl_1 ← (pure (__kayo_fn_direct_children p)); let __k_fi_2 ← (pure acc); __k_fl_1.foldlM (fun a x => ((__kayo_req_gk_equated_in funcs a x))) __k_fi_2))
def kayo_gk_equated_in_body : kayo_gk_equated_inIn → KayoBody kayo_gk_equated_inIn kayo_gk_equated_inOut Empty kayo_gk_equated_inOut
  | .call_gk_equated_in funcs acc p => do let v ← __kayo_body_gk_equated_in funcs acc p; pure (.ret_gk_equated_in v)
def kayo_gk_equated_in_step (r : kayo_gk_equated_inIn → Outcome kayo_gk_equated_inOut) (s : kayo_gk_equated_inIn) := (kayo_gk_equated_in_body s).run r
theorem kayo_gk_equated_in_fuel_mono : FuelMono (runFuel kayo_gk_equated_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_equated_in_body)
def __kayo_fn_gk_equated_in_fuel (fuel : Nat) (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern) : Outcome (KayoSet String) := do
  match ← runFuel kayo_gk_equated_in_step fuel (.call_gk_equated_in funcs acc p) with
  | .ret_gk_equated_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_equated_in := @__kayo_fn_gk_equated_in_fuel
def __kayo_fn_gk_equated_in (funcs : (KayoSet String)) (acc : (KayoSet String)) (p : KorePattern) : Outcome (KayoSet String) := __kayo_fn_gk_equated_in_fuel defaultFuel funcs acc p
end
def __kayo_fn_gk_equated (funcs : (KayoSet String)) (ss : (List KoreSentence)) : Outcome (KayoSet String) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_rf_asserted body attrs)); if __k_if_2 then (KayoBody.lift (__kayo_fn_gk_equated_in funcs acc body)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_gk_kb (th : Theory) (ss : (List KoreSentence)) : Outcome RfKb :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_rf_make_kb th ss)); (let made := __k_lv_0; (let heads := (__kayo_fn_gk_heads ss); (do let __k_lv_12 ← (do let __k_sf_4 ← (do let __k_fl_2 ← (pure ss); let __k_fi_3 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_2.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (__kayo_fn_rf_law_form attrs) then (pure (KayoSet.insert acc n)) else (pure acc)) | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (__kayo_fn_rf_law_form attrs) then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_3); let __k_sf_11 ← (do let __k_if_7 ← (do let __k_fl_5 ← (pure heads); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc f => (if acc then pure true else (if (KayoSet.contains (made).family f) then (pure (__kayo_fn_gk_lawful ss f)) else pure false))) __k_fi_6); if __k_if_7 then (do let __k_fl_8 ← (pure heads); let __k_fi_9 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_8.foldlM (fun acc f => (do let __k_if_10 ← (if (KayoSet.contains (made).ainj f) then (pure (!(KayoSet.contains (made).family f))) else pure false); if __k_if_10 then (pure (KayoSet.insert acc f)) else (pure acc))) __k_fi_9) else (pure (made).ainj)); pure ({ made with law := __k_sf_4, ainj := __k_sf_11 } : RfKb)); (let kb := __k_lv_12; (do let __k_if_13 ← (if ((kb).ctor_mode == Option.none) then pure true else (pure ((kb).ctor_mode == (Option.some "stated-laws-only")))); if __k_if_13 then (do let __k_lv_14 ← (KayoBody.lift (__kayo_fn_gk_equated (th).funcs ss)); (let equated := __k_lv_14; (do let __k_lv_19 ← (do let __k_fl_15 ← (pure ss); let __k_fi_16 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_15.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_if_18 ← (do let __k_sc_17 ← (if (KayoSet.contains (kb).stable n) then (pure (!(__kayo_fn_bare attrs "anywhere"))) else pure false); if __k_sc_17 then (pure (!(KayoSet.contains equated n))) else pure false); if __k_if_18 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_16); (let firm := __k_lv_19; (pure ({ kb with ctor_mode := (Option.some "constructors-unless-equated"), stable := firm } : RfKb)))))) else (pure kb))))))) : KayoBody Unit Unit Empty RfKb).run (fun _ => .timeout)
def __kayo_fn_gk_add (xs : (List KorePattern)) (x : KorePattern) : (List KorePattern) :=
  Id.run ((if (__kayo_fn_has_pat xs x) then (pure xs) else (pure (xs ++ [x]))) : Id (List KorePattern))
def __kayo_fn_gk_axiom_tokens (ss : (List KoreSentence)) (start : KorePattern) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (KayoBody.lift (__kayo_fn_tokens_of start)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_2 then (pure acc) else (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_tokens_of body)); pure (acc ++ __k_b_3))) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_gk_constants (ss : (List KoreSentence)) : (List KorePattern) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_3 ← (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) [] _ _) => (pure (Option.some (KorePattern.App (KoreApp.App n ([] : List KoreSort) ([] : List KorePattern))))) | (KoreSentence.HookedSymbolDecl (KoreHead.Head n []) [] _ _) => (pure (Option.some (KorePattern.App (KoreApp.App n ([] : List KoreSort) ([] : List KorePattern))))) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List KorePattern))
def __kayo_fn_gk_covered_sort (cx : GkCx) (s : KoreSort) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (cx).covers); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc c => (if acc then pure true else (pure ((c).sort == s)))) __k_fi_1) : Id Bool)
def __kayo_fn_gk_member_sort (cx : GkCx) (s : KoreSort) : Bool :=
  Id.run ((if (cx).closed then (do let __k_fl_0 ← (pure (cx).kin); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let q := __k_p1_4; (if acc then pure true else (pure ((__kayo_fn_plain_result ((cx).th).syms q) == (Option.some s))))))))) __k_fi_1) else pure false) : Id Bool)
def __kayo_fn_gk_on (cx : GkCx) (id : String) : Bool :=
  Id.run ((pure (!(KayoSet.contains (cx).off id))) : Id Bool)
def __kayo_fn_gk_one_way (cx : GkCx) (h : String) (hs : (List KoreSort)) : Outcome Bool :=
  ((if (h == "inj") then (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_rf_known ((cx).kb).winj h hs)); if __k_sc_0 then pure true else (if (__kayo_fn_gk_on cx GK_T399) then (KayoBody.lift (__kayo_fn_linked_cast (cx).th h hs)) else pure false)) else (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_rf_known ((cx).kb).winj h hs)); if __k_sc_1 then pure true else (do let __k_sc_2 ← (if (cx).ways then (pure (__kayo_fn_rf_plain_head (cx).kb h)) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_rf_injective (cx).kb h hs)) else pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_rigid (i : Int) (s : KoreSort) : KorePattern :=
  Id.run ((pure (KorePattern.ElemVar (KoreElemVar.ElemVar (KayoConcat.kConcat "Gk'" (toString (i : Int))) s))) : Id KorePattern)
def __kayo_fn_gk_sort_of (cx : GkCx) (p : KorePattern) : Outcome (Option KoreSort) :=
  ((KayoBody.lift (__kayo_fn_result_in ((cx).th).syms p)) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
def __kayo_fn_gk_calls (cx : GkCx) (pool : (List KorePattern)) (acc : (List KorePattern)) (f : String) (fs : (List KoreSort)) (args : (List KoreSort)) (r : KoreSort) : Outcome (List KorePattern) :=
  ((do let __k_if_12 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_nb_5 ← (do let __k_sc_0 ← (if (__kayo_fn_gk_covered_sort cx r) then pure true else (if ((cx).kin != ([] : List (String × String))) then (pure (__kayo_fn_gk_member_sort cx r)) else pure false)); if __k_sc_0 then pure true else (do let __k_sc_2 ← (do let __k_sc_1 ← (if (f != "inj") then (pure ((cx).kin != ([] : List (String × String)))) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_gk_one_way cx f fs)) else pure false); if __k_sc_2 then (do let __k_fl_3 ← (pure args); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc t => (if acc then pure true else (pure (__kayo_fn_gk_member_sort cx t)))) __k_fi_4) else pure false)); pure (!__k_nb_5)); if __k_sc_6 then pure true else (pure (args == ([] : List KoreSort)))); if __k_sc_7 then pure true else (pure (decide ((UInt64.ofNat (args).length) > (2 : UInt64))))); if __k_sc_8 then pure true else (do let __k_nb_11 ← (do let __k_fl_9 ← (pure args); let __k_fi_10 ← (pure true); __k_fl_9.foldlM (fun ok t => (if ok then (KayoBody.lift (__kayo_fn_ground t)) else pure false)) __k_fi_10); pure (!__k_nb_11))); if __k_if_12 then (pure acc) else (do let __k_lv_19 ← (do let __k_fl_13 ← (pure pool); let __k_fi_14 ← (pure ([] : List (KorePattern × KoreSort))); __k_fl_13.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_scrut_18 ← (do let __k_if_16 ← (KayoBody.lift (__kayo_fn_has_vars t)); if __k_if_16 then (pure Option.none) else (do let __k_scrut_17 ← (KayoBody.lift (__kayo_fn_gk_sort_of cx t)); (match __k_scrut_17 with | (Option.some s) => (pure (Option.some (t, s))) | Option.none => (pure Option.none)))); (match __k_scrut_18 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_14); (let typed := __k_lv_19; (do let __k_lv_41 ← (do let __k_fl_20 ← (pure args); let __k_fi_21 ← (pure ([([] : List KorePattern)], (0 : Int))); __k_fl_20.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_22 ← (pure __fold_acc); (let __k_p1_39 := (__k_lv_22).1; let __k_p2_40 := (__k_lv_22).2; (let done := __k_p1_39; (let i := __k_p2_40; (let t := __fold_elem; (do let __k_lv_32 ← (do let __k_l_31 ← (do let __k_l_30 ← (do let __k_fl_24 ← (pure typed); let __k_fi_25 ← (pure ([] : List KorePattern)); __k_fl_24.foldlM (fun __fold_acc_3 __fold_el_4 => (do let __k_lv_26 ← (pure __fold_el_4); (let __k_p1_28 := (__k_lv_26).1; let __k_p2_29 := (__k_lv_26).2; (let p := __k_p1_28; (let s := __k_p2_29; (do let __k_scrut_27 ← (if (s == t) then (pure (Option.some p)) else (pure Option.none)); (match __k_scrut_27 with | (Option.some __fm_val_5) => (pure (__fold_acc_3 ++ [__fm_val_5])) | Option.none => (pure __fold_acc_3)))))))) __k_fi_25); pure (kayoListTake __k_l_30 (3 : UInt64))); pure (__k_l_31 ++ [(__kayo_fn_gk_rigid i t)])); (let fits := __k_lv_32; (do let __k_t1_37 ← (do let __k_fl_33 ← (pure done); let __k_fi_34 ← (pure ([] : List (List KorePattern))); __k_fl_33.foldlM (fun out row => (do let __k_fl_35 ← (pure fits); let __k_fi_36 ← (pure out); __k_fl_35.foldlM (fun o p => (pure (o ++ [(row ++ [p])]))) __k_fi_36)) __k_fi_34); let __k_t2_38 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); pure (__k_t1_37, __k_t2_38)))))))))) __k_fi_21); (let __k_p1_44 := (__k_lv_41).1; let __k_p2_45 := (__k_lv_41).2; (let rows := __k_p1_44; (do let __k_fl_42 ← (pure rows); let __k_fi_43 ← (pure acc); __k_fl_42.foldlM (fun a row => (pure (__kayo_fn_gk_add a (KorePattern.App (KoreApp.App f fs row))))) __k_fi_43))))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_gk_plain_sorts (ss : (List KoreSentence)) : (List KoreSort) :=
  Id.run ((do let __k_l_4 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_3 ← (match s with | (KoreSentence.SortDecl n [] _) => (pure (Option.some (KoreSort.App n ([] : List KoreSort)))) | (KoreSentence.HookedSortDecl n [] _) => (pure (Option.some (KoreSort.App n ([] : List KoreSort)))) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); pure (kayoListTake __k_l_4 (6 : UInt64))) : Id (List KoreSort))
def __kayo_fn_gk_generic (cx : GkCx) (ss : (List KoreSentence)) (pool : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_lv_8 ← (do let __k_fl_0 ← (pure (kayoListTake ((cx).th).subsorts (8 : UInt64))); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let a := __k_p1_6; (let b := __k_p2_7; (do let __k_if_5 ← (do let __k_sc_4 ← (if (a != b) then (pure (__kayo_fn_rf_ground_sort a)) else pure false); if __k_sc_4 then (pure (__kayo_fn_rf_ground_sort b)) else pure false); if __k_if_5 then (KayoBody.lift (__kayo_fn_gk_calls cx pool acc "inj" [a, b] [a] b)) else (pure acc)))))))) __k_fi_1); (let cast := __k_lv_8; (do let __k_fl_9 ← (pure ss); let __k_fi_10 ← (pure cast); __k_fl_9.foldlM (fun acc x => (match x with | (KoreSentence.SymbolDecl (KoreHead.Head f []) args r _) => (KayoBody.lift (__kayo_fn_gk_calls cx pool acc f ([] : List KoreSort) args r)) | (KoreSentence.HookedSymbolDecl (KoreHead.Head f []) args r _) => (KayoBody.lift (__kayo_fn_gk_calls cx pool acc f ([] : List KoreSort) args r)) | (KoreSentence.SymbolDecl (KoreHead.Head f [q]) args r attrs) => (do let __k_if_11 ← (if (f == "inj") then pure true else (pure (!(__kayo_fn_bare attrs "constructor")))); if __k_if_11 then (pure acc) else (do let __k_fl_12 ← (pure (__kayo_fn_gk_plain_sorts ss)); let __k_fi_13 ← (pure acc); __k_fl_12.foldlM (fun a s => (do let __k_arg_18 ← (do let __k_fl_14 ← (pure args); let __k_fi_15 ← (pure ([] : List KoreSort)); __k_fl_14.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_17 ← (KayoBody.lift (__kayo_fn_subst_sort [q] [s] t)); pure (__fold_acc_0 ++ [__k_e_17])))) __k_fi_15); let __k_arg_19 ← (KayoBody.lift (__kayo_fn_subst_sort [q] [s] r)); KayoBody.lift (__kayo_fn_gk_calls cx pool a f [s] __k_arg_18 __k_arg_19))) __k_fi_13)) | _ => (pure acc))) __k_fi_10))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_gk_spread_args (g : KorePattern) : Outcome Bool :=
  ((match g with | (KorePattern.App (KoreApp.App _ _ xs)) => (do let __k_arg_4 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_has_vars x)); if __k_if_3 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); pure (__kayo_fn_distinct_vars __k_arg_4)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_cast_beneath (cx : GkCx) (lo : KoreSort) (hi : KoreSort) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (lo != hi) then (pure (hi != (KoreSort.App "SortK" ([] : List KoreSort)))) else pure false); if __k_sc_0 then (KayoBody.lift (__kayo_fn_linked_cast (cx).th "inj" [lo, hi])) else pure false); if __k_sc_1 then (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_gk_all_below (cx).th [hi] [lo])); pure (!__k_nb_2)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_cast_heads (cx : GkCx) (h : String) (g : String) (gs : (List KoreSort)) : Outcome Bool :=
  ((do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (g == "inj") then (pure (h != "inj")) else pure false); if __k_sc_0 then (pure (KayoSet.contains ((cx).th).cast_scope h)) else pure false); if __k_sc_1 then (pure (!(KayoSet.contains ((cx).kb).family h))) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_linked_cast (cx).th g gs)) else pure false); if __k_sc_3 then (do let __k_fl_4 ← (pure gs); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun acc s => (if acc then (pure (__kayo_fn_rf_ground_sort s)) else pure false)) __k_fi_5) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_casts_part (cx : GkCx) (hs : (List KoreSort)) (gs : (List KoreSort)) : Outcome Bool :=
  ((let __k_scrut_0 := (hs, gs); (match __k_scrut_0 with | ((a :: [s]), (b :: [t])) => (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (s == t) then (pure (a != b)) else pure false); if __k_sc_1 then (pure (__kayo_fn_rf_ground_sort a)) else pure false); if __k_sc_2 then (pure (__kayo_fn_rf_ground_sort b)) else pure false); if __k_sc_3 then (pure (__kayo_fn_rf_ground_sort s)) else pure false); if __k_sc_4 then (KayoBody.lift (__kayo_fn_linked_cast (cx).th "inj" hs)) else pure false); if __k_sc_5 then (KayoBody.lift (__kayo_fn_linked_cast (cx).th "inj" gs)) else pure false); if __k_sc_6 then (do let __k_lv_8 ← (do let __k_l_7 ← (KayoBody.lift (__kayo_fn_sorts_below (cx).th a)); pure (__k_l_7 ++ [a])); (let low := __k_lv_8; (do let __k_lv_10 ← (do let __k_l_9 ← (KayoBody.lift (__kayo_fn_sorts_below (cx).th b)); pure (__k_l_9 ++ [b])); (let other := __k_lv_10; (do let __k_nb_15 ← (do let __k_fl_11 ← (pure low); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun acc x => (if acc then pure true else (do let __k_fl_13 ← (pure other); let __k_fi_14 ← (pure false); __k_fl_13.foldlM (fun c y => (if c then pure true else (pure (x == y)))) __k_fi_14))) __k_fi_12); pure (!__k_nb_15)))))) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_members_apart (cx : GkCx) : Bool :=
  Id.run ((let policy := (__kayo_fn_reading (cx).th "overload-uncovered-arguments"); (do let __k_sc_1 ← (if (__kayo_fn_gk_on cx GK_T407) then (pure (cx).closed) else pure false); if __k_sc_1 then (do let __k_sc_2 ← (if (policy == (Option.some "meet-closed-family")) then pure true else (pure (policy == (Option.some "overload-equal")))); if __k_sc_2 then pure true else (pure (policy == (Option.some "distinct")))) else pure false)) : Id Bool)
@[expose] section
inductive kayo_gk_args_offIn where
  | call_gk_args_off (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern))
  | call_gk_off_cast (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern)
  | call_gk_uncovered (cx : GkCx) (x : KorePattern)
inductive kayo_gk_args_offOut where
  | ret_gk_args_off : Bool → kayo_gk_args_offOut
  | ret_gk_off_cast : Bool → kayo_gk_args_offOut
  | ret_gk_uncovered : Bool → kayo_gk_args_offOut
abbrev __kayo_req_gk_args_off {ε : Type} (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) : KayoBody kayo_gk_args_offIn kayo_gk_args_offOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_args_off cx ls ws xs)) fun
    | .ret_gk_args_off v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_gk_off_cast {ε : Type} (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) : KayoBody kayo_gk_args_offIn kayo_gk_args_offOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_off_cast cx lo hi x)) fun
    | .ret_gk_off_cast v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_gk_uncovered {ε : Type} (cx : GkCx) (x : KorePattern) : KayoBody kayo_gk_args_offIn kayo_gk_args_offOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_uncovered cx x)) fun
    | .ret_gk_uncovered v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_args_off (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) : KayoBody kayo_gk_args_offIn kayo_gk_args_offOut Empty Bool :=
  (let __k_scrut_0 := (ls, (ws, xs)); (match __k_scrut_0 with | ((l :: lr), ((w :: wr), (x :: xr))) => (do let __k_sc_1 ← (if (l != w) then ((__kayo_req_gk_off_cast cx l w x)) else pure false); if __k_sc_1 then pure true else ((__kayo_req_gk_args_off cx lr wr xr))) | _ => (pure false)))
def __kayo_body_gk_off_cast (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) : KayoBody kayo_gk_args_offIn kayo_gk_args_offOut Empty Bool :=
  (match x with | (KorePattern.App (KoreApp.App h hs _)) => (if (h == "inj") then (if (__kayo_fn_gk_on cx GK_T401) then (KayoBody.lift (__kayo_fn_gk_casts_part cx [lo, hi] hs)) else pure false) else (do let __k_sc_0 ← (if (__kayo_fn_gk_on cx GK_T401) then (KayoBody.lift (__kayo_fn_gk_cast_heads cx h "inj" [lo, hi])) else pure false); if __k_sc_0 then pure true else (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_gk_cast_beneath cx lo hi)); if __k_sc_1 then ((__kayo_req_gk_uncovered cx x)) else pure false))) | _ => (pure false))
def __kayo_body_gk_uncovered (cx : GkCx) (x : KorePattern) : KayoBody kayo_gk_args_offIn kayo_gk_args_offOut Empty Bool :=
  (match x with | (KorePattern.App (KoreApp.App h [] xs)) => (do let __k_sc_0 ← (if (__kayo_fn_gk_members_apart cx) then (pure (KayoSet.contains ((cx).kb).family h)) else pure false); if __k_sc_0 then (let ws := (__kayo_fn_args_of ((cx).th).syms h); (if ((UInt64.ofNat (ws).length) == (UInt64.ofNat (xs).length)) then (do let __k_fl_2 ← (KayoBody.lift (__kayo_fn_family_of (cx).kin [h] [h])); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc m => (let ls := (__kayo_fn_args_of ((cx).th).syms m); (if acc then (do let __k_sc_6 ← (if (m == h) then pure true else (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_gk_all_below (cx).th ls ws)); pure (!__k_nb_5))); if __k_sc_6 then pure true else ((__kayo_req_gk_args_off cx ls ws xs))) else pure false))) __k_fi_3) else pure false)) else pure false) | _ => (pure false))
def kayo_gk_args_off_body : kayo_gk_args_offIn → KayoBody kayo_gk_args_offIn kayo_gk_args_offOut Empty kayo_gk_args_offOut
  | .call_gk_args_off cx ls ws xs => do let v ← __kayo_body_gk_args_off cx ls ws xs; pure (.ret_gk_args_off v)
  | .call_gk_off_cast cx lo hi x => do let v ← __kayo_body_gk_off_cast cx lo hi x; pure (.ret_gk_off_cast v)
  | .call_gk_uncovered cx x => do let v ← __kayo_body_gk_uncovered cx x; pure (.ret_gk_uncovered v)
def kayo_gk_args_off_step (r : kayo_gk_args_offIn → Outcome kayo_gk_args_offOut) (s : kayo_gk_args_offIn) := (kayo_gk_args_off_body s).run r
theorem kayo_gk_args_off_fuel_mono : FuelMono (runFuel kayo_gk_args_off_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_args_off_body)
theorem kayo_gk_args_off_step_eq (__r : kayo_gk_args_offIn → Outcome kayo_gk_args_offOut) (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) :
    kayo_gk_args_off_step __r (.call_gk_args_off cx ls ws xs) =
      KayoProg.run (do let v ← __kayo_body_gk_args_off cx ls ws xs; pure (.ret_gk_args_off v)) __r := rfl
abbrev kayo_gk_off_castIn := kayo_gk_args_offIn
abbrev kayo_gk_off_castOut := kayo_gk_args_offOut
abbrev kayo_gk_off_cast_step := kayo_gk_args_off_step
theorem kayo_gk_off_cast_fuel_mono : FuelMono (runFuel kayo_gk_off_cast_step) := kayo_gk_args_off_fuel_mono
theorem kayo_gk_off_cast_step_eq (__r : kayo_gk_args_offIn → Outcome kayo_gk_args_offOut) (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) :
    kayo_gk_off_cast_step __r (.call_gk_off_cast cx lo hi x) =
      KayoProg.run (do let v ← __kayo_body_gk_off_cast cx lo hi x; pure (.ret_gk_off_cast v)) __r := rfl
abbrev kayo_gk_uncoveredIn := kayo_gk_args_offIn
abbrev kayo_gk_uncoveredOut := kayo_gk_args_offOut
abbrev kayo_gk_uncovered_step := kayo_gk_args_off_step
theorem kayo_gk_uncovered_fuel_mono : FuelMono (runFuel kayo_gk_uncovered_step) := kayo_gk_args_off_fuel_mono
theorem kayo_gk_uncovered_step_eq (__r : kayo_gk_args_offIn → Outcome kayo_gk_args_offOut) (cx : GkCx) (x : KorePattern) :
    kayo_gk_uncovered_step __r (.call_gk_uncovered cx x) =
      KayoProg.run (do let v ← __kayo_body_gk_uncovered cx x; pure (.ret_gk_uncovered v)) __r := rfl
def __kayo_fn_gk_args_off_fuel (fuel : Nat) (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_gk_args_off_step fuel (.call_gk_args_off cx ls ws xs) with
  | .ret_gk_args_off v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_args_off := @__kayo_fn_gk_args_off_fuel
def __kayo_fn_gk_args_off (cx : GkCx) (ls : (List KoreSort)) (ws : (List KoreSort)) (xs : (List KorePattern)) : Outcome Bool := __kayo_fn_gk_args_off_fuel defaultFuel cx ls ws xs
def __kayo_fn_gk_off_cast_fuel (fuel : Nat) (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_args_off_step fuel (.call_gk_off_cast cx lo hi x) with
  | .ret_gk_off_cast v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_off_cast := @__kayo_fn_gk_off_cast_fuel
def __kayo_fn_gk_off_cast (cx : GkCx) (lo : KoreSort) (hi : KoreSort) (x : KorePattern) : Outcome Bool := __kayo_fn_gk_off_cast_fuel defaultFuel cx lo hi x
def __kayo_fn_gk_uncovered_fuel (fuel : Nat) (cx : GkCx) (x : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_args_off_step fuel (.call_gk_uncovered cx x) with
  | .ret_gk_uncovered v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_uncovered := @__kayo_fn_gk_uncovered_fuel
def __kayo_fn_gk_uncovered (cx : GkCx) (x : KorePattern) : Outcome Bool := __kayo_fn_gk_uncovered_fuel defaultFuel cx x
end
def __kayo_fn_gk_seed_terms (cx : GkCx) (ss : (List KoreSentence)) (start : KorePattern) : Outcome (List KorePattern) :=
  ((do let __k_lv_6 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_rf_written_apps ss start)); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_if_5 ← (do let __k_sc_4 ← (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_3)); if __k_sc_4 then (KayoBody.lift (__kayo_fn_gk_plain_form p)) else pure false); if __k_if_5 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); (let written := __k_lv_6; (do let __k_lv_12 ← (do let __k_fl_7 ← (do let __k_a_10 ← (do let __k_b_9 ← (KayoBody.lift (__kayo_fn_gk_axiom_tokens ss start)); pure ((__kayo_fn_gk_constants ss) ++ __k_b_9)); pure (__k_a_10 ++ written)); let __k_fi_8 ← (pure ([] : List KorePattern)); __k_fl_7.foldlM (fun acc p => (do let __k_if_11 ← (KayoBody.lift (__kayo_fn_rf_fits GK_TERM_SIZE p)); if __k_if_11 then (pure (__kayo_fn_gk_add acc p)) else (pure acc))) __k_fi_8); (let known := __k_lv_12; (do let __k_lv_13 ← (KayoBody.lift (__kayo_fn_gk_generic cx ss known)); (let first := __k_lv_13; (do let __k_lv_20 ← (do let __k_sc_14 ← (if (cx).closed then (pure ((cx).kin != ([] : List (String × String)))) else pure false); if __k_sc_14 then pure true else (do let __k_fl_15 ← (pure (cx).covers); let __k_fi_16 ← (pure false); __k_fl_15.foldlM (fun acc c => (if acc then pure true else (do let __k_fl_17 ← (pure (c).gens); let __k_fi_18 ← (pure false); __k_fl_17.foldlM (fun b g => (if b then pure true else (do let __k_nb_19 ← (KayoBody.lift (__kayo_fn_gk_spread_args g)); pure (!__k_nb_19)))) __k_fi_18))) __k_fi_16)); (let nested := __k_lv_20; (do let __k_lv_28 ← (if nested then (do let __k_b_27 ← (do let __k_arg_26 ← (do let __k_a_25 ← (do let __k_fl_21 ← (pure first); let __k_fi_22 ← (pure ([] : List KorePattern)); __k_fl_21.foldlM (fun __fold_acc_2 __fold_el_3 => (let t := __fold_el_3; (do let __k_if_24 ← (KayoBody.lift (__kayo_fn_gk_uncovered cx t)); if __k_if_24 then (pure (__fold_acc_2 ++ [__fold_el_3])) else (pure __fold_acc_2)))) __k_fi_22); pure (__k_a_25 ++ ((kayoListTake known (2 : UInt64)) ++ first))); KayoBody.lift (__kayo_fn_gk_generic cx ss __k_arg_26)); pure (first ++ __k_b_27)) else (pure first)); (let more := __k_lv_28; (do let __k_lv_33 ← (do let __k_fl_29 ← (pure more); let __k_fi_30 ← (pure ([] : List KorePattern)); __k_fl_29.foldlM (fun acc p => (do let __k_fl_31 ← (KayoBody.lift (__kayo_fn_rigid_leaves p)); let __k_fi_32 ← (pure acc); __k_fl_31.foldlM (fun a v => (pure (__kayo_fn_gk_add a v))) __k_fi_32)) __k_fi_30); (let vars := __k_lv_33; (do let __k_lv_44 ← (do let __k_fl_34 ← (pure (cx).laws); let __k_fi_35 ← (pure ([] : List KorePattern)); __k_fl_34.foldlM (fun acc w => (do let __k_fl_36 ← (pure (w).vars); let __k_fi_37 ← (pure acc); __k_fl_36.foldlM (fun __fold_acc __fold_elem => (let a := __fold_acc; (do let __k_lv_39 ← (pure __fold_elem); (let __k_p1_42 := (__k_lv_39).1; let __k_p2_43 := (__k_lv_39).2; (let s := __k_p2_43; (do let __k_fl_40 ← (KayoLift.kLift (__kayo_fn_hk_samples (cx).th s (3 : Int))); let __k_fi_41 ← (pure a); __k_fl_40.foldlM (fun b t => (pure (__kayo_fn_gk_add b t))) __k_fi_41)))))) __k_fi_37)) __k_fi_35); (let samples := __k_lv_44; (do let __k_l_47 ← (do let __k_fl_45 ← (pure (vars ++ (more ++ samples))); let __k_fi_46 ← (pure (kayoListTake known (UInt64.ofInt GK_TERM_CAP))); __k_fl_45.foldlM (fun acc p => (pure (__kayo_fn_gk_add acc p))) __k_fi_46); let __k_n_49 ← (do let __k_iv_48 ← (KayoLift.kLift (KayoInt.kMul (2 : Int) GK_TERM_CAP)); pure (UInt64.ofInt __k_iv_48)); pure (kayoListTake __k_l_47 __k_n_49)))))))))))))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_gk_termlike (p : KorePattern) : Bool :=
  (match p with | (KorePattern.App _) => true | (KorePattern.Dv _ _) => true | (KorePattern.ElemVar _) => true | (KorePattern.Bottom _) => true | _ => false)
def __kayo_fn_gk_witnesses (cx : GkCx) : Outcome (List (KorePattern × KorePattern)) :=
  ((do let __k_lv_23 ← (do let __k_fl_0 ← (pure (cx).laws); let __k_fi_1 ← (pure (([] : List (KorePattern × KorePattern)), (100 : Int))); __k_fl_0.foldlM (fun __fold_acc_2 __fold_elem_2 => (do let __k_lv_2 ← (pure __fold_acc_2); (let __k_p1_21 := (__k_lv_2).1; let __k_p2_22 := (__k_lv_2).2; (let acc := __k_p1_21; (let i := __k_p2_22; (let w := __fold_elem_2; (let __k_scrut_4 := (w).body; (match __k_scrut_4 with | (KorePattern.Implies _ prem _) => (do let __k_fl_5 ← (KayoBody.lift (__kayo_fn_flatten_and prem)); let __k_fi_6 ← (pure (acc, i)); __k_fl_5.foldlM (fun __fold_acc_1 __fold_elem_1 => (do let __k_lv_7 ← (pure __fold_acc_1); (let __k_p1_19 := (__k_lv_7).1; let __k_p2_20 := (__k_lv_7).2; (let a := __k_p1_19; (let n := __k_p2_20; (let c := __fold_elem_1; (match c with | (KorePattern.In _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar _ s)) t) => (do let __k_if_17 ← (do let __k_sc_10 ← (do let __k_sc_9 ← (KayoBody.lift (__kayo_fn_has_vars t)); if __k_sc_9 then pure true else (pure (!(__kayo_fn_gk_termlike t)))); if __k_sc_10 then pure true else (do let __k_fl_11 ← (pure a); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_14 ← (pure __fold_elem); (let __k_p1_15 := (__k_lv_14).1; let __k_p2_16 := (__k_lv_14).2; (let u := __k_p2_16; (if b then pure true else (pure (u == t)))))))) __k_fi_12)); if __k_if_17 then (pure (a, n)) else (do let __k_t2_18 ← (KayoLift.kLift (KayoInt.kAdd n (1 : Int))); pure ((a ++ [((__kayo_fn_gk_rigid n s), t)]), __k_t2_18))) | _ => (pure (a, n))))))))) __k_fi_6) | _ => (pure (acc, i)))))))))) __k_fi_1); (let __k_p1_24 := (__k_lv_23).1; let __k_p2_25 := (__k_lv_23).2; (let found := __k_p1_24; (pure found)))) : KayoBody Unit Unit Empty (List (KorePattern × KorePattern))).run (fun _ => .timeout)
def __kayo_fn_gk_least (mine : Prio) (all : (List Prio)) : Bool :=
  Id.run ((if (decide ((UInt64.ofNat (all).length) <= (1 : UInt64))) then pure true else (match mine with | (Prio.Known n) => (do let __k_fl_0 ← (pure all); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc p => (if acc then (match p with | (Prio.Known m) => (pure (decide (n <= m))) | (Prio.Unknown _) => (pure false)) else pure false)) __k_fi_1) | (Prio.Unknown _) => (pure false))) : Id Bool)
def __kayo_fn_gk_choose (mode : Int) (mine : Prio) (all : (List Prio)) : Bool :=
  Id.run ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure all); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (match p with | (Prio.Unknown _) => (pure true) | (Prio.Known _) => (pure false)))) __k_fi_1); (let «open» := __k_lv_2; (do let __k_if_3 ← (if (!«open») then pure true else (pure ((UInt64.ofNat (all).length) != (2 : UInt64)))); if __k_if_3 then (pure (__kayo_fn_gk_least mine all)) else (match mine with | (Prio.Unknown _) => (pure (mode == (0 : Int))) | (Prio.Known _) => (pure (mode == (1 : Int))))))) : Id Bool)
def __kayo_fn_gk_eqn_head (funcs : (KayoSet String)) (body : KorePattern) : (Option String) :=
  Id.run ((match body with | (KorePattern.Implies _ _ (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f _ _)) _)) => (if (KayoSet.contains funcs f) then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none)) : Id (Option String))
def __kayo_fn_gk_prio (th : Theory) (body : KorePattern) (attrs : (List KoreApp)) : Outcome Prio :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_classify (th).funcs (th).readings body attrs)); (match __k_scrut_0 with | (Shape.EqnShape _ (Eqn.Eqn n _ _ _ _)) => (pure n) | _ => (pure (Prio.Unknown "")))) : KayoBody Unit Unit Empty Prio).run (fun _ => .timeout)
def __kayo_fn_gk_same_items (cx : GkCx) (body : KorePattern) : Bool :=
  Id.run ((match body with | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f _ (x :: [y]))) z) => (do let __k_sc_0 ← (if (x == y) then (pure (y == z)) else pure false); if __k_sc_0 then (pure ((__kayo_fn_hook_of (cx).th f) == (Option.some "SET.concat"))) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_gk_schema (p : KorePattern) : Bool :=
  Id.run ((do let __k_sc_0 ← (if ((__kayo_fn_one_value_app p) != Option.none) then pure true else (pure ((__kayo_fn_apart_heads p) != Option.none))); if __k_sc_0 then pure true else (pure ((__kayo_fn_injective_app p) != Option.none))) : Id Bool)
def __kayo_fn_gk_written_laws (cx : GkCx) (ss : (List KoreSentence)) (mode : Int) : Outcome (List GkLaw) :=
  ((do let __k_lv_5 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List (KorePattern × (List KoreApp)))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_4 ← (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_rf_asserted body attrs)); if __k_if_3 then (pure (Option.some (body, attrs))) else (pure Option.none)) | _ => (pure Option.none)); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); (let axs := __k_lv_5; (do let __k_lv_15 ← (do let __k_fl_6 ← (pure axs); let __k_fi_7 ← (pure ([] : List (String × Prio))); __k_fl_6.foldlM (fun __fold_acc_3 __fold_el_4 => (do let __k_lv_8 ← (pure __fold_el_4); (let __k_p1_13 := (__k_lv_8).1; let __k_p2_14 := (__k_lv_8).2; (let body := __k_p1_13; (let attrs := __k_p2_14; (do let __k_scrut_12 ← (let __k_scrut_9 := (__kayo_fn_gk_eqn_head ((cx).th).funcs body); (match __k_scrut_9 with | (Option.some f) => (do let __k_arg_11 ← (do let __k_t2_10 ← (KayoBody.lift (__kayo_fn_gk_prio (cx).th body attrs)); pure (f, __k_t2_10)); pure (Option.some __k_arg_11)) | Option.none => (pure Option.none))); (match __k_scrut_12 with | (Option.some __fm_val_5) => (pure (__fold_acc_3 ++ [__fm_val_5])) | Option.none => (pure __fold_acc_3)))))))) __k_fi_7); (let prios := __k_lv_15; (do let __k_fl_16 ← (pure axs); let __k_fi_17 ← (pure ([] : List GkLaw)); __k_fl_16.foldlM (fun __fold_acc_6 __fold_el_7 => (do let __k_lv_18 ← (pure __fold_el_7); (let __k_p1_45 := (__k_lv_18).1; let __k_p2_46 := (__k_lv_18).2; (let body := __k_p1_45; (let attrs := __k_p2_46; (do let __k_scrut_44 ← (do let __k_if_24 ← (do let __k_sc_22 ← (do let __k_sc_21 ← (do let __k_sc_20 ← (do let __k_nb_19 ← (KayoBody.lift (__kayo_fn_gk_plain_form body)); pure (!__k_nb_19)); if __k_sc_20 then pure true else (pure (__kayo_fn_gk_same_items cx body))); if __k_sc_21 then pure true else (pure (__kayo_fn_gk_schema body))); if __k_sc_22 then pure true else (do let __k_cmp_23 ← (KayoBody.lift (__kayo_fn_gk_cover_of body)); pure (__k_cmp_23 != Option.none))); if __k_if_24 then (pure Option.none) else (do let __k_lv_34 ← (let __k_scrut_25 := (__kayo_fn_gk_eqn_head ((cx).th).funcs body); (match __k_scrut_25 with | (Option.some f) => (do let __k_arg_26 ← (KayoBody.lift (__kayo_fn_gk_prio (cx).th body attrs)); let __k_arg_33 ← (do let __k_fl_27 ← (pure prios); let __k_fi_28 ← (pure ([] : List Prio)); __k_fl_27.foldlM (fun __fold_acc_8 __fold_el_9 => (do let __k_lv_29 ← (pure __fold_el_9); (let __k_p1_31 := (__k_lv_29).1; let __k_p2_32 := (__k_lv_29).2; (let g := __k_p1_31; (let n := __k_p2_32; (do let __k_scrut_30 ← (if (g == f) then (pure (Option.some n)) else (pure Option.none)); (match __k_scrut_30 with | (Option.some __fm_val_10) => (pure (__fold_acc_8 ++ [__fm_val_10])) | Option.none => (pure __fold_acc_8)))))))) __k_fi_28); pure (__kayo_fn_gk_choose mode __k_arg_26 __k_arg_33)) | Option.none => (pure true))); (let least := __k_lv_34; (do let __k_lv_35 ← (KayoBody.lift (__kayo_fn_gk_law cx body least "")); (let raw := __k_lv_35; (do let __k_lv_36 ← (if (__kayo_fn_gk_same_items cx (raw).body) then (pure ({ raw with source := GK_T35 } : GkLaw)) else (pure raw)); (let w := __k_lv_36; (do let __k_if_43 ← (if (decide ((UInt64.ofNat ((w).vars).length) <= (5 : UInt64))) then (do let __k_fl_37 ← (pure (w).vars); let __k_fi_38 ← (pure true); __k_fl_37.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_40 ← (pure __fold_elem); (let __k_p1_41 := (__k_lv_40).1; let __k_p2_42 := (__k_lv_40).2; (let s := __k_p2_42; (if acc then (KayoBody.lift (__kayo_fn_ground s)) else pure false)))))) __k_fi_38) else pure false); if __k_if_43 then (pure (Option.some w)) else (pure Option.none))))))))); (match __k_scrut_44 with | (Option.some __fm_val_11) => (pure (__fold_acc_6 ++ [__fm_val_11])) | Option.none => (pure __fold_acc_6)))))))) __k_fi_17))))) : KayoBody Unit Unit Empty (List GkLaw)).run (fun _ => .timeout)
def __kayo_fn_gk_context (th : Theory) (ss : (List KoreSentence)) (start : KorePattern) (mode : Int) : Outcome GkCx :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_gk_kb th ss)); (let kb := __k_lv_0; (do let __k_lv_6 ← (do let __k_sf_1 ← (KayoBody.lift (__kayo_fn_gk_covers ss)); let __k_sf_4 ← (do let __k_fl_2 ← (pure ss); let __k_fi_3 ← (pure ([] : List (String × String))); __k_fl_2.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ _ attrs) => (pure (acc ++ (__kayo_fn_attr_pairs attrs))) | _ => (pure acc))) __k_fi_3); let __k_sf_5 ← (if (__kayo_fn_gk_family_plain ss kb) then (KayoBody.lift (__kayo_fn_gk_family_closed th ss (kb).family)) else pure false); pure ({ th := th, kb := kb, off := (KayoSet.empty : KayoSet String), covers := __k_sf_1, laws := ([] : List GkLaw), seeds := ([] : List KorePattern), wits := ([] : List (KorePattern × KorePattern)), small := ([] : List KoreSort), covered := (__kayo_fn_gk_covered_heads ss), kin := __k_sf_4, ways := true, closed := __k_sf_5 } : GkCx)); (let base := __k_lv_6; (do let __k_lv_10 ← (do let __k_sf_9 ← (do let __k_a_7 ← (KayoBody.lift (__kayo_fn_gk_written_laws base ss mode)); let __k_b_8 ← (KayoBody.lift (__kayo_fn_gk_attr_laws base ss)); pure (__k_a_7 ++ __k_b_8)); pure ({ base with laws := __k_sf_9 } : GkCx)); (let ruled := __k_lv_10; (do let __k_lv_19 ← (do let __k_fl_11 ← (pure (ruled).covers); let __k_fi_12 ← (pure ([] : List KoreSort)); __k_fl_11.foldlM (fun __fold_acc_0 __fold_el_1 => (let c := __fold_el_1; (do let __k_scrut_18 ← (let __k_scrut_14 := (c).gens; (match __k_scrut_14 with | [g] => (do let __k_if_17 ← (do let __k_sc_16 ← (do let __k_nb_15 ← (KayoBody.lift (__kayo_fn_has_vars g)); pure (!__k_nb_15)); if __k_sc_16 then (KayoBody.lift (__kayo_fn_gk_single ruled g)) else pure false); if __k_if_17 then (pure (Option.some (c).sort)) else (pure Option.none)) | _ => (pure Option.none))); (match __k_scrut_18 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_12); (let small := __k_lv_19; (do let __k_sf_20 ← (KayoBody.lift (__kayo_fn_gk_seed_terms ruled ss start)); let __k_sf_21 ← (KayoBody.lift (__kayo_fn_gk_witnesses ruled)); pure ({ ruled with seeds := __k_sf_20, wits := __k_sf_21, small := small } : GkCx)))))))))) : KayoBody Unit Unit Empty GkCx).run (fun _ => .timeout)
def __kayo_fn_gk_word_count (ws : Words) (ss : (List KoreSentence)) (s : KoreSort) : Outcome (Option Int) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_marked_width ws ss s)); (match __k_scrut_0 with | (Option.some w) => (do let __k_if_2 ← (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_int_bits GK_DECL_CAP)); pure (decide (w < __k_cmp_1))); if __k_if_2 then (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_pow2 w)); pure (Option.some __k_arg_3)) else (pure Option.none)) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_gk_carrier (ws : Words) (ss : (List KoreSentence)) (s : KoreSort) : Outcome (Option (Int × String)) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc x => (let __k_scrut_2 := (x, s); (match __k_scrut_2 with | ((KoreSentence.HookedSortDecl n [] attrs), (KoreSort.App m [])) => (do let __k_if_4 ← (if (n == m) then (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); pure (__k_cmp_3 == (Option.some "BOOL.Bool"))) else pure false); if __k_if_4 then (pure (Option.some ((2 : Int), GK_T405))) else (pure acc)) | ((KoreSentence.HookedSortDecl n [_] attrs), (KoreSort.App m [_])) => (do let __k_if_6 ← (if (n == m) then (do let __k_cmp_5 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); pure (__k_cmp_5 == (Option.some MINT))) else pure false); if __k_if_6 then (do let __k_scrut_7 ← (KayoBody.lift (__kayo_fn_gk_word_count ws ss s)); (match __k_scrut_7 with | (Option.some most) => (pure (Option.some (most, GK_T810))) | Option.none => (pure acc))) else (pure acc)) | _ => (pure acc)))) __k_fi_1) : KayoBody Unit Unit Empty (Option (Int × String))).run (fun _ => .timeout)
def __kayo_fn_gk_join_ids (a : (List String)) (b : (List String)) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure b); let __k_fi_1 ← (pure a); __k_fl_0.foldlM (fun acc x => (do let __k_if_4 ← (do let __k_fl_2 ← (pure acc); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun c y => (if c then pure true else (pure (y == x)))) __k_fi_3); if __k_if_4 then (pure acc) else (pure (acc ++ [x])))) __k_fi_1) : Id (List String))
def __kayo_fn_gk_yields (cx : GkCx) (h : String) (hs : (List KoreSort)) : Outcome Bool :=
  ((KayoBody.lift (__kayo_fn_rf_total (cx).kb h hs)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_builtIn where
  | call_gk_built (cx : GkCx) (p : KorePattern)
inductive kayo_gk_builtOut where
  | ret_gk_built : Bool → kayo_gk_builtOut
abbrev __kayo_req_gk_built {ε : Type} (cx : GkCx) (p : KorePattern) : KayoBody kayo_gk_builtIn kayo_gk_builtOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_built cx p)) fun
    | .ret_gk_built v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_built (cx : GkCx) (p : KorePattern) : KayoBody kayo_gk_builtIn kayo_gk_builtOut Empty Bool :=
  (match p with | (KorePattern.ElemVar _) => (pure true) | (KorePattern.Dv s _) => (pure (__kayo_fn_gk_token_real cx s)) | (KorePattern.App (KoreApp.App h hs xs)) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_gk_yields cx h hs)); if __k_sc_0 then (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc x => (if acc then ((__kayo_req_gk_built cx x)) else pure false)) __k_fi_2) else pure false) | _ => (pure false))
def kayo_gk_built_body : kayo_gk_builtIn → KayoBody kayo_gk_builtIn kayo_gk_builtOut Empty kayo_gk_builtOut
  | .call_gk_built cx p => do let v ← __kayo_body_gk_built cx p; pure (.ret_gk_built v)
def kayo_gk_built_step (r : kayo_gk_builtIn → Outcome kayo_gk_builtOut) (s : kayo_gk_builtIn) := (kayo_gk_built_body s).run r
theorem kayo_gk_built_fuel_mono : FuelMono (runFuel kayo_gk_built_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_built_body)
def __kayo_fn_gk_built_fuel (fuel : Nat) (cx : GkCx) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_built_step fuel (.call_gk_built cx p) with
  | .ret_gk_built v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_built := @__kayo_fn_gk_built_fuel
def __kayo_fn_gk_built (cx : GkCx) (p : KorePattern) : Outcome Bool := __kayo_fn_gk_built_fuel defaultFuel cx p
end
@[expose] section
inductive kayo_gk_lives_byIn where
  | call_gk_lives_by (cx : GkCx) (st : GkSt) (m : KorePattern)
inductive kayo_gk_lives_byOut where
  | ret_gk_lives_by : Bool → kayo_gk_lives_byOut
abbrev __kayo_req_gk_lives_by {ε : Type} (cx : GkCx) (st : GkSt) (m : KorePattern) : KayoBody kayo_gk_lives_byIn kayo_gk_lives_byOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_lives_by cx st m)) fun
    | .ret_gk_lives_by v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_lives_by (cx : GkCx) (st : GkSt) (m : KorePattern) : KayoBody kayo_gk_lives_byIn kayo_gk_lives_byOut Empty Bool :=
  (match m with | (KorePattern.App (KoreApp.App h hs xs)) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_gk_yields cx h hs)); if __k_sc_0 then (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc x => (if acc then (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_gk_built cx x)); if __k_sc_3 then pure true else (pure (__kayo_fn_has_pat (st).live x))) else pure false)) __k_fi_2) else pure false) | (KorePattern.Bottom _) => (pure false) | _ => (KayoBody.lift (__kayo_fn_gk_built cx m)))
def kayo_gk_lives_by_body : kayo_gk_lives_byIn → KayoBody kayo_gk_lives_byIn kayo_gk_lives_byOut Empty kayo_gk_lives_byOut
  | .call_gk_lives_by cx st m => do let v ← __kayo_body_gk_lives_by cx st m; pure (.ret_gk_lives_by v)
def kayo_gk_lives_by_step (r : kayo_gk_lives_byIn → Outcome kayo_gk_lives_byOut) (s : kayo_gk_lives_byIn) := (kayo_gk_lives_by_body s).run r
theorem kayo_gk_lives_by_fuel_mono : FuelMono (runFuel kayo_gk_lives_by_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_lives_by_body)
def __kayo_fn_gk_lives_by_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (m : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_lives_by_step fuel (.call_gk_lives_by cx st m) with
  | .ret_gk_lives_by v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_lives_by := @__kayo_fn_gk_lives_by_fuel
def __kayo_fn_gk_lives_by (cx : GkCx) (st : GkSt) (m : KorePattern) : Outcome Bool := __kayo_fn_gk_lives_by_fuel defaultFuel cx st m
end
def __kayo_fn_gk_members (st : GkSt) (p : KorePattern) : (List KorePattern) :=
  Id.run ((do let __k_fl_0 ← (pure (st).rules); let __k_fi_1 ← (pure [p]); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let l := __k_p1_4; (let r := __k_p2_5; (if (r == p) then (pure (acc ++ [l])) else (pure acc)))))))) __k_fi_1) : Id (List KorePattern))
@[expose] section
inductive kayo_gk_liveIn where
  | call_gk_live (cx : GkCx) (st : GkSt) (p : KorePattern)
inductive kayo_gk_liveOut where
  | ret_gk_live : Bool → kayo_gk_liveOut
abbrev __kayo_req_gk_live {ε : Type} (cx : GkCx) (st : GkSt) (p : KorePattern) : KayoBody kayo_gk_liveIn kayo_gk_liveOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_live cx st p)) fun
    | .ret_gk_live v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_live (cx : GkCx) (st : GkSt) (p : KorePattern) : KayoBody kayo_gk_liveIn kayo_gk_liveOut Empty Bool :=
  (match p with | (KorePattern.Top _) => (pure true) | (KorePattern.ElemVar _) => (pure true) | (KorePattern.Dv s _) => (pure (__kayo_fn_gk_token_real cx s)) | (KorePattern.App _) => (if (__kayo_fn_has_pat (st).live p) then pure true else (do let __k_fl_0 ← (pure (__kayo_fn_gk_members st p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc m => (if acc then pure true else (KayoBody.lift (__kayo_fn_gk_lives_by cx st m)))) __k_fi_1)) | (KorePattern.Or _ xs) => (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_gk_live cx st x)))) __k_fi_3) | (KorePattern.Exists _ _ x) => ((__kayo_req_gk_live cx st x)) | _ => (pure false))
def kayo_gk_live_body : kayo_gk_liveIn → KayoBody kayo_gk_liveIn kayo_gk_liveOut Empty kayo_gk_liveOut
  | .call_gk_live cx st p => do let v ← __kayo_body_gk_live cx st p; pure (.ret_gk_live v)
def kayo_gk_live_step (r : kayo_gk_liveIn → Outcome kayo_gk_liveOut) (s : kayo_gk_liveIn) := (kayo_gk_live_body s).run r
theorem kayo_gk_live_fuel_mono : FuelMono (runFuel kayo_gk_live_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_live_body)
def __kayo_fn_gk_live_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_live_step fuel (.call_gk_live cx st p) with
  | .ret_gk_live v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_live := @__kayo_fn_gk_live_fuel
def __kayo_fn_gk_live (cx : GkCx) (st : GkSt) (p : KorePattern) : Outcome Bool := __kayo_fn_gk_live_fuel defaultFuel cx st p
end
def __kayo_fn_gk_free (cx : GkCx) (h : String) : Bool :=
  Id.run ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_rf_plain_head (cx).kb h) then (pure (((cx).kb).ctor_mode != Option.none)) else pure false); if __k_sc_0 then (pure (KayoSet.contains ((cx).kb).stable h)) else pure false); if __k_sc_1 then (pure (!(KayoSet.contains ((cx).kb).law h))) else pure false); if __k_sc_2 then (pure (!(KayoSet.contains ((cx).kb).family h))) else pure false) : Id Bool)
def __kayo_fn_gk_outsider (cx : GkCx) (g : String) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (!(KayoSet.contains ((cx).kb).family g)) then (pure (KayoSet.contains ((cx).kb).stable g)) else pure false); if __k_sc_0 then (pure (!(KayoSet.contains ((cx).kb).law g))) else pure false) : Id Bool)
def __kayo_fn_gk_member_sep (cx : GkCx) (h : String) (g : String) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_gk_members_apart cx) then (pure (KayoSet.contains ((cx).kb).family h)) else pure false); if __k_sc_0 then (pure (!(KayoSet.contains (cx).covered h))) else pure false); if __k_sc_1 then (pure (__kayo_fn_gk_outsider cx g)) else pure false) : Id Bool)
def __kayo_fn_gk_head_sep (cx : GkCx) (h : String) (hs : (List KoreSort)) (g : String) (gs : (List KoreSort)) : Outcome Bool :=
  ((do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_rf_known_apart ((cx).kb).apart h hs g gs)); if __k_sc_0 then pure true else (do let __k_sc_1 ← (if (__kayo_fn_rf_plain_head (cx).kb h) then (pure (__kayo_fn_rf_plain_head (cx).kb g)) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_rf_separated (cx).kb h hs g gs)) else pure false)); if __k_sc_2 then pure true else (do let __k_sc_4 ← (do let __k_sc_3 ← (if (h == g) then (pure (hs != gs)) else pure false); if __k_sc_3 then (pure (h != "inj")) else pure false); if __k_sc_4 then (pure (__kayo_fn_gk_free cx h)) else pure false)); if __k_sc_5 then pure true else (pure (__kayo_fn_gk_member_sep cx h g))); if __k_sc_6 then pure true else (pure (__kayo_fn_gk_member_sep cx g h))); if __k_sc_7 then pure true else (if (__kayo_fn_gk_on cx GK_T401) then (do let __k_sc_9 ← (do let __k_sc_8 ← (KayoBody.lift (__kayo_fn_gk_cast_heads cx h g gs)); if __k_sc_8 then pure true else (KayoBody.lift (__kayo_fn_gk_cast_heads cx g h hs))); if __k_sc_9 then pure true else (do let __k_sc_10 ← (if (h == "inj") then (pure (g == "inj")) else pure false); if __k_sc_10 then (KayoBody.lift (__kayo_fn_gk_casts_part cx hs gs)) else pure false)) else pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_has_name (xs : (List String)) (x : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc y => (if acc then pure true else (pure (y == x)))) __k_fi_1) : Id Bool)
def __kayo_fn_gk_member_off (cx : GkCx) (x : KorePattern) (y : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (x, y); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App h _ _)), (KorePattern.App (KoreApp.App g gs _))) => (do let __k_sc_2 ← (do let __k_sc_1 ← (if (KayoSet.contains ((cx).kb).family h) then (pure (h != g)) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_gk_uncovered cx x)) else pure false); if __k_sc_2 then (do let __k_sc_5 ← (if (__kayo_fn_gk_outsider cx g) then pure true else (do let __k_sc_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_family_of (cx).kin [h] [h])); pure (__kayo_fn_has_name __k_arg_3 g)); if __k_sc_4 then (KayoBody.lift (__kayo_fn_gk_uncovered cx y)) else pure false)); if __k_sc_5 then pure true else (match gs with | (lo :: [hi]) => (do let __k_sc_6 ← (if (g == "inj") then (pure ((__kayo_fn_plain_result ((cx).th).syms h) == (Option.some hi))) else pure false); if __k_sc_6 then (KayoBody.lift (__kayo_fn_gk_cast_beneath cx lo hi)) else pure false) | _ => (pure false))) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_members_off (cx : GkCx) (x : KorePattern) (y : KorePattern) : Outcome Bool :=
  ((do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_gk_member_off cx x y)); if __k_sc_0 then pure true else (KayoBody.lift (__kayo_fn_gk_member_off cx y x))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_apart_now (cx : GkCx) (x : KorePattern) (y : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (x, y); (match __k_scrut_0 with | ((KorePattern.Dv s _), (KorePattern.Dv t _)) => (do let __k_sc_1 ← (if (s == t) then (pure (__kayo_fn_gk_on cx GK_T405)) else pure false); if __k_sc_1 then (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_same_value (cx).th x y)); pure (__k_cmp_2 == (Option.some false))) else pure false) | ((KorePattern.App (KoreApp.App h hs _)), (KorePattern.App (KoreApp.App g gs _))) => (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_gk_head_sep cx h hs g gs)); if __k_sc_3 then pure true else (if ((cx).kin != ([] : List (String × String))) then (KayoBody.lift (__kayo_fn_gk_members_off cx x y)) else pure false)) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_descends (cx : GkCx) (x : KorePattern) (y : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (x, y); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App h hs _)), (KorePattern.App (KoreApp.App g gs _))) => (do let __k_sc_1 ← (if (h == g) then (pure (hs == gs)) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_gk_one_way cx h hs)) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_zipIn where
  | call_gk_zip (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern))
inductive kayo_gk_zipOut where
  | ret_gk_zip : (List (KorePattern × KorePattern)) → kayo_gk_zipOut
abbrev __kayo_req_gk_zip {ε : Type} (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_gk_zipIn kayo_gk_zipOut ε (List (KorePattern × KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_gk_zip acc ps qs)) fun
    | .ret_gk_zip v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_zip (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_gk_zipIn kayo_gk_zipOut Empty (List (KorePattern × KorePattern)) :=
  (let __k_scrut_0 := (ps, qs); (match __k_scrut_0 with | ((p :: pr), (q :: qr)) => (do let __k_arg_1 ← (if (p == q) then (pure acc) else (pure (acc ++ [(p, q)]))); (__kayo_req_gk_zip __k_arg_1 pr qr)) | _ => (pure acc)))
def kayo_gk_zip_body : kayo_gk_zipIn → KayoBody kayo_gk_zipIn kayo_gk_zipOut Empty kayo_gk_zipOut
  | .call_gk_zip acc ps qs => do let v ← __kayo_body_gk_zip acc ps qs; pure (.ret_gk_zip v)
def kayo_gk_zip_step (r : kayo_gk_zipIn → Outcome kayo_gk_zipOut) (s : kayo_gk_zipIn) := (kayo_gk_zip_body s).run r
theorem kayo_gk_zip_fuel_mono : FuelMono (runFuel kayo_gk_zip_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_zip_body)
def __kayo_fn_gk_zip_fuel (fuel : Nat) (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome (List (KorePattern × KorePattern)) := do
  match ← runFuel kayo_gk_zip_step fuel (.call_gk_zip acc ps qs) with
  | .ret_gk_zip v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_zip := @__kayo_fn_gk_zip_fuel
def __kayo_fn_gk_zip (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome (List (KorePattern × KorePattern)) := __kayo_fn_gk_zip_fuel defaultFuel acc ps qs
end
@[expose] section
inductive kayo_gk_sep_fromIn where
  | call_gk_sep_from (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern)))
inductive kayo_gk_sep_fromOut where
  | ret_gk_sep_from : Bool → kayo_gk_sep_fromOut
abbrev __kayo_req_gk_sep_from {ε : Type} (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern))) : KayoBody kayo_gk_sep_fromIn kayo_gk_sep_fromOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_sep_from cx st depth level seen)) fun
    | .ret_gk_sep_from v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_sep_from (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern))) : KayoBody kayo_gk_sep_fromIn kayo_gk_sep_fromOut Empty Bool :=
  (do let __k_lv_35 ← (do let __k_fl_0 ← (pure level); let __k_fi_1 ← (pure (false, (([] : List (KorePattern × KorePattern)), seen))); __k_fl_0.foldlM (fun __fold_acc_1 __fold_elem_1 => (do let __k_lv_2 ← (pure __fold_acc_1); (let __k_p1_31 := (__k_lv_2).1; let __k_p2_32 := (__k_lv_2).2; (let done := __k_p1_31; (let __k_p1_33 := (__k_p2_32).1; let __k_p2_34 := (__k_p2_32).2; (let out := __k_p1_33; (let been := __k_p2_34; (do let __k_lv_3 ← (pure __fold_elem_1); (let __k_p1_29 := (__k_lv_3).1; let __k_p2_30 := (__k_lv_3).2; (let a := __k_p1_29; (let b := __k_p2_30; (do let __k_if_5 ← (do let __k_sc_4 ← (if done then pure true else (pure (a == b))); if __k_sc_4 then pure true else (pure (KayoSet.contains been (a, b)))); if __k_if_5 then (pure (done, (out, been))) else (do let __k_if_13 ← (do let __k_fl_6 ← (pure (st).neq); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_9 ← (pure __fold_elem); (let __k_p1_11 := (__k_lv_9).1; let __k_p2_12 := (__k_lv_9).2; (let x := __k_p1_11; (let y := __k_p2_12; (do let __k_sc_10 ← (if acc then pure true else (if (x == a) then (pure (y == b)) else pure false)); if __k_sc_10 then pure true else (if (x == b) then (pure (y == a)) else pure false)))))))) __k_fi_7); if __k_if_13 then (pure (true, (out, been))) else (let bs := (__kayo_fn_gk_members st b); (do let __k_lv_26 ← (do let __k_fl_15 ← (pure (__kayo_fn_gk_members st a)); let __k_fi_16 ← (pure (false, out)); __k_fl_15.foldlM (fun acc x => (do let __k_fl_17 ← (pure bs); let __k_fi_18 ← (pure acc); __k_fl_17.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_19 ← (pure __fold_acc); (let __k_p1_24 := (__k_lv_19).1; let __k_p2_25 := (__k_lv_19).2; (let f := __k_p1_24; (let o := __k_p2_25; (let y := __fold_elem; (if f then (pure (f, o)) else (do let __k_if_21 ← (KayoBody.lift (__kayo_fn_gk_apart_now cx x y)); if __k_if_21 then (pure (true, o)) else (do let __k_if_22 ← (if (decide (depth > (0 : Int))) then (KayoBody.lift (__kayo_fn_gk_descends cx x y)) else pure false); if __k_if_22 then (do let __k_t2_23 ← (KayoBody.lift (__kayo_fn_gk_zip o (__kayo_fn_payload x) (__kayo_fn_payload y))); pure (false, __k_t2_23)) else (pure (false, o))))))))))) __k_fi_18)) __k_fi_16); (let __k_p1_27 := (__k_lv_26).1; let __k_p2_28 := (__k_lv_26).2; (let found := __k_p1_27; (let below := __k_p2_28; (pure (found, (below, (KayoSet.insert (KayoSet.insert been (a, b)) (b, a))))))))))))))))))))))) __k_fi_1); (let __k_p1_37 := (__k_lv_35).1; let __k_p2_38 := (__k_lv_35).2; (let hit := __k_p1_37; (let __k_p1_39 := (__k_p2_38).1; let __k_p2_40 := (__k_p2_38).2; (let next := __k_p1_39; (let met := __k_p2_40; (if hit then pure true else (if (next != ([] : List (KorePattern × KorePattern))) then (do let __k_arg_36 ← (KayoLift.kLift (KayoInt.kSub depth (1 : Int))); (__kayo_req_gk_sep_from cx st __k_arg_36 next met)) else pure false))))))))
def kayo_gk_sep_from_body : kayo_gk_sep_fromIn → KayoBody kayo_gk_sep_fromIn kayo_gk_sep_fromOut Empty kayo_gk_sep_fromOut
  | .call_gk_sep_from cx st depth level seen => do let v ← __kayo_body_gk_sep_from cx st depth level seen; pure (.ret_gk_sep_from v)
def kayo_gk_sep_from_step (r : kayo_gk_sep_fromIn → Outcome kayo_gk_sep_fromOut) (s : kayo_gk_sep_fromIn) := (kayo_gk_sep_from_body s).run r
theorem kayo_gk_sep_from_fuel_mono : FuelMono (runFuel kayo_gk_sep_from_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_sep_from_body)
def __kayo_fn_gk_sep_from_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern))) : Outcome Bool := do
  match ← runFuel kayo_gk_sep_from_step fuel (.call_gk_sep_from cx st depth level seen) with
  | .ret_gk_sep_from v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_sep_from := @__kayo_fn_gk_sep_from_fuel
def __kayo_fn_gk_sep_from (cx : GkCx) (st : GkSt) (depth : Int) (level : (List (KorePattern × KorePattern))) (seen : (KayoSet (KorePattern × KorePattern))) : Outcome Bool := __kayo_fn_gk_sep_from_fuel defaultFuel cx st depth level seen
end
def __kayo_fn_gk_sep (cx : GkCx) (st : GkSt) (depth : Int) (a : KorePattern) (b : KorePattern) : Outcome Bool :=
  ((KayoBody.lift (__kayo_fn_gk_sep_from cx st depth [(a, b)] (KayoSet.empty : KayoSet (KorePattern × KorePattern)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_start : GkSt :=
  Id.run ((pure ({ rules := ([] : List (KorePattern × KorePattern)), live := ([] : List KorePattern), neq := ([] : List (KorePattern × KorePattern)), held := ([] : List (KorePattern × KorePattern)), parts := (KayoMap.empty : KayoMap KorePattern (KayoSet KorePattern)), bad := false } : GkSt)) : Id GkSt)
def __kayo_fn_gk_crowded (cx : GkCx) (ss : (List KoreSentence)) : Outcome (List String) :=
  ((let st := (__kayo_fn_gk_start ); (do let __k_lv_6 ← (do let __k_fl_1 ← (pure ss); let __k_fi_2 ← (pure ([] : List (KorePattern × (KoreSort × (Int × String))))); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_scrut_5 ← (match x with | (KoreSentence.SymbolDecl (KoreHead.Head n []) [] r _) => (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_gk_carrier ((cx).th).words ss r)); (match __k_scrut_4 with | (Option.some (most, id)) => (pure (Option.some ((KorePattern.App (KoreApp.App n ([] : List KoreSort) ([] : List KorePattern))), (r, (most, id))))) | Option.none => (pure Option.none))) | _ => (pure Option.none)); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_2); (let cs := __k_lv_6; (do let __k_fl_7 ← (pure (kayoListTake cs (12 : UInt64))); let __k_fi_8 ← (pure ([] : List String)); __k_fl_7.foldlM (fun __fold_acc_1 __fold_elem_1 => (let acc := __fold_acc_1; (do let __k_lv_10 ← (pure __fold_elem_1); (let __k_p1_26 := (__k_lv_10).1; let __k_p2_27 := (__k_lv_10).2; (let __k_p1_28 := (__k_p2_27).1; let __k_p2_29 := (__k_p2_27).2; (let r := __k_p1_28; (let __k_p1_30 := (__k_p2_29).1; let __k_p2_31 := (__k_p2_29).2; (let most := __k_p1_30; (let id := __k_p2_31; (do let __k_lv_25 ← (do let __k_fl_11 ← (pure cs); let __k_fi_12 ← (pure ([] : List KorePattern)); __k_fl_11.foldlM (fun __fold_acc __fold_elem => (let ys := __fold_acc; (do let __k_lv_14 ← (pure __fold_elem); (let __k_p1_19 := (__k_lv_14).1; let __k_p2_20 := (__k_lv_14).2; (let d := __k_p1_19; (let __k_p1_21 := (__k_p2_20).1; let __k_p2_22 := (__k_p2_20).2; (let t := __k_p1_21; (let __k_p1_23 := (__k_p2_22).1; let __k_p2_24 := (__k_p2_22).2; (do let __k_if_18 ← (do let __k_sc_15 ← (if (t == r) then (KayoBody.lift (__kayo_fn_gk_live cx st d)) else pure false); if __k_sc_15 then (do let __k_fl_16 ← (pure ys); let __k_fi_17 ← (pure true); __k_fl_16.foldlM (fun ok y => (if ok then (KayoBody.lift (__kayo_fn_gk_sep cx st (1 : Int) d y)) else pure false)) __k_fi_17) else pure false); if __k_if_18 then (pure (ys ++ [d])) else (pure ys)))))))))) __k_fi_12); (let clique := __k_lv_25; (if (decide ((Int.ofNat (UInt64.ofNat (clique).length).toNat) > most)) then (pure (__kayo_fn_gk_join_ids acc [id])) else (pure acc))))))))))))) __k_fi_8)))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_shallowIn where
  | call_gk_shallow (fuel : Int) (p : KorePattern)
inductive kayo_gk_shallowOut where
  | ret_gk_shallow : Bool → kayo_gk_shallowOut
abbrev __kayo_req_gk_shallow {ε : Type} (fuel : Int) (p : KorePattern) : KayoBody kayo_gk_shallowIn kayo_gk_shallowOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_shallow fuel p)) fun
    | .ret_gk_shallow v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_shallow (fuel : Int) (p : KorePattern) : KayoBody kayo_gk_shallowIn kayo_gk_shallowOut Empty Bool :=
  (if (decide (fuel > (0 : Int))) then (do let __k_fl_0 ← (pure (__kayo_fn_direct_children p)); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); (__kayo_req_gk_shallow __k_arg_2 x)) else pure false)) __k_fi_1) else pure false)
def kayo_gk_shallow_body : kayo_gk_shallowIn → KayoBody kayo_gk_shallowIn kayo_gk_shallowOut Empty kayo_gk_shallowOut
  | .call_gk_shallow fuel p => do let v ← __kayo_body_gk_shallow fuel p; pure (.ret_gk_shallow v)
def kayo_gk_shallow_step (r : kayo_gk_shallowIn → Outcome kayo_gk_shallowOut) (s : kayo_gk_shallowIn) := (kayo_gk_shallow_body s).run r
theorem kayo_gk_shallow_fuel_mono : FuelMono (runFuel kayo_gk_shallow_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_shallow_body)
def __kayo_fn_gk_shallow_fuel (fuel' : Nat) (fuel : Int) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_shallow_step fuel' (.call_gk_shallow fuel p) with
  | .ret_gk_shallow v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_shallow := @__kayo_fn_gk_shallow_fuel
def __kayo_fn_gk_shallow (fuel : Int) (p : KorePattern) : Outcome Bool := __kayo_fn_gk_shallow_fuel defaultFuel fuel p
end
def __kayo_fn_gk_sized (ss : (List KoreSentence)) : Outcome Bool :=
  ((do let __k_lv_9 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ((0 : Int), (0 : Int))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let a := __k_p1_7; (let d := __k_p2_8; (let s := __fold_elem; (match s with | (KoreSentence.Axiom _ _ _) => (do let __k_t1_4 ← (KayoLift.kLift (KayoInt.kAdd a (1 : Int))); pure (__k_t1_4, d)) | (KoreSentence.SymbolDecl _ _ _ _) => (do let __k_t2_5 ← (KayoLift.kLift (KayoInt.kAdd d (1 : Int))); pure (a, __k_t2_5)) | (KoreSentence.HookedSymbolDecl _ _ _ _) => (do let __k_t2_6 ← (KayoLift.kLift (KayoInt.kAdd d (1 : Int))); pure (a, __k_t2_6)) | _ => (pure (a, d))))))))) __k_fi_1); (let __k_p1_15 := (__k_lv_9).1; let __k_p2_16 := (__k_lv_9).2; (let axs := __k_p1_15; (let decls := __k_p2_16; (do let __k_sc_10 ← (if (decide (axs <= GK_AXIOM_CAP)) then (pure (decide (decls <= GK_DECL_CAP))) else pure false); if __k_sc_10 then (do let __k_cmp_14 ← (do let __k_fl_11 ← (pure ss); let __k_fi_12 ← (pure GK_NODE_CAP); __k_fl_11.foldlM (fun n s => (if (decide (n <= (0 : Int))) then (pure n) else (match s with | (KoreSentence.Axiom _ body _) => (do let __k_if_13 ← (KayoBody.lift (__kayo_fn_gk_shallow GK_DEPTH_CAP body)); if __k_if_13 then (KayoBody.lift (__kayo_fn_rf_room n body)) else (pure (0 : Int))) | _ => (pure n)))) __k_fi_12); pure (decide (__k_cmp_14 > (0 : Int)))) else pure false))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_stepsIn where
  | call_gk_steps (s : KoreSort) (p : KorePattern)
inductive kayo_gk_stepsOut where
  | ret_gk_steps : Bool → kayo_gk_stepsOut
abbrev __kayo_req_gk_steps {ε : Type} (s : KoreSort) (p : KorePattern) : KayoBody kayo_gk_stepsIn kayo_gk_stepsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_steps s p)) fun
    | .ret_gk_steps v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_steps (s : KoreSort) (p : KorePattern) : KayoBody kayo_gk_stepsIn kayo_gk_stepsOut Empty Bool :=
  (match p with | (KorePattern.Rewrites t _ _) => (pure (t == s)) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_direct_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_gk_steps s x)))) __k_fi_1))
def kayo_gk_steps_body : kayo_gk_stepsIn → KayoBody kayo_gk_stepsIn kayo_gk_stepsOut Empty kayo_gk_stepsOut
  | .call_gk_steps s p => do let v ← __kayo_body_gk_steps s p; pure (.ret_gk_steps v)
def kayo_gk_steps_step (r : kayo_gk_stepsIn → Outcome kayo_gk_stepsOut) (s : kayo_gk_stepsIn) := (kayo_gk_steps_body s).run r
theorem kayo_gk_steps_fuel_mono : FuelMono (runFuel kayo_gk_steps_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_steps_body)
def __kayo_fn_gk_steps_fuel (fuel : Nat) (s : KoreSort) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_steps_step fuel (.call_gk_steps s p) with
  | .ret_gk_steps v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_steps := @__kayo_fn_gk_steps_fuel
def __kayo_fn_gk_steps (s : KoreSort) (p : KorePattern) : Outcome Bool := __kayo_fn_gk_steps_fuel defaultFuel s p
end
def __kayo_fn_gk_stuck_next (cx : GkCx) (ss : (List KoreSentence)) : Outcome (List String) :=
  ((do let __k_if_10 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Implies _ a (KorePattern.Next s _)) attrs) => (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_3 ← (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_2)); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_has_vars a)); pure (!__k_nb_4)) else pure false); if __k_sc_5 then (KayoBody.lift (__kayo_fn_gk_live cx (__kayo_fn_gk_start ) a)) else pure false); if __k_sc_6 then (do let __k_fl_7 ← (pure ss); let __k_fi_8 ← (pure true); __k_fl_7.foldlM (fun ok y => (if ok then (match y with | (KoreSentence.Axiom _ body _) => (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_gk_steps s body)); pure (!__k_nb_9)) | _ => (pure true)) else pure false)) __k_fi_8) else pure false) | _ => (pure false)))) __k_fi_1); if __k_if_10 then (pure [GK_T02, GK_T421]) else (pure ([] : List String))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_gk_erratum (units : (KayoSet String)) (body : KorePattern) : Bool :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_apart_heads body); (match __k_scrut_0 with | (Option.some (f, (_, (g, _)))) => (if (KayoSet.contains units f) then pure true else (pure (KayoSet.contains units g))) | Option.none => (let __k_scrut_1 := (__kayo_fn_injective_app body); (match __k_scrut_1 with | (Option.some (f, _)) => (pure (KayoSet.contains units f)) | Option.none => (pure false))))) : Id Bool)
def __kayo_fn_gk_unit_heads (ss : (List KoreSentence)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc x => (match x with | (KoreSentence.SymbolDecl (KoreHead.Head c _) _ _ attrs) => (if (__kayo_fn_has_attr attrs "unit") then (pure (KayoSet.insert acc c)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id (KayoSet String))
def __kayo_fn_gk_theory (ss : (List KoreSentence)) : (List KoreSentence) :=
  Id.run ((let units := (__kayo_fn_gk_unit_heads ss); (if (units == (KayoSet.empty : KayoSet String)) then (pure ss) else (do let __k_fl_1 ← (pure ss); let __k_fi_2 ← (pure ([] : List KoreSentence)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_if_4 ← (match s with | (KoreSentence.Axiom _ body _) => (pure (!(__kayo_fn_gk_erratum units body))) | _ => (pure true)); if __k_if_4 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_2))) : Id (List KoreSentence))
def __kayo_fn_gk_bare_split (cx : GkCx) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (cx).laws); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc w => (if acc then pure true else (let __k_scrut_2 := (w).body; (match __k_scrut_2 with | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f _ _)) _) => (do let __k_sc_3 ← (if ((w).source == "") then (pure (!(KayoSet.contains ((cx).kb).fmark f))) else pure false); if __k_sc_3 then (pure (!(KayoSet.contains ((cx).kb).ctor_mark f))) else pure false) | _ => (pure false))))) __k_fi_1) : Id Bool)
def __kayo_fn_gk_open_choice (th : Theory) (ss : (List KoreSentence)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_sc_3 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_rf_asserted body attrs)); if __k_sc_2 then (pure ((__kayo_fn_gk_eqn_head (th).funcs body) != Option.none)) else pure false); if __k_sc_3 then (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_gk_prio th body attrs)); (match __k_scrut_4 with | (Prio.Unknown why) => (pure (why != "")) | (Prio.Known _) => (pure false))) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_construct (ids : (List String)) : (List String) :=
  Id.run ((do let __k_if_1 ← (do let __k_sc_0 ← (if (ids == [GK_T35]) then pure true else (pure (ids == [GK_T413]))); if __k_sc_0 then pure true else (pure (ids == [GK_T465]))); if __k_if_1 then (pure ids) else (pure (ids ++ [GK_T836]))) : Id (List String))
def __kayo_fn_gk_entries : (List String) :=
  [GK_T407, GK_T493, GK_T396, GK_T465, GK_T399, GK_T401, GK_T405, GK_T406, GK_T100, GK_T34, GK_T35, GK_T413]
def __kayo_fn_gk_moot (cx : GkCx) (id : String) : Bool :=
  Id.run ((do let __k_if_1 ← (do let __k_sc_0 ← (if (id == GK_T406) then pure true else (pure (id == GK_T100))); if __k_sc_0 then pure true else (pure (id == GK_T35))); if __k_if_1 then (do let __k_nb_4 ← (do let __k_fl_2 ← (pure (cx).laws); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc w => (if acc then pure true else (pure ((w).source == id)))) __k_fi_3); pure (!__k_nb_4)) else (if (id == GK_T34) then (pure ((cx).small == ([] : List KoreSort))) else (if (id == GK_T407) then (if (!(cx).closed) then pure true else (pure (((cx).kb).family == (KayoSet.empty : KayoSet String)))) else (if (id == GK_T396) then (pure (((cx).kb).stable == (KayoSet.empty : KayoSet String))) else (if (id == GK_T493) then (if (!((cx).kb).inj_on) then pure true else (pure (((cx).kb).ainj == (KayoSet.empty : KayoSet String)))) else (pure false)))))) : Id Bool)
def __kayo_fn_gk_bottom_of (cx : GkCx) (p : KorePattern) : Outcome KorePattern :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_gk_sort_of cx p)); (match __k_scrut_0 with | (Option.some s) => (pure (KorePattern.Bottom s)) | Option.none => (pure (KorePattern.Bottom (KoreSort.App "" ([] : List KoreSort)))))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_gk_lookup (st : GkSt) (p : KorePattern) : KorePattern :=
  Id.run ((do let __k_fl_0 ← (pure (st).rules); let __k_fi_1 ← (pure p); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let l := __k_p1_4; (let r := __k_p2_5; (if (l == p) then (pure r) else (pure acc)))))))) __k_fi_1) : Id KorePattern)
def __kayo_fn_gk_strict (cx : GkCx) (f : String) (ss : (List KoreSort)) : Outcome Bool :=
  ((do let __k_sc_0 ← (if (f != "inj") then pure true else (pure (__kayo_fn_gk_on cx GK_T413))); if __k_sc_0 then pure true else (KayoBody.lift (__kayo_fn_linked_cast (cx).th f ss))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_token (p : KorePattern) : Outcome Bool :=
  ((match p with | (KorePattern.ElemVar _) => (pure false) | (KorePattern.Bottom _) => (pure false) | _ => (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_0))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_apply (cx : GkCx) (st : GkSt) (f : String) (ss : (List KoreSort)) (xs : (List KorePattern)) : Outcome KorePattern :=
  ((let q := (KorePattern.App (KoreApp.App f ss xs)); (do let __k_if_3 ← (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else (pure (__kayo_fn_is_bottom x)))) __k_fi_2); if __k_if_3 then (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_gk_strict cx f ss)); if __k_if_4 then (KayoBody.lift (__kayo_fn_gk_bottom_of cx q)) else (pure q)) else (let seen := (__kayo_fn_gk_lookup st q); (if (seen != q) then (pure seen) else (let __k_scrut_6 := (__kayo_fn_hook_of (cx).th f); (match __k_scrut_6 with | (Option.some key) => (do let __k_if_9 ← (do let __k_fl_7 ← (pure xs); let __k_fi_8 ← (pure true); __k_fl_7.foldlM (fun acc x => (if acc then (KayoBody.lift (__kayo_fn_gk_token x)) else pure false)) __k_fi_8); if __k_if_9 then (do let __k_scrut_10 ← (KayoBody.lift (__kayo_fn_hk_hooked_value (cx).th key f ss xs)); (match __k_scrut_10 with | (HkHv.Val v) => (pure v) | (HkHv.NoVal ) => (KayoBody.lift (__kayo_fn_gk_bottom_of cx q)) | (HkHv.Unknown ) => (pure q))) else (pure q)) | Option.none => (pure q))))))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_gk_compare (cx : GkCx) (st : GkSt) (r : KoreSort) (a : KorePattern) (b : KorePattern) (whole : KorePattern) : Outcome KorePattern :=
  ((do let __k_if_0 ← (if (a == b) then pure true else (if (__kayo_fn_is_bottom a) then (pure (__kayo_fn_is_bottom b)) else pure false)); if __k_if_0 then (pure (KorePattern.Top r)) else (do let __k_if_2 ← (do let __k_sc_1 ← (if (__kayo_fn_is_bottom a) then (KayoBody.lift (__kayo_fn_gk_live cx st b)) else pure false); if __k_sc_1 then pure true else (if (__kayo_fn_is_bottom b) then (KayoBody.lift (__kayo_fn_gk_live cx st a)) else pure false)); if __k_if_2 then (pure (KorePattern.Bottom r)) else (do let __k_if_6 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (if (__kayo_fn_gk_termlike a) then (pure (__kayo_fn_gk_termlike b)) else pure false); if __k_sc_3 then (KayoBody.lift (__kayo_fn_gk_sep cx st (3 : Int) a b)) else pure false); if __k_sc_4 then (do let __k_sc_5 ← (KayoBody.lift (__kayo_fn_gk_live cx st a)); if __k_sc_5 then pure true else (KayoBody.lift (__kayo_fn_gk_live cx st b))) else pure false); if __k_if_6 then (pure (KorePattern.Bottom r)) else (pure whole)))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_gk_deny (s : KoreSort) (x : KorePattern) : KorePattern :=
  (match x with | (KorePattern.Top _) => (KorePattern.Bottom s) | (KorePattern.Bottom _) => (KorePattern.Top s) | (KorePattern.Not _ y) => y | _ => (KorePattern.Not s x))
def __kayo_fn_gk_join (s : KoreSort) (raw : (List KorePattern)) : KorePattern :=
  Id.run ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure raw); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (if (!(__kayo_fn_is_bottom x)) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); (let xs := __k_lv_3; (do let __k_if_6 ← (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun acc x => (if acc then pure true else (pure (__kayo_fn_is_top_m12refute_hooks x)))) __k_fi_5); if __k_if_6 then (pure (KorePattern.Top s)) else (match xs with | [] => (pure (KorePattern.Bottom s)) | [x] => (pure x) | _ => (pure (KorePattern.Or s xs)))))) : Id KorePattern)
def __kayo_fn_gk_tokens_part (cx : GkCx) (x : KorePattern) (y : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (x, y); (match __k_scrut_0 with | ((KorePattern.Dv s _), (KorePattern.Dv t _)) => (if (s == t) then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_same_value (cx).th x y)); pure (__k_cmp_1 == (Option.some false))) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_meet (cx : GkCx) (st : GkSt) (s : KoreSort) (raw : (List KorePattern)) : Outcome KorePattern :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure raw); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc x => (match x with | (KorePattern.Top _) => (pure acc) | (KorePattern.And _ ys) => (do let __k_fl_2 ← (pure ys); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun a y => (pure (__kayo_fn_gk_add a y))) __k_fi_3) | _ => (pure (__kayo_fn_gk_add acc x)))) __k_fi_1); (let xs := __k_lv_4; (do let __k_if_12 ← (do let __k_fl_5 ← (pure xs); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc x => (do let __k_sc_7 ← (if acc then pure true else (pure (__kayo_fn_is_bottom x))); if __k_sc_7 then pure true else (do let __k_fl_8 ← (pure xs); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun c y => (if c then pure true else (do let __k_sc_10 ← (if (__kayo_fn_gk_termlike x) then (pure (__kayo_fn_gk_termlike y)) else pure false); if __k_sc_10 then (do let __k_sc_11 ← (KayoBody.lift (__kayo_fn_gk_tokens_part cx x y)); if __k_sc_11 then pure true else (KayoBody.lift (__kayo_fn_gk_sep cx st (3 : Int) x y))) else pure false))) __k_fi_9))) __k_fi_6); if __k_if_12 then (pure (KorePattern.Bottom s)) else (match xs with | [] => (pure (KorePattern.Top s)) | [x] => (pure x) | _ => (pure (KorePattern.And s xs)))))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_gk_fresh (g : KorePattern) : KorePattern :=
  Id.run ((match g with | (KorePattern.App (KoreApp.App h hs xs)) => (do let __k_lv_6 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (([] : List KorePattern), (0 : Int))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_4 := (__k_lv_2).1; let __k_p2_5 := (__k_lv_2).2; (let acc := __k_p1_4; (let i := __k_p2_5; (let x := __fold_elem; (match x with | (KorePattern.ElemVar (KoreElemVar.ElemVar _ s)) => (pure ((acc ++ [(__kayo_fn_gk_rigid i s)]), ((i : Int) + (1 : Int)))) | _ => (pure ((acc ++ [x]), ((i : Int) + (1 : Int))))))))))) __k_fi_1); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let ys := __k_p1_7; (pure (KorePattern.App (KoreApp.App h hs ys)))))) | _ => (pure g)) : Id KorePattern)
def __kayo_checked_gk_fresh (g : KorePattern) : KayoRes KorePattern :=
  (match g with | (KorePattern.App (KoreApp.App h hs xs)) => (do let __k_lv_8 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (([] : List KorePattern), (0 : Int))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_6 := (__k_lv_2).1; let __k_p2_7 := (__k_lv_2).2; (let acc := __k_p1_6; (let i := __k_p2_7; (let x := __fold_elem; (match x with | (KorePattern.ElemVar (KoreElemVar.ElemVar _ s)) => (do let __k_t2_4 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); pure ((acc ++ [(__kayo_fn_gk_rigid i s)]), __k_t2_4)) | _ => (do let __k_t2_5 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); pure ((acc ++ [x]), __k_t2_5))))))))) __k_fi_1); (let __k_p1_9 := (__k_lv_8).1; let __k_p2_10 := (__k_lv_8).2; (let ys := __k_p1_9; (pure (KorePattern.App (KoreApp.App h hs ys)))))) | _ => (pure g))
def __kayo_fn_gk_cases (cx : GkCx) (s : KoreSort) : Outcome (Option (List KorePattern)) :=
  ((do let __k_fl_0 ← (pure (cx).covers); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc c => (match acc with | (Option.some _) => (pure acc) | Option.none => (do let __k_if_5 ← (if ((c).sort == s) then (do let __k_fl_2 ← (pure (c).gens); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun ok g => (do let __k_sc_4 ← (if ok then (KayoBody.lift (__kayo_fn_gk_single cx g)) else pure false); if __k_sc_4 then (KayoBody.lift (__kayo_fn_gk_spread_args g)) else pure false)) __k_fi_3) else pure false); if __k_if_5 then (do let __k_arg_10 ← (do let __k_fl_6 ← (pure (c).gens); let __k_fi_7 ← (pure ([] : List KorePattern)); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let g := __fold_el_1; (do let __k_e_9 ← (KayoLift.kLift (__kayo_checked_gk_fresh g)); pure (__fold_acc_0 ++ [__k_e_9])))) __k_fi_7); pure (Option.some __k_arg_10)) else (pure Option.none)))) __k_fi_1) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_predicateIn where
  | call_gk_predicate (p : KorePattern)
inductive kayo_gk_predicateOut where
  | ret_gk_predicate : Bool → kayo_gk_predicateOut
abbrev __kayo_req_gk_predicate {ε : Type} (p : KorePattern) : KayoBody kayo_gk_predicateIn kayo_gk_predicateOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_predicate p)) fun
    | .ret_gk_predicate v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_predicate (p : KorePattern) : KayoBody kayo_gk_predicateIn kayo_gk_predicateOut Empty Bool :=
  (match p with | (KorePattern.Top _) => (pure true) | (KorePattern.Bottom _) => (pure true) | (KorePattern.Equals _ _ _ _) => (pure true) | (KorePattern.In _ _ _ _) => (pure true) | (KorePattern.Ceil _ _ _) => (pure true) | (KorePattern.Floor _ _ _) => (pure true) | (KorePattern.Not _ x) => ((__kayo_req_gk_predicate x)) | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_gk_predicate x)) else pure false)) __k_fi_1) | (KorePattern.Or _ xs) => (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then ((__kayo_req_gk_predicate x)) else pure false)) __k_fi_3) | (KorePattern.Implies _ x y) => (do let __k_sc_4 ← ((__kayo_req_gk_predicate x)); if __k_sc_4 then ((__kayo_req_gk_predicate y)) else pure false) | (KorePattern.Exists _ _ x) => ((__kayo_req_gk_predicate x)) | (KorePattern.Forall _ _ x) => ((__kayo_req_gk_predicate x)) | _ => (pure false))
def kayo_gk_predicate_body : kayo_gk_predicateIn → KayoBody kayo_gk_predicateIn kayo_gk_predicateOut Empty kayo_gk_predicateOut
  | .call_gk_predicate p => do let v ← __kayo_body_gk_predicate p; pure (.ret_gk_predicate v)
def kayo_gk_predicate_step (r : kayo_gk_predicateIn → Outcome kayo_gk_predicateOut) (s : kayo_gk_predicateIn) := (kayo_gk_predicate_body s).run r
theorem kayo_gk_predicate_fuel_mono : FuelMono (runFuel kayo_gk_predicate_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_predicate_body)
def __kayo_fn_gk_predicate_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_predicate_step fuel (.call_gk_predicate p) with
  | .ret_gk_predicate v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_predicate := @__kayo_fn_gk_predicate_fuel
def __kayo_fn_gk_predicate (p : KorePattern) : Outcome Bool := __kayo_fn_gk_predicate_fuel defaultFuel p
end
def __kayo_fn_gk_within (cx : GkCx) (st : GkSt) (r : KoreSort) (a : KorePattern) (b : KorePattern) (whole : KorePattern) : Outcome KorePattern :=
  ((do let __k_if_0 ← (if (__kayo_fn_is_bottom a) then pure true else (pure (__kayo_fn_is_bottom b))); if __k_if_0 then (pure (KorePattern.Bottom r)) else (do let __k_if_1 ← (if (a == b) then (KayoBody.lift (__kayo_fn_gk_live cx st a)) else pure false); if __k_if_1 then (pure (KorePattern.Top r)) else (do let __k_if_8 ← (do let __k_fl_2 ← (pure (st).held); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let w := __k_p1_6; (let t := __k_p2_7; (if acc then pure true else (if (w == a) then (pure (t == b)) else pure false)))))))) __k_fi_3); if __k_if_8 then (pure (KorePattern.Top r)) else (do let __k_if_10 ← (do let __k_sc_9 ← (if (__kayo_fn_gk_termlike a) then (pure (__kayo_fn_gk_termlike b)) else pure false); if __k_sc_9 then (KayoBody.lift (__kayo_fn_gk_sep cx st (3 : Int) a b)) else pure false); if __k_if_10 then (pure (KorePattern.Bottom r)) else (pure whole))))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_normIn where
  | call_gk_norm (cx : GkCx) (st : GkSt) (p : KorePattern)
  | call_gk_some (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern)
inductive kayo_gk_normOut where
  | ret_gk_norm : KorePattern → kayo_gk_normOut
  | ret_gk_some : KorePattern → kayo_gk_normOut
abbrev __kayo_req_gk_norm {ε : Type} (cx : GkCx) (st : GkSt) (p : KorePattern) : KayoBody kayo_gk_normIn kayo_gk_normOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_gk_norm cx st p)) fun
    | .ret_gk_norm v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_gk_some {ε : Type} (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) : KayoBody kayo_gk_normIn kayo_gk_normOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_gk_some cx st s v raw body)) fun
    | .ret_gk_some v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_norm (cx : GkCx) (st : GkSt) (p : KorePattern) : KayoBody kayo_gk_normIn kayo_gk_normOut Empty KorePattern :=
  (match p with | (KorePattern.App (KoreApp.App f ss xs)) => (do let __k_arg_4 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_gk_norm cx st x)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); KayoBody.lift (__kayo_fn_gk_apply cx st f ss __k_arg_4)) | (KorePattern.Dv _ _) => (pure (__kayo_fn_gk_lookup st p)) | (KorePattern.ElemVar _) => (pure (__kayo_fn_gk_lookup st p)) | (KorePattern.And s xs) => (do let __k_arg_9 ← (do let __k_fl_5 ← (pure xs); let __k_fi_6 ← (pure ([] : List KorePattern)); __k_fl_5.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_8 ← ((__kayo_req_gk_norm cx st x)); pure (__fold_acc_2 ++ [__k_e_8])))) __k_fi_6); KayoBody.lift (__kayo_fn_gk_meet cx st s __k_arg_9)) | (KorePattern.Or s xs) => (do let __k_arg_14 ← (do let __k_fl_10 ← (pure xs); let __k_fi_11 ← (pure ([] : List KorePattern)); __k_fl_10.foldlM (fun __fold_acc_4 __fold_el_5 => (let x := __fold_el_5; (do let __k_e_13 ← ((__kayo_req_gk_norm cx st x)); pure (__fold_acc_4 ++ [__k_e_13])))) __k_fi_11); pure (__kayo_fn_gk_join s __k_arg_14)) | (KorePattern.Next s x) => (do let __k_lv_15 ← ((__kayo_req_gk_norm cx st x)); (let y := __k_lv_15; (if (__kayo_fn_is_bottom y) then (pure (KorePattern.Bottom s)) else (pure (KorePattern.Next s y))))) | (KorePattern.Not s x) => (do let __k_arg_16 ← ((__kayo_req_gk_norm cx st x)); pure (__kayo_fn_gk_deny s __k_arg_16)) | (KorePattern.Implies s x y) => (do let __k_arg_17 ← ((__kayo_req_gk_norm cx st x)); let __k_arg_18 ← ((__kayo_req_gk_norm cx st y)); pure (__kayo_fn_gk_imply s __k_arg_17 __k_arg_18)) | (KorePattern.Equals s r a b) => (do let __k_lv_19 ← ((__kayo_req_gk_norm cx st a)); (let x := __k_lv_19; (do let __k_lv_20 ← ((__kayo_req_gk_norm cx st b)); (let y := __k_lv_20; (KayoBody.lift (__kayo_fn_gk_compare cx st r x y (KorePattern.Equals s r x y))))))) | (KorePattern.In s r a b) => (do let __k_lv_21 ← ((__kayo_req_gk_norm cx st a)); (let x := __k_lv_21; (do let __k_lv_22 ← ((__kayo_req_gk_norm cx st b)); (let y := __k_lv_22; (KayoBody.lift (__kayo_fn_gk_within cx st r x y (KorePattern.In s r x y))))))) | (KorePattern.Ceil s r a) => (do let __k_lv_23 ← ((__kayo_req_gk_norm cx st a)); (let x := __k_lv_23; (if (__kayo_fn_is_bottom x) then (pure (KorePattern.Bottom r)) else (do let __k_if_24 ← (KayoBody.lift (__kayo_fn_gk_live cx st x)); if __k_if_24 then (pure (KorePattern.Top r)) else (pure (KorePattern.Ceil s r x)))))) | (KorePattern.Exists s v x) => (do let __k_arg_25 ← ((__kayo_req_gk_norm cx st x)); (__kayo_req_gk_some cx st s v x __k_arg_25)) | _ => (pure p))
def __kayo_body_gk_some (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) : KayoBody kayo_gk_normIn kayo_gk_normOut Empty KorePattern :=
  (match body with | (KorePattern.Bottom _) => (pure (KorePattern.Bottom s)) | (KorePattern.Top _) => (pure (KorePattern.Top s)) | _ => (match v with | (KoreElemVar.ElemVar n t) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_gk_cases cx t)); (match __k_scrut_0 with | (Option.some cs) => (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_gk_predicate body)); if __k_if_1 then (do let __k_lv_9 ← (do let __k_fl_2 ← (pure cs); let __k_fi_3 ← (pure ([] : List KorePattern)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let c := __fold_el_1; (do let __k_e_8 ← (do let __k_arg_7 ← (do let __k_arg_6 ← (do let __k_k_5 ← (KayoBody.lift (__kayo_fn_var_key n t)); pure (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) __k_k_5 c)); KayoBody.lift (__kayo_fn_replace_vars __k_arg_6 raw)); (__kayo_req_gk_norm cx st __k_arg_7)); pure (__fold_acc_0 ++ [__k_e_8])))) __k_fi_3); (let parts := __k_lv_9; (let __k_scrut_10 := (__kayo_fn_gk_join s parts); (match __k_scrut_10 with | (KorePattern.Bottom _) => (pure (KorePattern.Bottom s)) | (KorePattern.Top _) => (pure (KorePattern.Top s)) | _ => (pure (KorePattern.Exists s v body)))))) else (pure (KorePattern.Exists s v body))) | Option.none => (pure (KorePattern.Exists s v body))))))
def kayo_gk_norm_body : kayo_gk_normIn → KayoBody kayo_gk_normIn kayo_gk_normOut Empty kayo_gk_normOut
  | .call_gk_norm cx st p => do let v ← __kayo_body_gk_norm cx st p; pure (.ret_gk_norm v)
  | .call_gk_some cx st s v raw body => do let v ← __kayo_body_gk_some cx st s v raw body; pure (.ret_gk_some v)
def kayo_gk_norm_step (r : kayo_gk_normIn → Outcome kayo_gk_normOut) (s : kayo_gk_normIn) := (kayo_gk_norm_body s).run r
theorem kayo_gk_norm_fuel_mono : FuelMono (runFuel kayo_gk_norm_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_norm_body)
theorem kayo_gk_norm_step_eq (__r : kayo_gk_normIn → Outcome kayo_gk_normOut) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    kayo_gk_norm_step __r (.call_gk_norm cx st p) =
      KayoProg.run (do let v ← __kayo_body_gk_norm cx st p; pure (.ret_gk_norm v)) __r := rfl
abbrev kayo_gk_someIn := kayo_gk_normIn
abbrev kayo_gk_someOut := kayo_gk_normOut
abbrev kayo_gk_some_step := kayo_gk_norm_step
theorem kayo_gk_some_fuel_mono : FuelMono (runFuel kayo_gk_some_step) := kayo_gk_norm_fuel_mono
theorem kayo_gk_some_step_eq (__r : kayo_gk_normIn → Outcome kayo_gk_normOut) (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) :
    kayo_gk_some_step __r (.call_gk_some cx st s v raw body) =
      KayoProg.run (do let v ← __kayo_body_gk_some cx st s v raw body; pure (.ret_gk_some v)) __r := rfl
def __kayo_fn_gk_norm_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_gk_norm_step fuel (.call_gk_norm cx st p) with
  | .ret_gk_norm v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_norm := @__kayo_fn_gk_norm_fuel
def __kayo_fn_gk_norm (cx : GkCx) (st : GkSt) (p : KorePattern) : Outcome KorePattern := __kayo_fn_gk_norm_fuel defaultFuel cx st p
def __kayo_fn_gk_some_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_gk_norm_step fuel (.call_gk_some cx st s v raw body) with
  | .ret_gk_some v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_some := @__kayo_fn_gk_some_fuel
def __kayo_fn_gk_some (cx : GkCx) (st : GkSt) (s : KoreSort) (v : KoreElemVar) (raw : KorePattern) (body : KorePattern) : Outcome KorePattern := __kayo_fn_gk_some_fuel defaultFuel cx st s v raw body
end
def __kayo_fn_gk_missed_args (cx : GkCx) (st : GkSt) (gs : (List KorePattern)) (xs : (List KorePattern)) : Outcome Bool :=
  ((do let __k_lv_22 ← (do let __k_fl_0 ← (pure gs); let __k_fi_1 ← (pure (false, ([] : List KorePattern))); __k_fl_0.foldlM (fun __fold_acc_1 __fold_elem_1 => (do let __k_lv_2 ← (pure __fold_acc_1); (let __k_p1_20 := (__k_lv_2).1; let __k_p2_21 := (__k_lv_2).2; (let bad := __k_p1_20; (let seen := __k_p2_21; (let g := __fold_elem_1; (let x := (kayoListGetOr xs (UInt64.ofNat (seen).length) g); (do let __k_lv_18 ← (do let __k_if_5 ← (KayoBody.lift (__kayo_fn_has_vars g)); if __k_if_5 then (do let __k_lv_14 ← (do let __k_fl_6 ← (pure seen); let __k_fi_7 ← (pure (false, (0 : Int))); __k_fl_6.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_8 ← (pure __fold_acc); (let __k_p1_12 := (__k_lv_8).1; let __k_p2_13 := (__k_lv_8).2; (let b := __k_p1_12; (let i := __k_p2_13; (let h := __fold_elem; (do let __k_t1_10 ← (if b then pure true else (if (h == g) then (KayoBody.lift (__kayo_fn_gk_sep cx st (3 : Int) (kayoListGetOr xs (UInt64.ofInt i) g) x)) else pure false)); let __k_t2_11 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); pure (__k_t1_10, __k_t2_11)))))))) __k_fi_7); (let __k_p1_15 := (__k_lv_14).1; let __k_p2_16 := (__k_lv_14).2; (let found := __k_p1_15; (pure found)))) else (do let __k_arg_17 ← (KayoBody.lift (__kayo_fn_gk_norm cx st g)); KayoBody.lift (__kayo_fn_gk_sep cx st (3 : Int) __k_arg_17 x))); (let clash := __k_lv_18; (do let __k_t1_19 ← (if bad then pure true else (pure clash)); pure (__k_t1_19, (seen ++ [g])))))))))))) __k_fi_1); (let __k_p1_23 := (__k_lv_22).1; let __k_p2_24 := (__k_lv_22).2; (let hit := __k_p1_23; (pure hit)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_missed (cx : GkCx) (st : GkSt) (t : KorePattern) (g : KorePattern) : Outcome Bool :=
  ((do let __k_if_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_has_vars g)); pure (!__k_nb_0)); if __k_if_1 then (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_gk_norm cx st g)); KayoBody.lift (__kayo_fn_gk_sep cx st (3 : Int) t __k_arg_2)) else (do let __k_fl_3 ← (pure (__kayo_fn_gk_members st t)); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc m => (if acc then pure true else (let __k_scrut_5 := (m, g); (match __k_scrut_5 with | ((KorePattern.App (KoreApp.App h hs xs)), (KorePattern.App (KoreApp.App k ks gs))) => (do let __k_sc_7 ← (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_gk_head_sep cx h hs k ks)); if __k_sc_6 then pure true else (if ((cx).kin != ([] : List (String × String))) then (KayoBody.lift (__kayo_fn_gk_members_off cx m g)) else pure false)); if __k_sc_7 then pure true else (do let __k_sc_9 ← (do let __k_sc_8 ← (if (h == k) then (pure (hs == ks)) else pure false); if __k_sc_8 then (KayoBody.lift (__kayo_fn_gk_one_way cx h hs)) else pure false); if __k_sc_9 then (KayoBody.lift (__kayo_fn_gk_missed_args cx st gs xs)) else pure false)) | _ => (pure false))))) __k_fi_4)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_one (cx : GkCx) (st : GkSt) (p : KorePattern) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (__kayo_fn_gk_members st p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc m => (if acc then pure true else (KayoBody.lift (__kayo_fn_gk_single cx m)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_terms (cx : GkCx) (st : GkSt) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure ((cx).seeds ++ (st).live)); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc t => (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_gk_norm cx st t)); pure (__kayo_fn_gk_add acc __k_arg_2))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_gk_branches (cx : GkCx) (st : GkSt) : Outcome (List (KorePattern × (List KorePattern))) :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_gk_terms cx st)); let __k_fi_1 ← (pure ([] : List (KorePattern × (List KorePattern)))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_scrut_28 ← (do let __k_if_7 ← (do let __k_sc_5 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_has_vars x)); if __k_sc_3 then pure true else (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_gk_live cx st x)); pure (!__k_nb_4))); if __k_sc_5 then pure true else (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_gk_one cx st x)); pure (!__k_nb_6))); if __k_if_7 then (pure Option.none) else (do let __k_fl_8 ← (pure (cx).covers); let __k_fi_9 ← (pure Option.none); __k_fl_8.foldlM (fun acc c => (match acc with | (Option.some _) => (pure acc) | Option.none => (do let __k_if_20 ← (do let __k_sc_12 ← (do let __k_sc_11 ← (do let __k_cmp_10 ← (KayoBody.lift (__kayo_fn_gk_sort_of cx x)); pure ((Option.some (c).sort) != __k_cmp_10)); if __k_sc_11 then pure true else (pure (decide ((UInt64.ofNat ((c).gens).length) > (3 : UInt64))))); if __k_sc_12 then pure true else (do let __k_nb_19 ← (do let __k_fl_13 ← (pure (c).gens); let __k_fi_14 ← (pure true); __k_fl_13.foldlM (fun ok g => (do let __k_sc_17 ← (do let __k_sc_16 ← (if ok then (do let __k_nb_15 ← (KayoBody.lift (__kayo_fn_has_vars g)); pure (!__k_nb_15)) else pure false); if __k_sc_16 then (KayoBody.lift (__kayo_fn_gk_single cx g)) else pure false); if __k_sc_17 then (do let __k_cmp_18 ← (KayoBody.lift (__kayo_fn_gk_norm cx st g)); pure (__k_cmp_18 != x)) else pure false)) __k_fi_14); pure (!__k_nb_19))); if __k_if_20 then (pure Option.none) else (do let __k_arg_27 ← (do let __k_t2_26 ← (do let __k_fl_21 ← (pure (c).gens); let __k_fi_22 ← (pure ([] : List KorePattern)); __k_fl_21.foldlM (fun __fold_acc_2 __fold_el_3 => (let g := __fold_el_3; (do let __k_if_25 ← (do let __k_nb_24 ← (KayoBody.lift (__kayo_fn_gk_missed cx st x g)); pure (!__k_nb_24)); if __k_if_25 then (pure (__fold_acc_2 ++ [__fold_el_3])) else (pure __fold_acc_2)))) __k_fi_22); pure (x, __k_t2_26)); pure (Option.some __k_arg_27))))) __k_fi_9)); (match __k_scrut_28 with | (Option.some __fm_val_4) => (pure (__fold_acc_0 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : KayoBody Unit Unit Empty (List (KorePattern × (List KorePattern)))).run (fun _ => .timeout)
def __kayo_fn_gk_fail (st : GkSt) : GkSt :=
  Id.run ((pure ({ st with bad := true } : GkSt)) : Id GkSt)
def __kayo_fn_gk_weight (p : KorePattern) : Outcome Int :=
  ((match p with | (KorePattern.Bottom _) => (pure (0 : Int)) | (KorePattern.Dv _ _) => (pure (1 : Int)) | (KorePattern.App _) => (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_pat_nodes p)); KayoLift.kLift (KayoInt.kAdd (1 : Int) __k_b_0)) | _ => (pure (2 : Int))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_gk_heavier (a : KorePattern) (b : KorePattern) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_gk_weight a)); (let x := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_gk_weight b)); (let y := __k_lv_1; (if (decide (x > y)) then pure true else (if (x == y) then (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_pat_cmp a b)); pure (decide (__k_cmp_2 > (0 : Int)))) else pure false)))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_partsIn where
  | call_gk_parts (acc : (KayoSet KorePattern)) (p : KorePattern)
inductive kayo_gk_partsOut where
  | ret_gk_parts : (KayoSet KorePattern) → kayo_gk_partsOut
abbrev __kayo_req_gk_parts {ε : Type} (acc : (KayoSet KorePattern)) (p : KorePattern) : KayoBody kayo_gk_partsIn kayo_gk_partsOut ε (KayoSet KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_gk_parts acc p)) fun
    | .ret_gk_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_parts (acc : (KayoSet KorePattern)) (p : KorePattern) : KayoBody kayo_gk_partsIn kayo_gk_partsOut Empty (KayoSet KorePattern) :=
  (do let __k_fl_0 ← (pure (__kayo_fn_direct_children p)); let __k_fi_1 ← (pure (KayoSet.insert acc p)); __k_fl_0.foldlM (fun a c => ((__kayo_req_gk_parts a c))) __k_fi_1)
def kayo_gk_parts_body : kayo_gk_partsIn → KayoBody kayo_gk_partsIn kayo_gk_partsOut Empty kayo_gk_partsOut
  | .call_gk_parts acc p => do let v ← __kayo_body_gk_parts acc p; pure (.ret_gk_parts v)
def kayo_gk_parts_step (r : kayo_gk_partsIn → Outcome kayo_gk_partsOut) (s : kayo_gk_partsIn) := (kayo_gk_parts_body s).run r
theorem kayo_gk_parts_fuel_mono : FuelMono (runFuel kayo_gk_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_parts_body)
def __kayo_fn_gk_parts_fuel (fuel : Nat) (acc : (KayoSet KorePattern)) (p : KorePattern) : Outcome (KayoSet KorePattern) := do
  match ← runFuel kayo_gk_parts_step fuel (.call_gk_parts acc p) with
  | .ret_gk_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_parts := @__kayo_fn_gk_parts_fuel
def __kayo_fn_gk_parts (acc : (KayoSet KorePattern)) (p : KorePattern) : Outcome (KayoSet KorePattern) := __kayo_fn_gk_parts_fuel defaultFuel acc p
end
def __kayo_fn_gk_settle (cx : GkCx) (st : GkSt) : Outcome GkSt :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure (st).live); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc x => (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_gk_norm cx st x)); pure (__kayo_fn_gk_add acc __k_arg_2))) __k_fi_1); (let live := __k_lv_3; (do let __k_lv_12 ← (do let __k_fl_4 ← (pure (st).neq); let __k_fi_5 ← (pure ([] : List (KorePattern × KorePattern))); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_6 ← (pure __fold_el_1); (let __k_p1_10 := (__k_lv_6).1; let __k_p2_11 := (__k_lv_6).2; (let a := __k_p1_10; (let b := __k_p2_11; (do let __k_e_9 ← (do let __k_t1_7 ← (KayoBody.lift (__kayo_fn_gk_norm cx st a)); let __k_t2_8 ← (KayoBody.lift (__kayo_fn_gk_norm cx st b)); pure (__k_t1_7, __k_t2_8)); pure (__fold_acc_0 ++ [__k_e_9]))))))) __k_fi_5); (let neq := __k_lv_12; (do let __k_lv_21 ← (do let __k_fl_13 ← (pure (st).held); let __k_fi_14 ← (pure ([] : List (KorePattern × KorePattern))); __k_fl_13.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_15 ← (pure __fold_el_3); (let __k_p1_19 := (__k_lv_15).1; let __k_p2_20 := (__k_lv_15).2; (let a := __k_p1_19; (let b := __k_p2_20; (do let __k_e_18 ← (do let __k_t1_16 ← (KayoBody.lift (__kayo_fn_gk_norm cx st a)); let __k_t2_17 ← (KayoBody.lift (__kayo_fn_gk_norm cx st b)); pure (__k_t1_16, __k_t2_17)); pure (__fold_acc_2 ++ [__k_e_18]))))))) __k_fi_14); (let held := __k_lv_21; (let next := ({ st with live := live, neq := neq, held := held } : GkSt); (do let __k_if_32 ← (do let __k_sc_25 ← (do let __k_fl_23 ← (pure live); let __k_fi_24 ← (pure false); __k_fl_23.foldlM (fun acc x => (if acc then pure true else (pure (__kayo_fn_is_bottom x)))) __k_fi_24); if __k_sc_25 then pure true else (do let __k_fl_26 ← (pure neq); let __k_fi_27 ← (pure false); __k_fl_26.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_29 ← (pure __fold_elem); (let __k_p1_30 := (__k_lv_29).1; let __k_p2_31 := (__k_lv_29).2; (let a := __k_p1_30; (let b := __k_p2_31; (if acc then pure true else (if (a == b) then (KayoBody.lift (__kayo_fn_gk_live cx next a)) else pure false)))))))) __k_fi_27)); if __k_if_32 then (pure (__kayo_fn_gk_fail next)) else (pure next))))))))) : KayoBody Unit Unit Empty GkSt).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_mergeIn where
  | call_gk_merge (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern)
inductive kayo_gk_mergeOut where
  | ret_gk_merge : GkSt → kayo_gk_mergeOut
abbrev __kayo_req_gk_merge {ε : Type} (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern) : KayoBody kayo_gk_mergeIn kayo_gk_mergeOut ε GkSt :=
  KayoBody.bind (KayoBody.request (.call_gk_merge cx st fuel a b)) fun
    | .ret_gk_merge v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_merge (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern) : KayoBody kayo_gk_mergeIn kayo_gk_mergeOut Empty GkSt :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_gk_norm cx st a)); (let x := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_gk_norm cx st b)); (let y := __k_lv_1; (do let __k_if_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (st).bad then pure true else (pure (decide (fuel <= (0 : Int))))); if __k_sc_2 then pure true else (pure (x == y))); if __k_sc_3 then pure true else (if (__kayo_fn_is_bottom x) then (pure (__kayo_fn_is_bottom y)) else pure false)); if __k_sc_4 then pure true else (pure (!(__kayo_fn_gk_termlike x)))); if __k_sc_5 then pure true else (pure (!(__kayo_fn_gk_termlike y)))); if __k_if_6 then (pure st) else (do let __k_if_11 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (if (__kayo_fn_is_bottom x) then (KayoBody.lift (__kayo_fn_gk_live cx st y)) else pure false); if __k_sc_7 then pure true else (if (__kayo_fn_is_bottom y) then (KayoBody.lift (__kayo_fn_gk_live cx st x)) else pure false)); if __k_sc_8 then pure true else (do let __k_sc_9 ← (KayoBody.lift (__kayo_fn_gk_sep cx st (3 : Int) x y)); if __k_sc_9 then (do let __k_sc_10 ← (KayoBody.lift (__kayo_fn_gk_live cx st x)); if __k_sc_10 then pure true else (KayoBody.lift (__kayo_fn_gk_live cx st y))) else pure false)); if __k_if_11 then (pure (__kayo_fn_gk_fail st)) else (do let __k_lv_13 ← (do let __k_if_12 ← (KayoBody.lift (__kayo_fn_gk_heavier x y)); if __k_if_12 then (pure (x, y)) else (pure (y, x))); (let __k_p1_44 := (__k_lv_13).1; let __k_p2_45 := (__k_lv_13).2; (let big := __k_p1_44; (let low := __k_p2_45; (do let __k_lv_22 ← (do let __k_fl_14 ← (pure (st).rules); let __k_fi_15 ← (pure (([] : List (KorePattern × KorePattern)), ([] : List (KorePattern × KorePattern)))); __k_fl_14.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_16 ← (pure __fold_acc); (let __k_p1_20 := (__k_lv_16).1; let __k_p2_21 := (__k_lv_16).2; (let ks := __k_p1_20; (let ms := __k_p2_21; (do let __k_lv_17 ← (pure __fold_elem); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let l := __k_p1_18; (let r := __k_p2_19; (if (KayoSet.contains (KayoMap.getOr (st).parts l (KayoSet.empty : KayoSet KorePattern)) big) then (pure (ks, (ms ++ [(l, r)]))) else (pure ((ks ++ [(l, r)]), ms)))))))))))) __k_fi_15); (let __k_p1_42 := (__k_lv_22).1; let __k_p2_43 := (__k_lv_22).2; (let kept := __k_p1_42; (let moved := __k_p2_43; (do let __k_lv_33 ← (do let __k_sf_32 ← (do let __k_m_29 ← (do let __k_fl_23 ← (pure moved); let __k_fi_24 ← (pure (st).parts); __k_fl_23.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_26 ← (pure __fold_elem); (let __k_p1_27 := (__k_lv_26).1; let __k_p2_28 := (__k_lv_26).2; (let l := __k_p1_27; (pure (KayoMap.remove acc l))))))) __k_fi_24); let __k_v_31 ← (do let __k_arg_30 ← (KayoBody.lift (__kayo_fn_gk_parts (KayoSet.empty : KayoSet KorePattern) big)); KayoBody.lift (__kayo_fn_gk_parts __k_arg_30 low)); pure (KayoMap.insert __k_m_29 big __k_v_31)); pure ({ st with rules := (kept ++ [(big, low)]), parts := __k_sf_32 } : GkSt)); (let base := __k_lv_33; (do let __k_arg_41 ← (do let __k_fl_34 ← (pure moved); let __k_fi_35 ← (pure base); __k_fl_34.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_37 ← (pure __fold_elem); (let __k_p1_39 := (__k_lv_37).1; let __k_p2_40 := (__k_lv_37).2; (let l := __k_p1_39; (let r := __k_p2_40; (do let __k_arg_38 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); (__kayo_req_gk_merge cx acc __k_arg_38 l r)))))))) __k_fi_35); KayoBody.lift (__kayo_fn_gk_settle cx __k_arg_41))))))))))))))))))
def kayo_gk_merge_body : kayo_gk_mergeIn → KayoBody kayo_gk_mergeIn kayo_gk_mergeOut Empty kayo_gk_mergeOut
  | .call_gk_merge cx st fuel a b => do let v ← __kayo_body_gk_merge cx st fuel a b; pure (.ret_gk_merge v)
def kayo_gk_merge_step (r : kayo_gk_mergeIn → Outcome kayo_gk_mergeOut) (s : kayo_gk_mergeIn) := (kayo_gk_merge_body s).run r
theorem kayo_gk_merge_fuel_mono : FuelMono (runFuel kayo_gk_merge_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_merge_body)
def __kayo_fn_gk_merge_fuel (fuel' : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern) : Outcome GkSt := do
  match ← runFuel kayo_gk_merge_step fuel' (.call_gk_merge cx st fuel a b) with
  | .ret_gk_merge v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_merge := @__kayo_fn_gk_merge_fuel
def __kayo_fn_gk_merge (cx : GkCx) (st : GkSt) (fuel : Int) (a : KorePattern) (b : KorePattern) : Outcome GkSt := __kayo_fn_gk_merge_fuel defaultFuel cx st fuel a b
end
@[expose] section
inductive kayo_gk_enlivenIn where
  | call_gk_enliven (cx : GkCx) (st : GkSt) (p : KorePattern)
inductive kayo_gk_enlivenOut where
  | ret_gk_enliven : GkSt → kayo_gk_enlivenOut
abbrev __kayo_req_gk_enliven {ε : Type} (cx : GkCx) (st : GkSt) (p : KorePattern) : KayoBody kayo_gk_enlivenIn kayo_gk_enlivenOut ε GkSt :=
  KayoBody.bind (KayoBody.request (.call_gk_enliven cx st p)) fun
    | .ret_gk_enliven v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_enliven (cx : GkCx) (st : GkSt) (p : KorePattern) : KayoBody kayo_gk_enlivenIn kayo_gk_enlivenOut Empty GkSt :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_gk_norm cx st p)); (let x := __k_lv_0; (if (__kayo_fn_is_bottom x) then (pure (__kayo_fn_gk_fail st)) else (if (__kayo_fn_has_pat (st).live x) then (pure st) else (match x with | (KorePattern.App (KoreApp.App f ss xs)) => (do let __k_fl_1 ← (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_gk_strict cx f ss)); if __k_if_3 then (pure xs) else (pure ([] : List KorePattern))); let __k_fi_2 ← (pure ({ st with live := ((st).live ++ [x]) } : GkSt)); __k_fl_1.foldlM (fun acc y => ((__kayo_req_gk_enliven cx acc y))) __k_fi_2) | _ => (pure st))))))
def kayo_gk_enliven_body : kayo_gk_enlivenIn → KayoBody kayo_gk_enlivenIn kayo_gk_enlivenOut Empty kayo_gk_enlivenOut
  | .call_gk_enliven cx st p => do let v ← __kayo_body_gk_enliven cx st p; pure (.ret_gk_enliven v)
def kayo_gk_enliven_step (r : kayo_gk_enlivenIn → Outcome kayo_gk_enlivenOut) (s : kayo_gk_enlivenIn) := (kayo_gk_enliven_body s).run r
theorem kayo_gk_enliven_fuel_mono : FuelMono (runFuel kayo_gk_enliven_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_enliven_body)
def __kayo_fn_gk_enliven_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) : Outcome GkSt := do
  match ← runFuel kayo_gk_enliven_step fuel (.call_gk_enliven cx st p) with
  | .ret_gk_enliven v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_enliven := @__kayo_fn_gk_enliven_fuel
def __kayo_fn_gk_enliven (cx : GkCx) (st : GkSt) (p : KorePattern) : Outcome GkSt := __kayo_fn_gk_enliven_fuel defaultFuel cx st p
end
@[expose] section
inductive kayo_gk_partialIn where
  | call_gk_partial (cx : GkCx) (st : GkSt) (q : KorePattern)
inductive kayo_gk_partialOut where
  | ret_gk_partial : Bool → kayo_gk_partialOut
abbrev __kayo_req_gk_partial {ε : Type} (cx : GkCx) (st : GkSt) (q : KorePattern) : KayoBody kayo_gk_partialIn kayo_gk_partialOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gk_partial cx st q)) fun
    | .ret_gk_partial v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_partial (cx : GkCx) (st : GkSt) (q : KorePattern) : KayoBody kayo_gk_partialIn kayo_gk_partialOut Empty Bool :=
  (match q with | (KorePattern.Bottom _) => (pure true) | (KorePattern.Not _ x) => (KayoBody.lift (__kayo_fn_gk_live cx st x)) | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_gk_partial cx st x)))) __k_fi_1) | (KorePattern.Implies _ x y) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_gk_live cx st x)); if __k_sc_2 then (if (__kayo_fn_is_bottom y) then pure true else (do let __k_sc_3 ← (if (__kayo_fn_gk_termlike x) then (pure (__kayo_fn_gk_termlike y)) else pure false); if __k_sc_3 then (KayoBody.lift (__kayo_fn_gk_sep cx st (3 : Int) x y)) else pure false)) else pure false) | _ => (pure false))
def kayo_gk_partial_body : kayo_gk_partialIn → KayoBody kayo_gk_partialIn kayo_gk_partialOut Empty kayo_gk_partialOut
  | .call_gk_partial cx st q => do let v ← __kayo_body_gk_partial cx st q; pure (.ret_gk_partial v)
def kayo_gk_partial_step (r : kayo_gk_partialIn → Outcome kayo_gk_partialOut) (s : kayo_gk_partialIn) := (kayo_gk_partial_body s).run r
theorem kayo_gk_partial_fuel_mono : FuelMono (runFuel kayo_gk_partial_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_partial_body)
def __kayo_fn_gk_partial_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_gk_partial_step fuel (.call_gk_partial cx st q) with
  | .ret_gk_partial v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_partial := @__kayo_fn_gk_partial_fuel
def __kayo_fn_gk_partial (cx : GkCx) (st : GkSt) (q : KorePattern) : Outcome Bool := __kayo_fn_gk_partial_fuel defaultFuel cx st q
end
def __kayo_fn_gk_unequal (cx : GkCx) (st : GkSt) (a : KorePattern) (b : KorePattern) : Outcome GkSt :=
  ((if (a == b) then (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_gk_live cx st a)); if __k_if_0 then (pure (__kayo_fn_gk_fail st)) else (pure st)) else (do let __k_if_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_fl_1 ← (pure (st).neq); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let x := __k_p1_5; (let y := __k_p2_6; (if acc then pure true else (if (x == a) then (pure (y == b)) else pure false)))))))) __k_fi_2); if __k_sc_7 then pure true else (pure (!(__kayo_fn_gk_termlike a)))); if __k_sc_8 then pure true else (pure (!(__kayo_fn_gk_termlike b)))); if __k_if_9 then (pure st) else (pure ({ st with neq := ((st).neq ++ [(a, b)]) } : GkSt)))) : KayoBody Unit Unit Empty GkSt).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_assertIn where
  | call_gk_assert (cx : GkCx) (st : GkSt) (p : KorePattern)
  | call_gk_refuse (cx : GkCx) (st : GkSt) (x : KorePattern)
  | call_gk_take (cx : GkCx) (st : GkSt) (q : KorePattern)
inductive kayo_gk_assertOut where
  | ret_gk_assert : GkSt → kayo_gk_assertOut
  | ret_gk_refuse : GkSt → kayo_gk_assertOut
  | ret_gk_take : GkSt → kayo_gk_assertOut
abbrev __kayo_req_gk_assert {ε : Type} (cx : GkCx) (st : GkSt) (p : KorePattern) : KayoBody kayo_gk_assertIn kayo_gk_assertOut ε GkSt :=
  KayoBody.bind (KayoBody.request (.call_gk_assert cx st p)) fun
    | .ret_gk_assert v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_gk_refuse {ε : Type} (cx : GkCx) (st : GkSt) (x : KorePattern) : KayoBody kayo_gk_assertIn kayo_gk_assertOut ε GkSt :=
  KayoBody.bind (KayoBody.request (.call_gk_refuse cx st x)) fun
    | .ret_gk_refuse v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_gk_take {ε : Type} (cx : GkCx) (st : GkSt) (q : KorePattern) : KayoBody kayo_gk_assertIn kayo_gk_assertOut ε GkSt :=
  KayoBody.bind (KayoBody.request (.call_gk_take cx st q)) fun
    | .ret_gk_take v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_assert (cx : GkCx) (st : GkSt) (p : KorePattern) : KayoBody kayo_gk_assertIn kayo_gk_assertOut Empty GkSt :=
  (if (st).bad then (pure st) else (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_gk_norm cx st p)); (__kayo_req_gk_take cx st __k_arg_0)))
def __kayo_body_gk_refuse (cx : GkCx) (st : GkSt) (x : KorePattern) : KayoBody kayo_gk_assertIn kayo_gk_assertOut Empty GkSt :=
  (match x with | (KorePattern.And _ (a :: [b])) => (do let __k_if_0 ← (if (__kayo_fn_gk_termlike a) then (pure (__kayo_fn_gk_termlike b)) else pure false); if __k_if_0 then (KayoBody.lift (__kayo_fn_gk_unequal cx st a b)) else (pure st)) | (KorePattern.Or s xs) => (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure st); __k_fl_1.foldlM (fun acc y => ((__kayo_req_gk_assert cx acc (KorePattern.Not s y)))) __k_fi_2) | (KorePattern.Equals _ _ a b) => (do let __k_if_4 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_gk_one cx st a)); if __k_sc_3 then (KayoBody.lift (__kayo_fn_gk_one cx st b)) else pure false); if __k_if_4 then (KayoBody.lift (__kayo_fn_gk_unequal cx st a b)) else (pure st)) | (KorePattern.In _ _ a b) => (KayoBody.lift (__kayo_fn_gk_unequal cx st a b)) | (KorePattern.App _) => (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_gk_bottom_of cx x)); KayoBody.lift (__kayo_fn_gk_merge cx st (40 : Int) x __k_arg_5)) | _ => (pure st))
def __kayo_body_gk_take (cx : GkCx) (st : GkSt) (q : KorePattern) : KayoBody kayo_gk_assertIn kayo_gk_assertOut Empty GkSt :=
  (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_gk_partial cx st q)); if __k_if_0 then (pure (__kayo_fn_gk_fail st)) else (match q with | (KorePattern.And _ xs) => (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure st); __k_fl_1.foldlM (fun acc x => ((__kayo_req_gk_assert cx acc x))) __k_fi_2) | (KorePattern.Equals _ _ a b) => (KayoBody.lift (__kayo_fn_gk_merge cx st (40 : Int) a b)) | (KorePattern.In _ _ a b) => (do let __k_if_4 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_gk_one cx st a)); if __k_sc_3 then (KayoBody.lift (__kayo_fn_gk_one cx st b)) else pure false); if __k_if_4 then (KayoBody.lift (__kayo_fn_gk_merge cx st (40 : Int) a b)) else (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_gk_enliven cx st a)); KayoBody.lift (__kayo_fn_gk_enliven cx __k_arg_5 b))) | (KorePattern.Ceil _ _ x) => (KayoBody.lift (__kayo_fn_gk_enliven cx st x)) | (KorePattern.Forall _ _ _) => (pure st) | (KorePattern.Not _ x) => ((__kayo_req_gk_refuse cx st x)) | _ => (pure st)))
def kayo_gk_assert_body : kayo_gk_assertIn → KayoBody kayo_gk_assertIn kayo_gk_assertOut Empty kayo_gk_assertOut
  | .call_gk_assert cx st p => do let v ← __kayo_body_gk_assert cx st p; pure (.ret_gk_assert v)
  | .call_gk_refuse cx st x => do let v ← __kayo_body_gk_refuse cx st x; pure (.ret_gk_refuse v)
  | .call_gk_take cx st q => do let v ← __kayo_body_gk_take cx st q; pure (.ret_gk_take v)
def kayo_gk_assert_step (r : kayo_gk_assertIn → Outcome kayo_gk_assertOut) (s : kayo_gk_assertIn) := (kayo_gk_assert_body s).run r
theorem kayo_gk_assert_fuel_mono : FuelMono (runFuel kayo_gk_assert_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_assert_body)
theorem kayo_gk_assert_step_eq (__r : kayo_gk_assertIn → Outcome kayo_gk_assertOut) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    kayo_gk_assert_step __r (.call_gk_assert cx st p) =
      KayoProg.run (do let v ← __kayo_body_gk_assert cx st p; pure (.ret_gk_assert v)) __r := rfl
abbrev kayo_gk_refuseIn := kayo_gk_assertIn
abbrev kayo_gk_refuseOut := kayo_gk_assertOut
abbrev kayo_gk_refuse_step := kayo_gk_assert_step
theorem kayo_gk_refuse_fuel_mono : FuelMono (runFuel kayo_gk_refuse_step) := kayo_gk_assert_fuel_mono
theorem kayo_gk_refuse_step_eq (__r : kayo_gk_assertIn → Outcome kayo_gk_assertOut) (cx : GkCx) (st : GkSt) (x : KorePattern) :
    kayo_gk_refuse_step __r (.call_gk_refuse cx st x) =
      KayoProg.run (do let v ← __kayo_body_gk_refuse cx st x; pure (.ret_gk_refuse v)) __r := rfl
abbrev kayo_gk_takeIn := kayo_gk_assertIn
abbrev kayo_gk_takeOut := kayo_gk_assertOut
abbrev kayo_gk_take_step := kayo_gk_assert_step
theorem kayo_gk_take_fuel_mono : FuelMono (runFuel kayo_gk_take_step) := kayo_gk_assert_fuel_mono
theorem kayo_gk_take_step_eq (__r : kayo_gk_assertIn → Outcome kayo_gk_assertOut) (cx : GkCx) (st : GkSt) (q : KorePattern) :
    kayo_gk_take_step __r (.call_gk_take cx st q) =
      KayoProg.run (do let v ← __kayo_body_gk_take cx st q; pure (.ret_gk_take v)) __r := rfl
def __kayo_fn_gk_assert_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) : Outcome GkSt := do
  match ← runFuel kayo_gk_assert_step fuel (.call_gk_assert cx st p) with
  | .ret_gk_assert v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_assert := @__kayo_fn_gk_assert_fuel
def __kayo_fn_gk_assert (cx : GkCx) (st : GkSt) (p : KorePattern) : Outcome GkSt := __kayo_fn_gk_assert_fuel defaultFuel cx st p
def __kayo_fn_gk_refuse_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (x : KorePattern) : Outcome GkSt := do
  match ← runFuel kayo_gk_assert_step fuel (.call_gk_refuse cx st x) with
  | .ret_gk_refuse v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_refuse := @__kayo_fn_gk_refuse_fuel
def __kayo_fn_gk_refuse (cx : GkCx) (st : GkSt) (x : KorePattern) : Outcome GkSt := __kayo_fn_gk_refuse_fuel defaultFuel cx st x
def __kayo_fn_gk_take_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (q : KorePattern) : Outcome GkSt := do
  match ← runFuel kayo_gk_assert_step fuel (.call_gk_take cx st q) with
  | .ret_gk_take v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_take := @__kayo_fn_gk_take_fuel
def __kayo_fn_gk_take (cx : GkCx) (st : GkSt) (q : KorePattern) : Outcome GkSt := __kayo_fn_gk_take_fuel defaultFuel cx st q
end
def __kayo_fn_gk_filled (cx : GkCx) (st : GkSt) : Outcome (List (KorePattern × KoreSort)) :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_gk_terms cx st)); let __k_fi_1 ← (pure ([] : List (KorePattern × KoreSort))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_scrut_6 ← (do let __k_if_4 ← (if (__kayo_fn_is_bottom t) then pure true else (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_gk_live cx st t)); pure (!__k_nb_3))); if __k_if_4 then (pure Option.none) else (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_gk_sort_of cx t)); (match __k_scrut_5 with | (Option.some s) => (pure (Option.some (t, s))) | Option.none => (pure Option.none)))); (match __k_scrut_6 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : KayoBody Unit Unit Empty (List (KorePattern × KoreSort))).run (fun _ => .timeout)
def __kayo_fn_gk_choices (points : (List (KorePattern × KoreSort))) (vs : (List (String × KoreSort))) (wide : UInt64) : Outcome (List (KayoMap String KorePattern)) :=
  ((do let __k_fl_0 ← (pure vs); let __k_fi_1 ← (pure [(KayoMap.empty : KayoMap String KorePattern)]); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_20 := (__k_lv_3).1; let __k_p2_21 := (__k_lv_3).2; (let n := __k_p1_20; (let s := __k_p2_21; (do let __k_lv_11 ← (do let __k_l_10 ← (do let __k_fl_4 ← (pure points); let __k_fi_5 ← (pure ([] : List KorePattern)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_6 ← (pure __fold_el_1); (let __k_p1_8 := (__k_lv_6).1; let __k_p2_9 := (__k_lv_6).2; (let t := __k_p1_8; (let r := __k_p2_9; (do let __k_scrut_7 ← (if (r == s) then (pure (Option.some t)) else (pure Option.none)); (match __k_scrut_7 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0)))))))) __k_fi_5); pure (kayoListTake __k_l_10 wide)); (let fits := __k_lv_11; (do let __k_if_13 ← (do let __k_cmp_12 ← (KayoLift.kLift (KayoInt.kMul (Int.ofNat (UInt64.ofNat (acc).length).toNat) (Int.ofNat (UInt64.ofNat (fits).length).toNat))); pure (decide (__k_cmp_12 > GK_LAW_CAP))); if __k_if_13 then (pure ([] : List (KayoMap String KorePattern))) else (do let __k_fl_14 ← (pure acc); let __k_fi_15 ← (pure ([] : List (KayoMap String KorePattern))); __k_fl_14.foldlM (fun out m => (do let __k_fl_16 ← (pure fits); let __k_fi_17 ← (pure out); __k_fl_16.foldlM (fun o t => (do let __k_e_19 ← (do let __k_k_18 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert m __k_k_18 t)); pure (o ++ [__k_e_19]))) __k_fi_17)) __k_fi_15)))))))))) __k_fi_1) : KayoBody Unit Unit Empty (List (KayoMap String KorePattern))).run (fun _ => .timeout)
def __kayo_fn_gk_instances (points : (List (KorePattern × KoreSort))) (vs : (List (String × KoreSort))) : Outcome (List (KayoMap String KorePattern)) :=
  ((if (vs == ([] : List (String × KoreSort))) then (pure [(KayoMap.empty : KayoMap String KorePattern)]) else (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_gk_choices points vs (UInt64.ofInt GK_POOL_CAP))); (match __k_scrut_0 with | [] => (KayoBody.lift (__kayo_fn_gk_choices points vs (4 : UInt64))) | found => (pure found)))) : KayoBody Unit Unit Empty (List (KayoMap String KorePattern))).run (fun _ => .timeout)
def __kayo_fn_gk_void_call (cx : GkCx) (st : GkSt) (p : KorePattern) : Outcome Bool :=
  ((match p with | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f ss xs)) _) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_gk_strict cx f ss)); if __k_sc_0 then (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_gk_norm cx st x)); pure (__kayo_fn_is_bottom __k_arg_3)))) __k_fi_2) else pure false) | (KorePattern.Implies _ _ (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f ss xs)) _)) => (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_gk_strict cx f ss)); if __k_sc_4 then (do let __k_fl_5 ← (pure xs); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc x => (if acc then pure true else (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_gk_norm cx st x)); pure (__kayo_fn_is_bottom __k_arg_7)))) __k_fi_6) else pure false) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_apply_laws (cx : GkCx) (st : GkSt) (points : (List (KorePattern × KoreSort))) : Outcome GkSt :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_gk_filled cx st)); (let filled := __k_lv_0; (do let __k_fl_1 ← (pure (cx).laws); let __k_fi_2 ← (pure st); __k_fl_1.foldlM (fun acc w => (do let __k_if_3 ← (if (acc).bad then pure true else (if ((w).source != "") then (pure (!(__kayo_fn_gk_on cx (w).source))) else pure false)); if __k_if_3 then (pure acc) else (do let __k_fl_4 ← (do let __k_arg_6 ← (if (w).spread then (pure filled) else (pure points)); KayoBody.lift (__kayo_fn_gk_instances __k_arg_6 (w).vars)); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun a m => (if (a).bad then (pure a) else (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_replace_vars m (w).body)); (let q := __k_lv_7; (do let __k_if_8 ← (if (w).least then pure true else (KayoBody.lift (__kayo_fn_gk_void_call cx a q))); if __k_if_8 then (KayoBody.lift (__kayo_fn_gk_assert cx a q)) else (pure a)))))) __k_fi_5))) __k_fi_2))) : KayoBody Unit Unit Empty GkSt).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_match_argsIn where
  | call_gk_match_args (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern))
inductive kayo_gk_match_argsOut where
  | ret_gk_match_args : GkSt → kayo_gk_match_argsOut
abbrev __kayo_req_gk_match_args {ε : Type} (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_gk_match_argsIn kayo_gk_match_argsOut ε GkSt :=
  KayoBody.bind (KayoBody.request (.call_gk_match_args cx st fuel xs ys)) fun
    | .ret_gk_match_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_match_args (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_gk_match_argsIn kayo_gk_match_argsOut Empty GkSt :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ((x :: xr), (y :: yr)) => (do let __k_arg_3 ← (do let __k_if_2 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_gk_one cx st x)); if __k_sc_1 then (KayoBody.lift (__kayo_fn_gk_one cx st y)) else pure false); if __k_if_2 then (KayoBody.lift (__kayo_fn_gk_merge cx st fuel x y)) else (pure st)); (__kayo_req_gk_match_args cx __k_arg_3 fuel xr yr)) | _ => (pure st)))
def kayo_gk_match_args_body : kayo_gk_match_argsIn → KayoBody kayo_gk_match_argsIn kayo_gk_match_argsOut Empty kayo_gk_match_argsOut
  | .call_gk_match_args cx st fuel xs ys => do let v ← __kayo_body_gk_match_args cx st fuel xs ys; pure (.ret_gk_match_args v)
def kayo_gk_match_args_step (r : kayo_gk_match_argsIn → Outcome kayo_gk_match_argsOut) (s : kayo_gk_match_argsIn) := (kayo_gk_match_args_body s).run r
theorem kayo_gk_match_args_fuel_mono : FuelMono (runFuel kayo_gk_match_args_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_match_args_body)
def __kayo_fn_gk_match_args_fuel (fuel' : Nat) (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome GkSt := do
  match ← runFuel kayo_gk_match_args_step fuel' (.call_gk_match_args cx st fuel xs ys) with
  | .ret_gk_match_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_match_args := @__kayo_fn_gk_match_args_fuel
def __kayo_fn_gk_match_args (cx : GkCx) (st : GkSt) (fuel : Int) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome GkSt := __kayo_fn_gk_match_args_fuel defaultFuel cx st fuel xs ys
end
@[expose] section
inductive kayo_gk_group_pairsIn where
  | call_gk_group_pairs (cx : GkCx) (st : GkSt) (xs : (List KorePattern))
inductive kayo_gk_group_pairsOut where
  | ret_gk_group_pairs : GkSt → kayo_gk_group_pairsOut
abbrev __kayo_req_gk_group_pairs {ε : Type} (cx : GkCx) (st : GkSt) (xs : (List KorePattern)) : KayoBody kayo_gk_group_pairsIn kayo_gk_group_pairsOut ε GkSt :=
  KayoBody.bind (KayoBody.request (.call_gk_group_pairs cx st xs)) fun
    | .ret_gk_group_pairs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_group_pairs (cx : GkCx) (st : GkSt) (xs : (List KorePattern)) : KayoBody kayo_gk_group_pairsIn kayo_gk_group_pairsOut Empty GkSt :=
  (match xs with | (x :: rest) => (do let __k_arg_4 ← (do let __k_fl_0 ← (pure rest); let __k_fi_1 ← (pure st); __k_fl_0.foldlM (fun b y => (if (b).bad then (pure b) else (do let __k_if_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_gk_zip ([] : List (KorePattern × KorePattern)) (__kayo_fn_payload x) (__kayo_fn_payload y))); KayoBody.lift (__kayo_fn_gk_sep_from cx b (2 : Int) __k_arg_2 (KayoSet.empty : KayoSet (KorePattern × KorePattern)))); if __k_if_3 then (pure (__kayo_fn_gk_fail b)) else (KayoBody.lift (__kayo_fn_gk_match_args cx b (40 : Int) (__kayo_fn_payload x) (__kayo_fn_payload y)))))) __k_fi_1); (__kayo_req_gk_group_pairs cx __k_arg_4 rest)) | _ => (pure st))
def kayo_gk_group_pairs_body : kayo_gk_group_pairsIn → KayoBody kayo_gk_group_pairsIn kayo_gk_group_pairsOut Empty kayo_gk_group_pairsOut
  | .call_gk_group_pairs cx st xs => do let v ← __kayo_body_gk_group_pairs cx st xs; pure (.ret_gk_group_pairs v)
def kayo_gk_group_pairs_step (r : kayo_gk_group_pairsIn → Outcome kayo_gk_group_pairsOut) (s : kayo_gk_group_pairsIn) := (kayo_gk_group_pairs_body s).run r
theorem kayo_gk_group_pairs_fuel_mono : FuelMono (runFuel kayo_gk_group_pairs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_group_pairs_body)
def __kayo_fn_gk_group_pairs_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (xs : (List KorePattern)) : Outcome GkSt := do
  match ← runFuel kayo_gk_group_pairs_step fuel (.call_gk_group_pairs cx st xs) with
  | .ret_gk_group_pairs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_group_pairs := @__kayo_fn_gk_group_pairs_fuel
def __kayo_fn_gk_group_pairs (cx : GkCx) (st : GkSt) (xs : (List KorePattern)) : Outcome GkSt := __kayo_fn_gk_group_pairs_fuel defaultFuel cx st xs
end
def __kayo_fn_gk_class_heads (ms : (List KorePattern)) : (List ((String × (List KoreSort)) × (List KorePattern))) :=
  Id.run ((do let __k_m_2 ← (do let __k_fl_0 ← (pure ms); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap (String × (List KoreSort)) (List KorePattern))); __k_fl_0.foldlM (fun acc m => (match m with | (KorePattern.App (KoreApp.App h hs _)) => (pure (KayoMap.insert acc (h, hs) ((KayoMap.getOr acc (h, hs) ([] : List KorePattern)) ++ [m]))) | _ => (pure acc))) __k_fi_1); pure (__k_m_2).entries) : Id (List ((String × (List KoreSort)) × (List KorePattern))))
def __kayo_fn_gk_heads_part (cx : GkCx) (ms : (List KorePattern)) : Outcome Bool :=
  ((let heads := (__kayo_fn_gk_class_heads ms); (do let __k_fl_1 ← (pure heads); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun __fold_acc_1 __fold_elem_1 => (let acc := __fold_acc_1; (do let __k_lv_4 ← (pure __fold_elem_1); (let __k_p1_13 := (__k_lv_4).1; let __k_p2_14 := (__k_lv_4).2; (let __k_p1_15 := (__k_p1_13).1; let __k_p2_16 := (__k_p1_13).2; (let h := __k_p1_15; (let hs := __k_p2_16; (if acc then pure true else (do let __k_fl_5 ← (pure heads); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun __fold_acc __fold_elem => (let c := __fold_acc; (do let __k_lv_8 ← (pure __fold_elem); (let __k_p1_9 := (__k_lv_8).1; let __k_p2_10 := (__k_lv_8).2; (let __k_p1_11 := (__k_p1_9).1; let __k_p2_12 := (__k_p1_9).2; (let g := __k_p1_11; (let gs := __k_p2_12; (if c then pure true else (if ((h, hs) != (g, gs)) then (KayoBody.lift (__kayo_fn_gk_head_sep cx h hs g gs)) else pure false))))))))) __k_fi_6))))))))) __k_fi_2)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_one_way_groups (cx : GkCx) (ms : (List KorePattern)) : Outcome (List (List KorePattern)) :=
  ((do let __k_fl_0 ← (pure (__kayo_fn_gk_class_heads ms)); let __k_fi_1 ← (pure ([] : List (List KorePattern))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_2 ← (pure __fold_el_1); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let __k_p1_7 := (__k_p1_5).1; let __k_p2_8 := (__k_p1_5).2; (let h := __k_p1_7; (let hs := __k_p2_8; (let xs := __k_p2_6; (do let __k_scrut_4 ← (do let __k_if_3 ← (if (decide ((UInt64.ofNat (xs).length) > (1 : UInt64))) then (KayoBody.lift (__kayo_fn_gk_one_way cx h hs)) else pure false); if __k_if_3 then (pure (Option.some xs)) else (pure Option.none)); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0)))))))))) __k_fi_1) : KayoBody Unit Unit Empty (List (List KorePattern))).run (fun _ => .timeout)
def __kayo_fn_gk_strict_kids (cx : GkCx) (p : KorePattern) : Outcome (List KorePattern) :=
  ((match p with | (KorePattern.App (KoreApp.App f ss _)) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_gk_strict cx f ss)); if __k_if_0 then (pure (__kayo_fn_payload p)) else (pure ([] : List KorePattern))) | _ => (pure (__kayo_fn_payload p))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_gk_tokens_clash (cx : GkCx) (ms : (List KorePattern)) : Outcome Bool :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure ms); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let m := __fold_el_1; (do let __k_if_3 ← (match m with | (KorePattern.Dv _ _) => (pure true) | _ => (pure false)); if __k_if_3 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); (let ds := __k_lv_4; (do let __k_fl_5 ← (pure ds); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc x => (if acc then pure true else (do let __k_fl_7 ← (pure ds); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun c y => (if c then pure true else (if (x != y) then (KayoBody.lift (__kayo_fn_gk_apart_now cx x y)) else pure false))) __k_fi_8))) __k_fi_6))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_classes (cx : GkCx) (st : GkSt) : Outcome GkSt :=
  ((do let __k_lv_6 ← (do let __k_fl_0 ← (pure (st).rules); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let r := __k_p2_5; (pure (__kayo_fn_gk_add acc r))))))) __k_fi_1); (let reps := __k_lv_6; (do let __k_fl_7 ← (pure reps); let __k_fi_8 ← (pure st); __k_fl_7.foldlM (fun acc r => (do let __k_if_10 ← (if (acc).bad then pure true else (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_gk_live cx acc r)); pure (!__k_nb_9))); if __k_if_10 then (pure acc) else (let ms := (__kayo_fn_gk_members acc r); (do let __k_lv_16 ← (do let __k_fl_12 ← (pure ms); let __k_fi_13 ← (pure acc); __k_fl_12.foldlM (fun a m => (do let __k_fl_14 ← (KayoBody.lift (__kayo_fn_gk_strict_kids cx m)); let __k_fi_15 ← (pure a); __k_fl_14.foldlM (fun b k => (if (b).bad then (pure b) else (KayoBody.lift (__kayo_fn_gk_enliven cx b k)))) __k_fi_15)) __k_fi_13); (let woken := __k_lv_16; (do let __k_if_18 ← (do let __k_sc_17 ← (if (woken).bad then pure true else (KayoBody.lift (__kayo_fn_gk_heads_part cx ms))); if __k_sc_17 then pure true else (KayoBody.lift (__kayo_fn_gk_tokens_clash cx ms))); if __k_if_18 then (pure (__kayo_fn_gk_fail woken)) else (do let __k_fl_19 ← (KayoBody.lift (__kayo_fn_gk_one_way_groups cx ms)); let __k_fi_20 ← (pure woken); __k_fl_19.foldlM (fun a g => (KayoBody.lift (__kayo_fn_gk_group_pairs cx a g))) __k_fi_20))))))) __k_fi_8))) : KayoBody Unit Unit Empty GkSt).run (fun _ => .timeout)
def __kayo_fn_gk_confine (cx : GkCx) (st : GkSt) (t : KorePattern) : Outcome GkSt :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_gk_norm cx st t)); (let x := __k_lv_0; (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_gk_sort_of cx x)); (match __k_scrut_1 with | (Option.some s) => (do let __k_fl_2 ← (pure (cx).covers); let __k_fi_3 ← (pure st); __k_fl_2.foldlM (fun acc c => (do let __k_if_6 ← (do let __k_sc_4 ← (if (acc).bad then pure true else (pure ((c).sort != s))); if __k_sc_4 then pure true else (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_gk_live cx acc x)); pure (!__k_nb_5))); if __k_if_6 then (pure acc) else (do let __k_scrut_12 ← (do let __k_fl_7 ← (pure (c).gens); let __k_fi_8 ← (pure ([] : List KorePattern)); __k_fl_7.foldlM (fun __fold_acc_0 __fold_el_1 => (let g := __fold_el_1; (do let __k_if_11 ← (do let __k_nb_10 ← (KayoBody.lift (__kayo_fn_gk_missed cx acc x g)); pure (!__k_nb_10)); if __k_if_11 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_8); (match __k_scrut_12 with | [] => (pure ({ acc with bad := true } : GkSt)) | [g] => (do let __k_if_15 ← (do let __k_sc_14 ← (do let __k_nb_13 ← (KayoBody.lift (__kayo_fn_has_vars g)); pure (!__k_nb_13)); if __k_sc_14 then (KayoBody.lift (__kayo_fn_gk_single cx g)) else pure false); if __k_if_15 then (KayoBody.lift (__kayo_fn_gk_merge cx acc (40 : Int) x g)) else (pure acc)) | _ => (pure acc))))) __k_fi_3) | Option.none => (pure st))))) : KayoBody Unit Unit Empty GkSt).run (fun _ => .timeout)
def __kayo_fn_gk_item_sort (cx : GkCx) (e : String) : (Option KoreSort) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get ((cx).th).syms e); (match __k_scrut_0 with | (Option.some (SymInfo.Sym [] [t] _)) => (pure (Option.some t)) | _ => (pure Option.none))) : Id (Option KoreSort))
def __kayo_fn_gk_coll_at (cx : GkCx) (s : KoreSort) : KayoRes (Option Coll) :=
  (match s with | (KoreSort.App n []) => (let __k_scrut_0 := (KayoMap.get ((cx).th).colls n); (match __k_scrut_0 with | (Option.some (Coll.Coll fam u e k)) => (do let __k_if_3 ← (if (fam == "LIST") then (do let __k_fl_1 ← (pure (cx).small); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else (pure ((Option.some x) == (__kayo_fn_gk_item_sort cx e))))) __k_fi_2) else pure false); if __k_if_3 then (pure (Option.some (Coll.Coll fam u e k))) else (pure Option.none)) | Option.none => (pure Option.none))) | _ => (pure Option.none))
def __kayo_fn_gk_list_member (cx : GkCx) (st : GkSt) (t : KorePattern) (x : KorePattern) (y : KorePattern) (unit : KorePattern) : Outcome GkSt :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_gk_norm cx st y)); (let l := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_gk_norm cx st x)); (let item := __k_lv_1; (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_gk_sort_of cx t)); (match __k_scrut_2 with | (Option.some s) => (do let __k_if_6 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_gk_live cx st l)); if __k_sc_3 then (KayoBody.lift (__kayo_fn_gk_live cx st item)) else pure false); if __k_sc_4 then (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_gk_norm cx st unit)); KayoBody.lift (__kayo_fn_gk_sep cx st (3 : Int) l __k_arg_5)) else pure false); if __k_if_6 then (KayoBody.lift (__kayo_fn_gk_merge cx st (40 : Int) t (KorePattern.Dv s "\"true\""))) else (pure st)) | Option.none => (pure st))))))) : KayoBody Unit Unit Empty GkSt).run (fun _ => .timeout)
def __kayo_fn_gk_list_fact (cx : GkCx) (st : GkSt) (t : KorePattern) : Outcome GkSt :=
  ((match t with | (KorePattern.App (KoreApp.App f fs (x :: [y]))) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_gk_sort_of cx y)); (match __k_scrut_0 with | (Option.some s) => (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_gk_coll_at cx s)); (match __k_scrut_1 with | (Option.some (Coll.Coll _ u _ k)) => (if (f == k) then (KayoBody.lift (__kayo_fn_gk_merge cx st (40 : Int) t (KorePattern.App (KoreApp.App f fs [y, x])))) else (if ((__kayo_fn_hook_of (cx).th f) == (Option.some "LIST.in")) then (KayoBody.lift (__kayo_fn_gk_list_member cx st t x y (KorePattern.App (KoreApp.App u ([] : List KoreSort) ([] : List KorePattern))))) else (pure st))) | Option.none => (pure st))) | Option.none => (pure st))) | _ => (pure st)) : KayoBody Unit Unit Empty GkSt).run (fun _ => .timeout)
def __kayo_fn_gk_lists (cx : GkCx) (st : GkSt) (terms : (List KorePattern)) : Outcome GkSt :=
  ((do let __k_if_0 ← (if ((cx).small == ([] : List KoreSort)) then pure true else (pure (!(__kayo_fn_gk_on cx GK_T34)))); if __k_if_0 then (pure st) else (do let __k_fl_1 ← (pure ((cx).seeds ++ terms)); let __k_fi_2 ← (pure st); __k_fl_1.foldlM (fun acc t => (if (acc).bad then (pure acc) else (KayoBody.lift (__kayo_fn_gk_list_fact cx acc t)))) __k_fi_2)) : KayoBody Unit Unit Empty GkSt).run (fun _ => .timeout)
def __kayo_fn_gk_points (cx : GkCx) (st : GkSt) : Outcome (List (KorePattern × KoreSort)) :=
  ((do let __k_lv_12 ← (do let __k_fl_0 ← (do let __k_b_10 ← (do let __k_fl_2 ← (pure (cx).wits); let __k_fi_3 ← (pure ([] : List KorePattern)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_4 ← (pure __fold_el_1); (let __k_p1_8 := (__k_lv_4).1; let __k_p2_9 := (__k_lv_4).2; (let w := __k_p1_8; (let t := __k_p2_9; (do let __k_scrut_7 ← (do let __k_if_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_gk_norm cx st t)); KayoBody.lift (__kayo_fn_gk_live cx st __k_arg_5)); if __k_if_6 then (pure (Option.some w)) else (pure Option.none)); (match __k_scrut_7 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0)))))))) __k_fi_3); pure ((cx).seeds ++ __k_b_10)); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc t => (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_gk_norm cx st t)); pure (__kayo_fn_gk_add acc __k_arg_11))) __k_fi_1); (let terms := __k_lv_12; (do let __k_fl_13 ← (pure terms); let __k_fi_14 ← (pure ([] : List (KorePattern × KoreSort))); __k_fl_13.foldlM (fun __fold_acc_3 __fold_el_4 => (let t := __fold_el_4; (do let __k_scrut_19 ← (do let __k_if_17 ← (if (__kayo_fn_is_bottom t) then pure true else (do let __k_nb_16 ← (KayoBody.lift (__kayo_fn_gk_one cx st t)); pure (!__k_nb_16))); if __k_if_17 then (pure Option.none) else (do let __k_scrut_18 ← (KayoBody.lift (__kayo_fn_gk_sort_of cx t)); (match __k_scrut_18 with | (Option.some s) => (pure (Option.some (t, s))) | Option.none => (pure Option.none)))); (match __k_scrut_19 with | (Option.some __fm_val_5) => (pure (__fold_acc_3 ++ [__fm_val_5])) | Option.none => (pure __fold_acc_3))))) __k_fi_14))) : KayoBody Unit Unit Empty (List (KorePattern × KoreSort))).run (fun _ => .timeout)
def __kayo_fn_gk_witnessed (cx : GkCx) (st : GkSt) : Outcome GkSt :=
  ((do let __k_fl_0 ← (pure (cx).wits); let __k_fi_1 ← (pure st); __k_fl_0.foldlM (fun __fold_acc_1 __fold_elem_1 => (let acc := __fold_acc_1; (do let __k_lv_3 ← (pure __fold_elem_1); (let __k_p1_15 := (__k_lv_3).1; let __k_p2_16 := (__k_lv_3).2; (let w := __k_p1_15; (let t := __k_p2_16; (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_gk_norm cx acc t)); (let x := __k_lv_4; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_gk_norm cx acc w)); (let v := __k_lv_5; (do let __k_if_14 ← (do let __k_sc_7 ← (if (acc).bad then pure true else (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_gk_live cx acc x)); pure (!__k_nb_6))); if __k_sc_7 then pure true else (do let __k_fl_8 ← (pure (acc).held); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_11 ← (pure __fold_elem); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let a := __k_p1_12; (let c := __k_p2_13; (if b then pure true else (if (a == v) then (pure (c == x)) else pure false)))))))) __k_fi_9)); if __k_if_14 then (pure acc) else (pure ({ acc with held := ((acc).held ++ [(v, x)]) } : GkSt))))))))))))) __k_fi_1) : KayoBody Unit Unit Empty GkSt).run (fun _ => .timeout)
def __kayo_fn_gk_round (cx : GkCx) (st : GkSt) : Outcome GkSt :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_gk_witnessed cx st)); (let lit := __k_lv_0; (do let __k_lv_2 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_gk_points cx lit)); KayoBody.lift (__kayo_fn_gk_apply_laws cx lit __k_arg_1)); (let stated := __k_lv_2; (do let __k_lv_3 ← (if (stated).bad then (pure stated) else (KayoBody.lift (__kayo_fn_gk_classes cx stated))); (let classed := __k_lv_3; (do let __k_lv_4 ← (if (classed).bad then (pure classed) else (KayoBody.lift (__kayo_fn_gk_lists cx classed (classed).live))); (let listed := __k_lv_4; (if (listed).bad then (pure listed) else (do let __k_fl_5 ← (KayoBody.lift (__kayo_fn_gk_terms cx listed)); let __k_fi_6 ← (pure listed); __k_fl_5.foldlM (fun acc t => (if (acc).bad then (pure acc) else (KayoBody.lift (__kayo_fn_gk_confine cx acc t)))) __k_fi_6)))))))))) : KayoBody Unit Unit Empty GkSt).run (fun _ => .timeout)
@[expose] section
inductive kayo_gk_roundsIn where
  | call_gk_rounds (cx : GkCx) (st : GkSt) (spare : Int)
inductive kayo_gk_roundsOut where
  | ret_gk_rounds : GkSt → kayo_gk_roundsOut
abbrev __kayo_req_gk_rounds {ε : Type} (cx : GkCx) (st : GkSt) (spare : Int) : KayoBody kayo_gk_roundsIn kayo_gk_roundsOut ε GkSt :=
  KayoBody.bind (KayoBody.request (.call_gk_rounds cx st spare)) fun
    | .ret_gk_rounds v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_gk_rounds (cx : GkCx) (st : GkSt) (spare : Int) : KayoBody kayo_gk_roundsIn kayo_gk_roundsOut Empty GkSt :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_gk_round cx st)); (let next := __k_lv_0; (do let __k_if_2 ← (do let __k_sc_1 ← (if (next).bad then pure true else (pure (decide (spare <= (0 : Int))))); if __k_sc_1 then pure true else (pure (next == st))); if __k_if_2 then (pure next) else (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kSub spare (1 : Int))); (__kayo_req_gk_rounds cx next __k_arg_3)))))
def kayo_gk_rounds_body : kayo_gk_roundsIn → KayoBody kayo_gk_roundsIn kayo_gk_roundsOut Empty kayo_gk_roundsOut
  | .call_gk_rounds cx st spare => do let v ← __kayo_body_gk_rounds cx st spare; pure (.ret_gk_rounds v)
def kayo_gk_rounds_step (r : kayo_gk_roundsIn → Outcome kayo_gk_roundsOut) (s : kayo_gk_roundsIn) := (kayo_gk_rounds_body s).run r
theorem kayo_gk_rounds_fuel_mono : FuelMono (runFuel kayo_gk_rounds_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_gk_rounds_body)
def __kayo_fn_gk_rounds_fuel (fuel : Nat) (cx : GkCx) (st : GkSt) (spare : Int) : Outcome GkSt := do
  match ← runFuel kayo_gk_rounds_step fuel (.call_gk_rounds cx st spare) with
  | .ret_gk_rounds v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gk_rounds := @__kayo_fn_gk_rounds_fuel
def __kayo_fn_gk_rounds (cx : GkCx) (st : GkSt) (spare : Int) : Outcome GkSt := __kayo_fn_gk_rounds_fuel defaultFuel cx st spare
end
def __kayo_fn_gk_search (cx : GkCx) : Outcome GkSt :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_gk_rounds cx (__kayo_fn_gk_start ) GK_ROUNDS)); (let st := __k_lv_0; (if (st).bad then (pure st) else (do let __k_fl_1 ← (do let __k_l_3 ← (KayoBody.lift (__kayo_fn_gk_branches cx st)); pure (kayoListTake __k_l_3 (3 : UInt64))); let __k_fi_2 ← (pure st); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_11 := (__k_lv_5).1; let __k_p2_12 := (__k_lv_5).2; (let x := __k_p1_11; (let gs := __k_p2_12; (if (acc).bad then (pure acc) else (do let __k_if_10 ← (do let __k_fl_6 ← (pure gs); let __k_fi_7 ← (pure true); __k_fl_6.foldlM (fun shut g => (if shut then (do let __k_lv_8 ← (KayoBody.lift (__kayo_fn_gk_merge cx st (40 : Int) x g)); (let tried := __k_lv_8; (if (tried).bad then pure true else (do let __k_fb_9 ← (KayoBody.lift (__kayo_fn_gk_rounds cx tried GK_ROUNDS)); pure (__k_fb_9).bad)))) else pure false)) __k_fi_7); if __k_if_10 then (pure (__kayo_fn_gk_fail acc)) else (pure acc))))))))) __k_fi_2)))) : KayoBody Unit Unit Empty GkSt).run (fun _ => .timeout)
def __kayo_fn_gk_without_entry (cx : GkCx) (id : String) : GkCx :=
  Id.run ((let off := (KayoSet.insert (cx).off id); (do let __k_lv_8 ← (if (id == GK_T396) then (pure ({ (cx).kb with ctor_mode := Option.none } : RfKb)) else (if (id == GK_T493) then (pure ({ (cx).kb with inj_on := false } : RfKb)) else (if (id == GK_T465) then (do let __k_sf_7 ← (do let __k_fl_1 ← (pure (((cx).th).hooks).entries); let __k_fi_2 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let h := __k_p1_5; (if (KayoSet.contains ((cx).kb).paired h) then (pure (KayoSet.insert acc h)) else (pure acc))))))) __k_fi_2); pure ({ (cx).kb with at_least_one := false, paired := __k_sf_7 } : RfKb)) else (pure (cx).kb)))); (let kb := __k_lv_8; (pure ({ cx with off := off, kb := kb } : GkCx))))) : Id GkCx)
def __kayo_fn_gk_needed (cx : GkCx) : Outcome (List String) :=
  ((do let __k_lv_9 ← (do let __k_fl_0 ← (pure (__kayo_fn_gk_entries )); let __k_fi_1 ← (pure (cx, ([] : List String))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let now := __k_p1_7; (let ids := __k_p2_8; (let id := __fold_elem; (let less := (__kayo_fn_gk_without_entry now id); (if (KayoSet.contains (now).off id) then (pure (now, ids)) else (do let __k_if_6 ← (if (__kayo_fn_gk_moot now id) then pure true else (do let __k_fb_5 ← (KayoBody.lift (__kayo_fn_gk_search less)); pure (__k_fb_5).bad)); if __k_if_6 then (pure (less, ids)) else (pure (now, (ids ++ [id])))))))))))) __k_fi_1); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let needed := __k_p2_11; (pure needed)))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_gk_open_count (ids : (List String)) : Int :=
  Id.run ((do let __k_fl_0 ← (pure ids); let __k_fi_1 ← (pure (0 : Int)); __k_fl_0.foldlM (fun n x => (do let __k_if_3 ← (do let __k_sc_2 ← (if (x == GK_T407) then pure true else (pure (x == GK_T493))); if __k_sc_2 then pure true else (pure (x == GK_T396))); if __k_if_3 then (pure ((n : Int) + (1 : Int))) else (pure n))) __k_fi_1) : Id Int)
def __kayo_checked_gk_open_count (ids : (List String)) : KayoRes Int :=
  (do let __k_fl_0 ← (pure ids); let __k_fi_1 ← (pure (0 : Int)); __k_fl_0.foldlM (fun n x => (do let __k_if_3 ← (do let __k_sc_2 ← (if (x == GK_T407) then pure true else (pure (x == GK_T493))); if __k_sc_2 then pure true else (pure (x == GK_T396))); if __k_if_3 then (KayoLift.kLift (KayoInt.kAdd n (1 : Int))) else (pure n))) __k_fi_1)
def __kayo_fn_gk_named (w : GkLaw) : Outcome (List KorePattern) :=
  ((do let __k_lv_11 ← (do let __k_fl_0 ← (pure (w).vars); let __k_fi_1 ← (pure ((KayoMap.empty : KayoMap String KorePattern), (0 : Int))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_9 := (__k_lv_2).1; let __k_p2_10 := (__k_lv_2).2; (let acc := __k_p1_9; (let i := __k_p2_10; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let n := __k_p1_7; (let s := __k_p2_8; (do let __k_t1_5 ← (do let __k_k_4 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert acc __k_k_4 (__kayo_fn_gk_rigid i s))); let __k_t2_6 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); pure (__k_t1_5, __k_t2_6))))))))))) __k_fi_1); (let __k_p1_15 := (__k_lv_11).1; let __k_p2_16 := (__k_lv_11).2; (let m := __k_p1_15; (let __k_scrut_12 := (w).body; (match __k_scrut_12 with | (KorePattern.Equals _ _ l r) => (do let __k_el_13 ← (KayoBody.lift (__kayo_fn_replace_vars m l)); let __k_el_14 ← (KayoBody.lift (__kayo_fn_replace_vars m r)); pure [__k_el_13, __k_el_14]) | _ => (pure ([] : List KorePattern))))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_gk_same_law (a : GkLaw) (b : GkLaw) : Outcome Bool :=
  ((if ((UInt64.ofNat ((a).vars).length) == (UInt64.ofNat ((b).vars).length)) then (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_gk_named a)); let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_gk_named b)); pure (__k_cmp_0 == __k_cmp_1)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_gk_restated (cx : GkCx) : Outcome GkCx :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure (cx).laws); let __k_fi_1 ← (pure ([] : List GkLaw)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let w := __fold_el_1; (if ((w).source == GK_T406) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); (let added := __k_lv_3; (do let __k_sf_11 ← (do let __k_fl_4 ← (pure (cx).laws); let __k_fi_5 ← (pure ([] : List GkLaw)); __k_fl_4.foldlM (fun __fold_acc_2 __fold_el_3 => (let w := __fold_el_3; (do let __k_if_10 ← (if ((w).source != "") then pure true else (do let __k_nb_9 ← (do let __k_fl_7 ← (pure added); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun acc a => (if acc then pure true else (KayoBody.lift (__kayo_fn_gk_same_law a w)))) __k_fi_8); pure (!__k_nb_9))); if __k_if_10 then (pure (__fold_acc_2 ++ [__fold_el_3])) else (pure __fold_acc_2)))) __k_fi_5); pure ({ cx with laws := __k_sf_11 } : GkCx)))) : KayoBody Unit Unit Empty GkCx).run (fun _ => .timeout)
def __kayo_fn_gk_routes (cx : GkCx) : Outcome (List String) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_gk_needed cx)); (let first := __k_lv_0; (do let __k_lv_9 ← (do let __k_fl_1 ← (pure first); let __k_fi_2 ← (pure ([] : List (List String))); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let id := __fold_el_1; (do let __k_scrut_8 ← (let less := (__kayo_fn_gk_without_entry cx id); (do let __k_if_6 ← (do let __k_fb_5 ← (KayoBody.lift (__kayo_fn_gk_search less)); pure (__k_fb_5).bad); if __k_if_6 then (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_gk_needed less)); pure (Option.some __k_arg_7)) else (pure Option.none))); (match __k_scrut_8 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_2); (let others := __k_lv_9; (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_gk_restated cx)); (let bare := __k_lv_10; (do let __k_lv_14 ← (do let __k_if_12 ← (if ((UInt64.ofNat ((bare).laws).length) != (UInt64.ofNat ((cx).laws).length)) then (do let __k_fb_11 ← (KayoBody.lift (__kayo_fn_gk_search bare)); pure (__k_fb_11).bad) else pure false); if __k_if_12 then (do let __k_arg_13 ← (KayoBody.lift (__kayo_fn_gk_needed bare)); pure (__kayo_fn_gk_construct __k_arg_13)) else (pure ([] : List String))); (let twin := __k_lv_14; (do let __k_lv_19 ← (do let __k_fl_15 ← (pure others); let __k_fi_16 ← (KayoLift.kLift (__kayo_checked_gk_open_count first)); __k_fl_15.foldlM (fun n r => (do let __k_if_18 ← (do let __k_cmp_17 ← (KayoLift.kLift (__kayo_checked_gk_open_count r)); pure (decide (__k_cmp_17 < n))); if __k_if_18 then (KayoLift.kLift (__kayo_checked_gk_open_count r)) else (pure n))) __k_fi_16); (let least := __k_lv_19; (do let __k_fl_20 ← (pure (others ++ [first])); let __k_fi_21 ← (pure twin); __k_fl_20.foldlM (fun acc r => (do let __k_if_23 ← (do let __k_cmp_22 ← (KayoLift.kLift (__kayo_checked_gk_open_count r)); pure (__k_cmp_22 == least)); if __k_if_23 then (pure (__kayo_fn_gk_join_ids acc (__kayo_fn_gk_construct r))) else (pure acc))) __k_fi_21))))))))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_gk_value_ids (th : Theory) (ss : (List KoreSentence)) (start : KorePattern) (cx : GkCx) : Outcome (List String) :=
  ((do let __k_if_3 ← (do let __k_sc_0 ← (if ((cx).laws == ([] : List GkLaw)) then (pure ((cx).covers == ([] : List GkCover))) else pure false); if __k_sc_0 then pure true else (do let __k_nb_2 ← (do let __k_fb_1 ← (KayoBody.lift (__kayo_fn_gk_search cx)); pure (__k_fb_1).bad); pure (!__k_nb_2))); if __k_if_3 then (pure ([] : List String)) else (if (KayoMap.contains (th).readings BRIEF) then (do let __k_if_8 ← (do let __k_sc_5 ← (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_gk_open_choice th ss)); pure (!__k_nb_4)); if __k_sc_5 then pure true else (do let __k_fb_7 ← (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_gk_context th ss start (1 : Int))); KayoBody.lift (__kayo_fn_gk_search __k_arg_6)); pure (__k_fb_7).bad)); if __k_if_8 then (pure [GK_T836]) else (pure ([] : List String))) else (do let __k_if_9 ← (KayoBody.lift (__kayo_fn_gk_open_choice th ss)); if __k_if_9 then (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_gk_context th ss start (1 : Int))); (let turned := __k_lv_10; (do let __k_if_12 ← (do let __k_fb_11 ← (KayoBody.lift (__kayo_fn_gk_search turned)); pure (__k_fb_11).bad); if __k_if_12 then (do let __k_arg_13 ← (KayoBody.lift (__kayo_fn_gk_routes cx)); let __k_arg_14 ← (KayoBody.lift (__kayo_fn_gk_routes turned)); pure (__kayo_fn_gk_join_ids __k_arg_13 __k_arg_14)) else (pure ([] : List String))))) else (do let __k_lv_15 ← (KayoBody.lift (__kayo_fn_gk_routes cx)); (let named := __k_lv_15; (do let __k_lv_22 ← (do let __k_if_18 ← (if (__kayo_fn_has_name named GK_T407) then (do let __k_nb_17 ← (do let __k_fb_16 ← (KayoBody.lift (__kayo_fn_gk_search ({ cx with ways := false } : GkCx))); pure (__k_fb_16).bad); pure (!__k_nb_17)) else pure false); if __k_if_18 then (do let __k_fl_19 ← (pure named); let __k_fi_20 ← (pure ([] : List String)); __k_fl_19.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (if (x != GK_T836) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_20) else (pure named)); (let ids := __k_lv_22; (do let __k_if_24 ← (do let __k_sc_23 ← (if (ids == [GK_T396, GK_T836]) then (KayoBody.lift (__kayo_fn_rf_all_equalities ss)) else pure false); if __k_sc_23 then (pure (__kayo_fn_gk_bare_split cx)) else pure false); if __k_if_24 then (pure [GK_T836]) else (pure ids))))))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_ground_clash (th : Theory) (raw : (List KoreSentence)) (start : KorePattern) : Outcome (List String) :=
  ((do let __k_if_3 ← (do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_gk_sized raw)); pure (!__k_nb_0)); if __k_sc_1 then pure true else (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_rf_fits GK_NODE_CAP start)); pure (!__k_nb_2))); if __k_if_3 then (pure ([] : List String)) else (let ss := (__kayo_fn_gk_theory raw); (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_gk_context th ss start (0 : Int))); (let cx := __k_lv_5; (do let __k_arg_8 ← (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_gk_value_ids th ss start cx)); let __k_arg_7 ← (KayoBody.lift (__kayo_fn_gk_stuck_next cx ss)); pure (__kayo_fn_gk_join_ids __k_arg_6 __k_arg_7)); let __k_arg_9 ← (KayoBody.lift (__kayo_fn_gk_crowded cx ss)); pure (__kayo_fn_gk_join_ids __k_arg_8 __k_arg_9)))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_unbounded (ss : (List KoreSentence)) : (List KoreSentence) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KoreSentence)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_if_3 ← (match s with | (KoreSentence.Axiom _ (KorePattern.Forall _ _ _) _) => (pure false) | (KoreSentence.Axiom _ (KorePattern.Not _ (KorePattern.Forall _ _ _)) _) => (pure false) | _ => (pure true)); if __k_if_3 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1) : Id (List KoreSentence))

end KayoSpec
