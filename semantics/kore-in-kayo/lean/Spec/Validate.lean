module
public import Spec.ValidateDecls
public import Spec.ValidateCmp
public import Spec.ValidateCanon
public import Spec.Types
public import Spec.Signature
public import Spec.Ast
public import Spec.Normalize
public import Spec.Faults
public import Spec.Priority
public import Spec.Domain
public import Spec.Readings
public import Spec.Pretty

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_alias_body_ok (s : KoreSentence) : Bool :=
  (match s with | (KoreSentence.AliasDecl _ _ _ _ (KorePattern.StrLit _) _) => false | _ => true)
def __kayo_fn_formal_vars (ps : (List KorePattern)) : (List (String × KoreSort)) :=
  Id.run ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List (String × KoreSort))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_scrut_3 ← (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (pure (Option.some (n, s))) | (KorePattern.SetVar (KoreSetVar.SetVar n s)) => (pure (Option.some (n, s))) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List (String × KoreSort)))
@[expose] section
inductive kayo_free_varsIn where
  | call_free_vars (p : KorePattern)
inductive kayo_free_varsOut where
  | ret_free_vars : (List (String × KoreSort)) → kayo_free_varsOut
abbrev __kayo_req_free_vars {ε : Type} (p : KorePattern) : KayoBody kayo_free_varsIn kayo_free_varsOut ε (List (String × KoreSort)) :=
  KayoBody.bind (KayoBody.request (.call_free_vars p)) fun
    | .ret_free_vars v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_free_vars (p : KorePattern) : KayoBody kayo_free_varsIn kayo_free_varsOut Empty (List (String × KoreSort)) :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (pure [(n, s)]) | (KorePattern.SetVar (KoreSetVar.SetVar n s)) => (pure [(n, s)]) | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) x) => (do let __k_fl_0 ← ((__kayo_req_free_vars x)); let __k_fi_1 ← (pure ([] : List (String × KoreSort))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_2 ← (pure __fold_el_1); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let m := __k_p1_5; (let t := __k_p2_6; (do let __k_if_4 ← (do let __k_nb_3 ← (if (m == n) then (pure (t == s)) else pure false); pure (!__k_nb_3)); if __k_if_4 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0))))))) __k_fi_1) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) x) => (do let __k_fl_7 ← ((__kayo_req_free_vars x)); let __k_fi_8 ← (pure ([] : List (String × KoreSort))); __k_fl_7.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_9 ← (pure __fold_el_3); (let __k_p1_12 := (__k_lv_9).1; let __k_p2_13 := (__k_lv_9).2; (let m := __k_p1_12; (let t := __k_p2_13; (do let __k_if_11 ← (do let __k_nb_10 ← (if (m == n) then (pure (t == s)) else pure false); pure (!__k_nb_10)); if __k_if_11 then (pure (__fold_acc_2 ++ [__fold_el_3])) else (pure __fold_acc_2))))))) __k_fi_8) | (KorePattern.Mu (KoreSetVar.SetVar n s) x) => (do let __k_fl_14 ← ((__kayo_req_free_vars x)); let __k_fi_15 ← (pure ([] : List (String × KoreSort))); __k_fl_14.foldlM (fun __fold_acc_4 __fold_el_5 => (do let __k_lv_16 ← (pure __fold_el_5); (let __k_p1_19 := (__k_lv_16).1; let __k_p2_20 := (__k_lv_16).2; (let m := __k_p1_19; (let t := __k_p2_20; (do let __k_if_18 ← (do let __k_nb_17 ← (if (m == n) then (pure (t == s)) else pure false); pure (!__k_nb_17)); if __k_if_18 then (pure (__fold_acc_4 ++ [__fold_el_5])) else (pure __fold_acc_4))))))) __k_fi_15) | (KorePattern.Nu (KoreSetVar.SetVar n s) x) => (do let __k_fl_21 ← ((__kayo_req_free_vars x)); let __k_fi_22 ← (pure ([] : List (String × KoreSort))); __k_fl_21.foldlM (fun __fold_acc_6 __fold_el_7 => (do let __k_lv_23 ← (pure __fold_el_7); (let __k_p1_26 := (__k_lv_23).1; let __k_p2_27 := (__k_lv_23).2; (let m := __k_p1_26; (let t := __k_p2_27; (do let __k_if_25 ← (do let __k_nb_24 ← (if (m == n) then (pure (t == s)) else pure false); pure (!__k_nb_24)); if __k_if_25 then (pure (__fold_acc_6 ++ [__fold_el_7])) else (pure __fold_acc_6))))))) __k_fi_22) | _ => (do let __k_fl_28 ← (pure (__kayo_fn_children p)); let __k_fi_29 ← (pure ([] : List (String × KoreSort))); __k_fl_28.foldlM (fun acc c => (do let __k_b_30 ← ((__kayo_req_free_vars c)); pure (acc ++ __k_b_30))) __k_fi_29))
def kayo_free_vars_body : kayo_free_varsIn → KayoBody kayo_free_varsIn kayo_free_varsOut Empty kayo_free_varsOut
  | .call_free_vars p => do let v ← __kayo_body_free_vars p; pure (.ret_free_vars v)
def kayo_free_vars_step (r : kayo_free_varsIn → Outcome kayo_free_varsOut) (s : kayo_free_varsIn) := (kayo_free_vars_body s).run r
theorem kayo_free_vars_fuel_mono : FuelMono (runFuel kayo_free_vars_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_free_vars_body)
def __kayo_fn_free_vars_fuel (fuel : Nat) (p : KorePattern) : Outcome (List (String × KoreSort)) := do
  match ← runFuel kayo_free_vars_step fuel (.call_free_vars p) with
  | .ret_free_vars v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_free_vars := @__kayo_fn_free_vars_fuel
def __kayo_fn_free_vars (p : KorePattern) : Outcome (List (String × KoreSort)) := __kayo_fn_free_vars_fuel defaultFuel p
end
def __kayo_fn_has_var (vs : (List (String × KoreSort))) (n : String) (s : KoreSort) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure vs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let m := __k_p1_4; (let t := __k_p2_5; (if acc then pure true else (if (m == n) then (pure (t == s)) else pure false)))))))) __k_fi_1) : Id Bool)
def __kayo_fn_sorts_ok_in (sorts : (KayoMap String SortInfo)) (params : (List String)) (ss : (List KoreSort)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc s => (if acc then (KayoBody.lift (__kayo_fn_sort_ok sorts params s)) else pure false)) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_all_sorts_ok (sig : Sig) (params : (List String)) (ss : (List KoreSort)) : Outcome Bool :=
  ((KayoBody.lift (__kayo_fn_sorts_ok_in (sig).sorts params ss)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_psort_fits (s : KoreSort) (x : PSort) : Bool :=
  (match x with | (PSort.Invalid ) => false | (PSort.Unknown ) => true | (PSort.Known t) => (t == s))
def __kayo_fn_require (ok : Bool) (s : KoreSort) : PSort :=
  (if ok then (PSort.Known s) else (PSort.Invalid ))
def __kayo_fn_pair (a : KoreSort) (b : KoreSort) (s : KoreSort) (x : PSort) (y : PSort) : PSort :=
  Id.run ((do let __k_arg_0 ← (if (__kayo_fn_psort_fits a x) then (pure (__kayo_fn_psort_fits b y)) else pure false); pure (__kayo_fn_require __k_arg_0 s)) : Id PSort)
@[expose] section
inductive kayo_fold_right_pairIn where
  | call_fold_right_pair (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort))
inductive kayo_fold_right_pairOut where
  | ret_fold_right_pair : PSort → kayo_fold_right_pairOut
abbrev __kayo_req_fold_right_pair {ε : Type} (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort)) : KayoBody kayo_fold_right_pairIn kayo_fold_right_pairOut ε PSort :=
  KayoBody.bind (KayoBody.request (.call_fold_right_pair a b s xs)) fun
    | .ret_fold_right_pair v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fold_right_pair (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort)) : KayoBody kayo_fold_right_pairIn kayo_fold_right_pairOut Empty PSort :=
  (match xs with | [] => (pure PSort.Invalid) | [x] => (pure x) | (x :: rest) => (do let __k_arg_0 ← ((__kayo_req_fold_right_pair a b s rest)); pure (__kayo_fn_pair a b s x __k_arg_0)))
def kayo_fold_right_pair_body : kayo_fold_right_pairIn → KayoBody kayo_fold_right_pairIn kayo_fold_right_pairOut Empty kayo_fold_right_pairOut
  | .call_fold_right_pair a b s xs => do let v ← __kayo_body_fold_right_pair a b s xs; pure (.ret_fold_right_pair v)
def kayo_fold_right_pair_step (r : kayo_fold_right_pairIn → Outcome kayo_fold_right_pairOut) (s : kayo_fold_right_pairIn) := (kayo_fold_right_pair_body s).run r
theorem kayo_fold_right_pair_fuel_mono : FuelMono (runFuel kayo_fold_right_pair_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fold_right_pair_body)
def __kayo_fn_fold_right_pair_fuel (fuel : Nat) (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort)) : Outcome PSort := do
  match ← runFuel kayo_fold_right_pair_step fuel (.call_fold_right_pair a b s xs) with
  | .ret_fold_right_pair v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fold_right_pair := @__kayo_fn_fold_right_pair_fuel
def __kayo_fn_fold_right_pair (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort)) : Outcome PSort := __kayo_fn_fold_right_pair_fuel defaultFuel a b s xs
end
@[expose] def __kayo_fn_psort_possible (x : PSort) : Bool :=
  (match x with | (PSort.Invalid ) => false | _ => true)
def __kayo_fn_associative (leftward : Bool) (ts : (List KoreSort)) (s : KoreSort) (args : (List PSort)) : Outcome PSort :=
  ((match ts with | (a :: [b]) => (match args with | [] => (pure PSort.Invalid) | (x :: xs) => (if leftward then (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure x); __k_fl_0.foldlM (fun acc y => (pure (__kayo_fn_pair a b s acc y))) __k_fi_1) else (KayoBody.lift (__kayo_fn_fold_right_pair a b s args)))) | _ => (do let __k_if_4 ← (do let __k_fl_2 ← (pure args); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then (pure (__kayo_fn_psort_possible x)) else pure false)) __k_fi_3); if __k_if_4 then (pure PSort.Unknown) else (pure PSort.Invalid))) : KayoBody Unit Unit Empty PSort).run (fun _ => .timeout)
@[expose] section
inductive kayo_zip_fitsIn where
  | call_zip_fits (args : (List PSort)) (ts : (List KoreSort))
inductive kayo_zip_fitsOut where
  | ret_zip_fits : Bool → kayo_zip_fitsOut
abbrev __kayo_req_zip_fits {ε : Type} (args : (List PSort)) (ts : (List KoreSort)) : KayoBody kayo_zip_fitsIn kayo_zip_fitsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_zip_fits args ts)) fun
    | .ret_zip_fits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_zip_fits (args : (List PSort)) (ts : (List KoreSort)) : KayoBody kayo_zip_fitsIn kayo_zip_fitsOut Empty Bool :=
  (match args with | [] => (pure ((UInt64.ofNat (ts).length) == (0 : UInt64))) | (x :: rest) => (match ts with | [] => (pure false) | (t :: trest) => (if (__kayo_fn_psort_fits t x) then ((__kayo_req_zip_fits rest trest)) else pure false)))
def kayo_zip_fits_body : kayo_zip_fitsIn → KayoBody kayo_zip_fitsIn kayo_zip_fitsOut Empty kayo_zip_fitsOut
  | .call_zip_fits args ts => do let v ← __kayo_body_zip_fits args ts; pure (.ret_zip_fits v)
def kayo_zip_fits_step (r : kayo_zip_fitsIn → Outcome kayo_zip_fitsOut) (s : kayo_zip_fitsIn) := (kayo_zip_fits_body s).run r
theorem kayo_zip_fits_fuel_mono : FuelMono (runFuel kayo_zip_fits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_zip_fits_body)
def __kayo_fn_zip_fits_fuel (fuel : Nat) (args : (List PSort)) (ts : (List KoreSort)) : Outcome Bool := do
  match ← runFuel kayo_zip_fits_step fuel (.call_zip_fits args ts) with
  | .ret_zip_fits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_zip_fits := @__kayo_fn_zip_fits_fuel
def __kayo_fn_zip_fits (args : (List PSort)) (ts : (List KoreSort)) : Outcome Bool := __kayo_fn_zip_fits_fuel defaultFuel args ts
end
def __kayo_fn_application (sig : Sig) (f : String) (ss : (List KoreSort)) (dir : Int) (args : (List PSort)) : Outcome PSort :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_profile sig f ss)); (match __k_scrut_0 with | Option.none => (pure PSort.Invalid) | (Option.some (ts, s)) => (if (dir == (0 : Int)) then (do let __k_arg_1 ← (if ((UInt64.ofNat (args).length) == (UInt64.ofNat (ts).length)) then (KayoBody.lift (__kayo_fn_zip_fits args ts)) else pure false); pure (__kayo_fn_require __k_arg_1 s)) else (KayoBody.lift (__kayo_fn_associative (dir == (1 : Int)) ts s args))))) : KayoBody Unit Unit Empty PSort).run (fun _ => .timeout)
@[expose] section
inductive kayo_inferIn where
  | call_infer (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int)
inductive kayo_inferOut where
  | ret_infer : PSort → kayo_inferOut
abbrev __kayo_req_infer {ε : Type} (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int) : KayoBody kayo_inferIn kayo_inferOut ε PSort :=
  KayoBody.bind (KayoBody.request (.call_infer sig params p dir)) fun
    | .ret_infer v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_infer (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int) : KayoBody kayo_inferIn kayo_inferOut Empty PSort :=
  (do let __k_if_2 ← (do let __k_nb_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_local_sorts p)); KayoBody.lift (__kayo_fn_all_sorts_ok sig params __k_arg_0)); pure (!__k_nb_1)); if __k_if_2 then (pure PSort.Invalid) else (match p with | (KorePattern.LeftAssoc a) => ((__kayo_req_infer sig params (KorePattern.App a) (1 : Int))) | (KorePattern.RightAssoc a) => ((__kayo_req_infer sig params (KorePattern.App a) (2 : Int))) | (KorePattern.App (KoreApp.App f ss args)) => (do let __k_arg_7 ← (do let __k_fl_3 ← (pure args); let __k_fi_4 ← (pure ([] : List PSort)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_6 ← ((__kayo_req_infer sig params x (0 : Int))); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_4); KayoBody.lift (__kayo_fn_application sig f ss dir __k_arg_7)) | (KorePattern.StrLit _) => (pure PSort.Unknown) | (KorePattern.Not s x) => (do let __k_arg_9 ← (do let __k_arg_8 ← ((__kayo_req_infer sig params x (0 : Int))); pure (__kayo_fn_psort_fits s __k_arg_8)); pure (__kayo_fn_require __k_arg_9 s)) | (KorePattern.Next s x) => (do let __k_arg_11 ← (do let __k_arg_10 ← ((__kayo_req_infer sig params x (0 : Int))); pure (__kayo_fn_psort_fits s __k_arg_10)); pure (__kayo_fn_require __k_arg_11 s)) | (KorePattern.And s xs) => (do let __k_arg_15 ← (do let __k_fl_12 ← (pure xs); let __k_fi_13 ← (pure true); __k_fl_12.foldlM (fun acc x => (if acc then (do let __k_arg_14 ← ((__kayo_req_infer sig params x (0 : Int))); pure (__kayo_fn_psort_fits s __k_arg_14)) else pure false)) __k_fi_13); pure (__kayo_fn_require __k_arg_15 s)) | (KorePattern.Or s xs) => (do let __k_arg_19 ← (do let __k_fl_16 ← (pure xs); let __k_fi_17 ← (pure true); __k_fl_16.foldlM (fun acc x => (if acc then (do let __k_arg_18 ← ((__kayo_req_infer sig params x (0 : Int))); pure (__kayo_fn_psort_fits s __k_arg_18)) else pure false)) __k_fi_17); pure (__kayo_fn_require __k_arg_19 s)) | (KorePattern.Implies s x y) => (do let __k_arg_20 ← ((__kayo_req_infer sig params x (0 : Int))); let __k_arg_21 ← ((__kayo_req_infer sig params y (0 : Int))); pure (__kayo_fn_pair s s s __k_arg_20 __k_arg_21)) | (KorePattern.Iff s x y) => (do let __k_arg_22 ← ((__kayo_req_infer sig params x (0 : Int))); let __k_arg_23 ← ((__kayo_req_infer sig params y (0 : Int))); pure (__kayo_fn_pair s s s __k_arg_22 __k_arg_23)) | (KorePattern.Rewrites s x y) => (do let __k_arg_24 ← ((__kayo_req_infer sig params x (0 : Int))); let __k_arg_25 ← ((__kayo_req_infer sig params y (0 : Int))); pure (__kayo_fn_pair s s s __k_arg_24 __k_arg_25)) | (KorePattern.Ceil a r x) => (do let __k_arg_27 ← (do let __k_arg_26 ← ((__kayo_req_infer sig params x (0 : Int))); pure (__kayo_fn_psort_fits a __k_arg_26)); pure (__kayo_fn_require __k_arg_27 r)) | (KorePattern.Floor a r x) => (do let __k_arg_29 ← (do let __k_arg_28 ← ((__kayo_req_infer sig params x (0 : Int))); pure (__kayo_fn_psort_fits a __k_arg_28)); pure (__kayo_fn_require __k_arg_29 r)) | (KorePattern.Equals a r x y) => (do let __k_arg_30 ← ((__kayo_req_infer sig params x (0 : Int))); let __k_arg_31 ← ((__kayo_req_infer sig params y (0 : Int))); pure (__kayo_fn_pair a a r __k_arg_30 __k_arg_31)) | (KorePattern.In a r x y) => (do let __k_arg_32 ← ((__kayo_req_infer sig params x (0 : Int))); let __k_arg_33 ← ((__kayo_req_infer sig params y (0 : Int))); pure (__kayo_fn_pair a a r __k_arg_32 __k_arg_33)) | (KorePattern.Exists s _ x) => (do let __k_arg_35 ← (do let __k_arg_34 ← ((__kayo_req_infer sig params x (0 : Int))); pure (__kayo_fn_psort_fits s __k_arg_34)); pure (__kayo_fn_require __k_arg_35 s)) | (KorePattern.Forall s _ x) => (do let __k_arg_37 ← (do let __k_arg_36 ← ((__kayo_req_infer sig params x (0 : Int))); pure (__kayo_fn_psort_fits s __k_arg_36)); pure (__kayo_fn_require __k_arg_37 s)) | (KorePattern.Mu (KoreSetVar.SetVar _ t) x) => (do let __k_arg_39 ← (do let __k_arg_38 ← ((__kayo_req_infer sig params x (0 : Int))); pure (__kayo_fn_psort_fits t __k_arg_38)); pure (__kayo_fn_require __k_arg_39 t)) | (KorePattern.Nu (KoreSetVar.SetVar _ t) x) => (do let __k_arg_41 ← (do let __k_arg_40 ← ((__kayo_req_infer sig params x (0 : Int))); pure (__kayo_fn_psort_fits t __k_arg_40)); pure (__kayo_fn_require __k_arg_41 t)) | _ => (do let __k_scrut_42 ← (KayoLift.kLift (__kayo_fn_annotated p)); (match __k_scrut_42 with | (Option.some s) => (pure (PSort.Known s)) | Option.none => (pure PSort.Invalid)))))
def kayo_infer_body : kayo_inferIn → KayoBody kayo_inferIn kayo_inferOut Empty kayo_inferOut
  | .call_infer sig params p dir => do let v ← __kayo_body_infer sig params p dir; pure (.ret_infer v)
def kayo_infer_step (r : kayo_inferIn → Outcome kayo_inferOut) (s : kayo_inferIn) := (kayo_infer_body s).run r
theorem kayo_infer_fuel_mono : FuelMono (runFuel kayo_infer_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_infer_body)
def __kayo_fn_infer_fuel (fuel : Nat) (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int) : Outcome PSort := do
  match ← runFuel kayo_infer_step fuel (.call_infer sig params p dir) with
  | .ret_infer v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_infer := @__kayo_fn_infer_fuel
def __kayo_fn_infer (sig : Sig) (params : (List String)) (p : KorePattern) (dir : Int) : Outcome PSort := __kayo_fn_infer_fuel defaultFuel sig params p dir
end
@[expose] def __kayo_fn_alias_ok (sig : Sig) (surface : Bool) (s : KoreSentence) : Outcome Bool :=
  ((match s with | (KoreSentence.AliasDecl (KoreHead.Head n params) args result (KoreApp.App hn hss ps) r _) => (let vs := (__kayo_fn_formal_vars ps); (do let __k_lv_2 ← (if surface then (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_infer sig params r (0 : Int))); pure (__kayo_fn_psort_fits result __k_arg_1)) else (if (!(__kayo_fn_alias_body_ok s)) then pure true else (KayoBody.lift (__kayo_fn_has_sort sig r result)))); (let fits := __k_lv_2; (do let __k_sc_23 ← (do let __k_sc_22 ← (do let __k_sc_15 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (if (hn == n) then (do let __k_cmp_6 ← (do let __k_fl_3 ← (pure params); let __k_fi_4 ← (pure ([] : List KoreSort)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (pure (__fold_acc_0 ++ [(KoreSort.Var v)])))) __k_fi_4); pure (hss == __k_cmp_6)) else pure false); if __k_sc_7 then (pure ((UInt64.ofNat (vs).length) == (UInt64.ofNat (ps).length))) else pure false); if __k_sc_8 then (do let __k_arg_14 ← (do let __k_fl_9 ← (pure vs); let __k_fi_10 ← (pure ([] : List String)); __k_fl_9.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_11 ← (pure __fold_el_3); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let x := __k_p1_12; (pure (__fold_acc_2 ++ [x])))))) __k_fi_10); pure (__kayo_fn_unique __k_arg_14)) else pure false); if __k_sc_15 then (do let __k_cmp_21 ← (do let __k_fl_16 ← (pure vs); let __k_fi_17 ← (pure ([] : List KoreSort)); __k_fl_16.foldlM (fun __fold_acc_4 __fold_el_5 => (do let __k_lv_18 ← (pure __fold_el_5); (let __k_p1_19 := (__k_lv_18).1; let __k_p2_20 := (__k_lv_18).2; (let t := __k_p2_20; (pure (__fold_acc_4 ++ [t])))))) __k_fi_17); pure (__k_cmp_21 == args)) else pure false); if __k_sc_22 then (pure fits) else pure false); if __k_sc_23 then (do let __k_fl_24 ← (KayoBody.lift (__kayo_fn_free_vars r)); let __k_fi_25 ← (pure true); __k_fl_24.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_27 ← (pure __fold_elem); (let __k_p1_28 := (__k_lv_27).1; let __k_p2_29 := (__k_lv_27).2; (let m := __k_p1_28; (let t := __k_p2_29; (if acc then (pure (__kayo_fn_has_var vs m t)) else pure false))))))) __k_fi_25) else pure false)))) | _ => (pure true)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_across_alias (scs : (List (Sig × (List KoreSentence)))) (surface : Bool) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure scs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let sig := __k_p1_6; (let ss := __k_p2_7; (if acc then (do let __k_fl_4 ← (pure ss); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun a s => (if a then (KayoBody.lift (__kayo_fn_alias_ok sig surface s)) else pure false)) __k_fi_5) else pure false))))))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_across_alias_body (scs : (List (Sig × (List KoreSentence)))) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure scs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let ss := __k_p2_7; (if acc then (do let __k_fl_4 ← (pure ss); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun a s => (if a then (pure (__kayo_fn_alias_body_ok s)) else pure false)) __k_fi_5) else pure false)))))) __k_fi_1) : Id Bool)
def __kayo_fn_across_decl_sorts (scs : (List (Sig × (List KoreSentence)))) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure scs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let sig := __k_p1_7; (let ss := __k_p2_8; (if acc then (do let __k_fl_4 ← (pure ss); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun a s => (if a then (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_sentence_params s)); KayoBody.lift (__kayo_fn_all_sorts_ok sig __k_arg_6 (__kayo_fn_decl_sorts s))) else pure false)) __k_fi_5) else pure false))))))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_expect (got : (Option KoreSort)) (want : KoreSort) (result : KoreSort) : (Option KoreSort) :=
  (if (got == (Option.some want)) then (Option.some result) else Option.none)
def __kayo_fn_expect2 (x : (Option KoreSort)) (y : (Option KoreSort)) (want : KoreSort) (result : KoreSort) : (Option KoreSort) :=
  Id.run ((do let __k_if_0 ← (if (x == (Option.some want)) then (pure (y == (Option.some want))) else pure false); if __k_if_0 then (pure (Option.some result)) else (pure Option.none)) : Id (Option KoreSort))
@[expose] section
inductive kayo_checkedIn where
  | call_checked (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern)
inductive kayo_checkedOut where
  | ret_checked : (Option KoreSort) → kayo_checkedOut
abbrev __kayo_req_checked {ε : Type} (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) : KayoBody kayo_checkedIn kayo_checkedOut ε (Option KoreSort) :=
  KayoBody.bind (KayoBody.request (.call_checked sorts syms params p)) fun
    | .ret_checked v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_checked (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) : KayoBody kayo_checkedIn kayo_checkedOut Empty (Option KoreSort) :=
  (do let __k_if_2 ← (do let __k_nb_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_local_sorts p)); KayoBody.lift (__kayo_fn_sorts_ok_in sorts params __k_arg_0)); pure (!__k_nb_1)); if __k_if_2 then (pure Option.none) else (match p with | (KorePattern.App (KoreApp.App f ss args)) => (let __k_scrut_3 := (KayoMap.get syms f); (match __k_scrut_3 with | (Option.some (SymInfo.Sym ps tys r)) => (do let __k_if_4 ← (if ((UInt64.ofNat (ps).length) == (UInt64.ofNat (ss).length)) then (pure ((UInt64.ofNat (args).length) == (UInt64.ofNat (tys).length))) else pure false); if __k_if_4 then (do let __k_lv_15 ← (do let __k_fl_5 ← (pure args); let __k_fi_6 ← (pure (tys, true)); __k_fl_5.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_7 ← (pure __fold_acc); (let __k_p1_13 := (__k_lv_7).1; let __k_p2_14 := (__k_lv_7).2; (let ts := __k_p1_13; (let ok := __k_p2_14; (let a := __fold_elem; (match ts with | (t :: trest) => (do let __k_t2_12 ← (if ok then (do let __k_cmp_9 ← ((__kayo_req_checked sorts syms params a)); let __k_cmp_11 ← (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss t)); pure (Option.some __k_arg_10)); pure (__k_cmp_9 == __k_cmp_11)) else pure false); pure (trest, __k_t2_12)) | [] => (pure (([] : List KoreSort), false))))))))) __k_fi_6); (let __k_p1_17 := (__k_lv_15).1; let __k_p2_18 := (__k_lv_15).2; (let ok := __k_p2_18; (if ok then (do let __k_arg_16 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss r)); pure (Option.some __k_arg_16)) else (pure Option.none))))) else (pure Option.none)) | Option.none => (pure Option.none))) | (KorePattern.Not s x) => (do let __k_arg_19 ← ((__kayo_req_checked sorts syms params x)); pure (__kayo_fn_expect __k_arg_19 s s)) | (KorePattern.Next s x) => (do let __k_arg_20 ← ((__kayo_req_checked sorts syms params x)); pure (__kayo_fn_expect __k_arg_20 s s)) | (KorePattern.Ceil a r x) => (do let __k_arg_21 ← ((__kayo_req_checked sorts syms params x)); pure (__kayo_fn_expect __k_arg_21 a r)) | (KorePattern.Floor a r x) => (do let __k_arg_22 ← ((__kayo_req_checked sorts syms params x)); pure (__kayo_fn_expect __k_arg_22 a r)) | (KorePattern.And s xs) => (do let __k_if_26 ← (do let __k_fl_23 ← (pure xs); let __k_fi_24 ← (pure true); __k_fl_23.foldlM (fun acc x => (if acc then (do let __k_cmp_25 ← ((__kayo_req_checked sorts syms params x)); pure (__k_cmp_25 == (Option.some s))) else pure false)) __k_fi_24); if __k_if_26 then (pure (Option.some s)) else (pure Option.none)) | (KorePattern.Or s xs) => (do let __k_if_30 ← (do let __k_fl_27 ← (pure xs); let __k_fi_28 ← (pure true); __k_fl_27.foldlM (fun acc x => (if acc then (do let __k_cmp_29 ← ((__kayo_req_checked sorts syms params x)); pure (__k_cmp_29 == (Option.some s))) else pure false)) __k_fi_28); if __k_if_30 then (pure (Option.some s)) else (pure Option.none)) | (KorePattern.Implies s x y) => (do let __k_arg_31 ← ((__kayo_req_checked sorts syms params x)); let __k_arg_32 ← ((__kayo_req_checked sorts syms params y)); pure (__kayo_fn_expect2 __k_arg_31 __k_arg_32 s s)) | (KorePattern.Iff s x y) => (do let __k_arg_33 ← ((__kayo_req_checked sorts syms params x)); let __k_arg_34 ← ((__kayo_req_checked sorts syms params y)); pure (__kayo_fn_expect2 __k_arg_33 __k_arg_34 s s)) | (KorePattern.Rewrites s x y) => (do let __k_arg_35 ← ((__kayo_req_checked sorts syms params x)); let __k_arg_36 ← ((__kayo_req_checked sorts syms params y)); pure (__kayo_fn_expect2 __k_arg_35 __k_arg_36 s s)) | (KorePattern.Equals a r x y) => (do let __k_arg_37 ← ((__kayo_req_checked sorts syms params x)); let __k_arg_38 ← ((__kayo_req_checked sorts syms params y)); pure (__kayo_fn_expect2 __k_arg_37 __k_arg_38 a r)) | (KorePattern.In a r x y) => (do let __k_arg_39 ← ((__kayo_req_checked sorts syms params x)); let __k_arg_40 ← ((__kayo_req_checked sorts syms params y)); pure (__kayo_fn_expect2 __k_arg_39 __k_arg_40 a r)) | (KorePattern.Exists s _ x) => (do let __k_arg_41 ← ((__kayo_req_checked sorts syms params x)); pure (__kayo_fn_expect __k_arg_41 s s)) | (KorePattern.Forall s _ x) => (do let __k_arg_42 ← ((__kayo_req_checked sorts syms params x)); pure (__kayo_fn_expect __k_arg_42 s s)) | (KorePattern.Mu (KoreSetVar.SetVar _ t) x) => (do let __k_arg_43 ← ((__kayo_req_checked sorts syms params x)); pure (__kayo_fn_expect __k_arg_43 t t)) | (KorePattern.Nu (KoreSetVar.SetVar _ t) x) => (do let __k_arg_44 ← ((__kayo_req_checked sorts syms params x)); pure (__kayo_fn_expect __k_arg_44 t t)) | _ => (KayoLift.kLift (__kayo_fn_annotated p))))
def kayo_checked_body : kayo_checkedIn → KayoBody kayo_checkedIn kayo_checkedOut Empty kayo_checkedOut
  | .call_checked sorts syms params p => do let v ← __kayo_body_checked sorts syms params p; pure (.ret_checked v)
def kayo_checked_step (r : kayo_checkedIn → Outcome kayo_checkedOut) (s : kayo_checkedIn) := (kayo_checked_body s).run r
theorem kayo_checked_fuel_mono : FuelMono (runFuel kayo_checked_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_checked_body)
def __kayo_fn_checked_fuel (fuel : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) : Outcome (Option KoreSort) := do
  match ← runFuel kayo_checked_step fuel (.call_checked sorts syms params p) with
  | .ret_checked v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_checked := @__kayo_fn_checked_fuel
def __kayo_fn_checked (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) : Outcome (Option KoreSort) := __kayo_fn_checked_fuel defaultFuel sorts syms params p
end
@[expose] section
inductive kayo_every_node_okIn where
  | call_every_node_ok (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern)
inductive kayo_every_node_okOut where
  | ret_every_node_ok : Bool → kayo_every_node_okOut
abbrev __kayo_req_every_node_ok {ε : Type} (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) : KayoBody kayo_every_node_okIn kayo_every_node_okOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_every_node_ok sorts syms params p)) fun
    | .ret_every_node_ok v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_every_node_ok (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) : KayoBody kayo_every_node_okIn kayo_every_node_okOut Empty Bool :=
  (match p with | (KorePattern.StrLit _) => (pure true) | (KorePattern.LeftAssoc a) => ((__kayo_req_every_node_ok sorts syms params (KorePattern.App a))) | (KorePattern.RightAssoc a) => ((__kayo_req_every_node_ok sorts syms params (KorePattern.App a))) | _ => (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_checked sorts syms params p)); pure (__k_cmp_0 != Option.none)))
def kayo_every_node_ok_body : kayo_every_node_okIn → KayoBody kayo_every_node_okIn kayo_every_node_okOut Empty kayo_every_node_okOut
  | .call_every_node_ok sorts syms params p => do let v ← __kayo_body_every_node_ok sorts syms params p; pure (.ret_every_node_ok v)
def kayo_every_node_ok_step (r : kayo_every_node_okIn → Outcome kayo_every_node_okOut) (s : kayo_every_node_okIn) := (kayo_every_node_ok_body s).run r
theorem kayo_every_node_ok_fuel_mono : FuelMono (runFuel kayo_every_node_ok_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_every_node_ok_body)
def __kayo_fn_every_node_ok_fuel (fuel : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_every_node_ok_step fuel (.call_every_node_ok sorts syms params p) with
  | .ret_every_node_ok v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_every_node_ok := @__kayo_fn_every_node_ok_fuel
def __kayo_fn_every_node_ok (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (p : KorePattern) : Outcome Bool := __kayo_fn_every_node_ok_fuel defaultFuel sorts syms params p
end
@[expose] section
inductive kayo_names_okIn where
  | call_names_ok (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern)
inductive kayo_names_okOut where
  | ret_names_ok : Bool → kayo_names_okOut
abbrev __kayo_req_names_ok {ε : Type} (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern) : KayoBody kayo_names_okIn kayo_names_okOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_names_ok sorts syms p)) fun
    | .ret_names_ok v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_names_ok (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern) : KayoBody kayo_names_okIn kayo_names_okOut Empty Bool :=
  (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_fl_0 ← (KayoLift.kLift (__kayo_fn_local_sorts p)); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc s => (if acc then (KayoBody.lift (__kayo_fn_sort_declared sorts s)) else pure false)) __k_fi_1); if __k_sc_2 then (match p with | (KorePattern.App (KoreApp.App f _ _)) => (pure (KayoMap.contains syms f)) | _ => (pure true)) else pure false); if __k_sc_3 then (do let __k_fl_4 ← (pure (__kayo_fn_children p)); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun acc c => (if acc then ((__kayo_req_names_ok sorts syms c)) else pure false)) __k_fi_5) else pure false)
def kayo_names_ok_body : kayo_names_okIn → KayoBody kayo_names_okIn kayo_names_okOut Empty kayo_names_okOut
  | .call_names_ok sorts syms p => do let v ← __kayo_body_names_ok sorts syms p; pure (.ret_names_ok v)
def kayo_names_ok_step (r : kayo_names_okIn → Outcome kayo_names_okOut) (s : kayo_names_okIn) := (kayo_names_ok_body s).run r
theorem kayo_names_ok_fuel_mono : FuelMono (runFuel kayo_names_ok_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_names_ok_body)
def __kayo_fn_names_ok_fuel (fuel : Nat) (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_names_ok_step fuel (.call_names_ok sorts syms p) with
  | .ret_names_ok v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_names_ok := @__kayo_fn_names_ok_fuel
def __kayo_fn_names_ok (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (p : KorePattern) : Outcome Bool := __kayo_fn_names_ok_fuel defaultFuel sorts syms p
end
@[expose] section
inductive kayo_referencesIn where
  | call_references (p : KorePattern)
inductive kayo_referencesOut where
  | ret_references : (List String) → kayo_referencesOut
abbrev __kayo_req_references {ε : Type} (p : KorePattern) : KayoBody kayo_referencesIn kayo_referencesOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_references p)) fun
    | .ret_references v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_references (p : KorePattern) : KayoBody kayo_referencesIn kayo_referencesOut Empty (List String) :=
  (do let __k_lv_3 ← (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc c => (do let __k_b_2 ← ((__kayo_req_references c)); pure (acc ++ __k_b_2))) __k_fi_1); (let inner := __k_lv_3; (match p with | (KorePattern.App (KoreApp.App f _ _)) => (pure ([f] ++ inner)) | _ => (pure inner))))
def kayo_references_body : kayo_referencesIn → KayoBody kayo_referencesIn kayo_referencesOut Empty kayo_referencesOut
  | .call_references p => do let v ← __kayo_body_references p; pure (.ret_references v)
def kayo_references_step (r : kayo_referencesIn → Outcome kayo_referencesOut) (s : kayo_referencesIn) := (kayo_references_body s).run r
theorem kayo_references_fuel_mono : FuelMono (runFuel kayo_references_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_references_body)
def __kayo_fn_references_fuel (fuel : Nat) (p : KorePattern) : Outcome (List String) := do
  match ← runFuel kayo_references_step fuel (.call_references p) with
  | .ret_references v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_references := @__kayo_fn_references_fuel
def __kayo_fn_references (p : KorePattern) : Outcome (List String) := __kayo_fn_references_fuel defaultFuel p
end
@[expose] def __kayo_fn_used_symbols (syms : (KayoMap String SymInfo)) (p : KorePattern) : Outcome (KayoMap String SymInfo) :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_references p)); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String SymInfo)); __k_fl_0.foldlM (fun acc n => (if (KayoMap.contains acc n) then (pure acc) else (let __k_scrut_2 := (KayoMap.get syms n); (match __k_scrut_2 with | (Option.some info) => (pure (KayoMap.insert acc n info)) | Option.none => (pure acc))))) __k_fi_1) : KayoBody Unit Unit Empty (KayoMap String SymInfo)).run (fun _ => .timeout)
def __kayo_fn_pattern_scan (sorts : (KayoMap String SortInfo)) (syms : (KayoMap String SymInfo)) (params : (List String)) (nodes : Bool) (p : KorePattern) : Outcome (Bool × Bool) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_used_symbols syms p)); (let «local» := __k_lv_0; (do let __k_t1_1 ← (KayoBody.lift (__kayo_fn_names_ok sorts «local» p)); let __k_t2_2 ← (if nodes then (KayoBody.lift (__kayo_fn_every_node_ok sorts «local» params p)) else pure false); pure (__k_t1_1, __k_t2_2)))) : KayoBody Unit Unit Empty (Bool × Bool)).run (fun _ => .timeout)
def __kayo_fn_module_scan (sig : Sig) (ss : (List KoreSentence)) : Outcome (Bool × Bool) :=
  ((let sorts := (sig).sorts; (let syms := (sig).symbols; (do let __k_fl_2 ← (pure ss); let __k_fi_3 ← (pure (true, true)); __k_fl_2.foldlM (fun __fold_acc_1 __fold_elem_1 => (do let __k_lv_4 ← (pure __fold_acc_1); (let __k_p1_13 := (__k_lv_4).1; let __k_p2_14 := (__k_lv_4).2; (let names := __k_p1_13; (let nodes := __k_p2_14; (let s := __fold_elem_1; (do let __k_fl_6 ← (pure (__kayo_fn_sentence_patterns s)); let __k_fi_7 ← (pure (names, nodes)); __k_fl_6.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_8 ← (pure __fold_acc); (let __k_p1_11 := (__k_lv_8).1; let __k_p2_12 := (__k_lv_8).2; (let n := __k_p1_11; (let k := __k_p2_12; (let p := __fold_elem; (if n then (do let __k_arg_10 ← (KayoLift.kLift (__kayo_fn_sentence_params s)); KayoBody.lift (__kayo_fn_pattern_scan sorts syms __k_arg_10 k p)) else (pure (n, k))))))))) __k_fi_7))))))) __k_fi_3))) : KayoBody Unit Unit Empty (Bool × Bool)).run (fun _ => .timeout)
def __kayo_fn_across_scan (scs : (List (Sig × (List KoreSentence)))) : Outcome (Bool × Bool) :=
  ((do let __k_fl_0 ← (pure scs); let __k_fi_1 ← (pure (true, true)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_10 := (__k_lv_2).1; let __k_p2_11 := (__k_lv_2).2; (let names := __k_p1_10; (let nodes := __k_p2_11; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_8 := (__k_lv_3).1; let __k_p2_9 := (__k_lv_3).2; (let sig := __k_p1_8; (let ss := __k_p2_9; (if names then (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_module_scan sig ss)); (let __k_p1_6 := (__k_lv_4).1; let __k_p2_7 := (__k_lv_4).2; (let n := __k_p1_6; (let k := __k_p2_7; (do let __k_t2_5 ← (if nodes then (pure k) else pure false); pure (n, __k_t2_5)))))) else (pure (names, nodes)))))))))))) __k_fi_1) : KayoBody Unit Unit Empty (Bool × Bool)).run (fun _ => .timeout)
def __kayo_fn_across_names (scs : (List (Sig × (List KoreSentence)))) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_across_scan scs)); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let names := __k_p1_1; (pure names)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_across_partial (scs : (List (Sig × (List KoreSentence)))) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure scs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_10 := (__k_lv_3).1; let __k_p2_11 := (__k_lv_3).2; (let sig := __k_p1_10; (let ss := __k_p2_11; (if acc then (do let __k_fl_4 ← (pure ss); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun a s => (if a then (do let __k_fl_6 ← (pure (__kayo_fn_sentence_patterns s)); let __k_fi_7 ← (pure true); __k_fl_6.foldlM (fun b p => (if b then (do let __k_arg_9 ← (do let __k_arg_8 ← (KayoLift.kLift (__kayo_fn_sentence_params s)); KayoBody.lift (__kayo_fn_infer sig __k_arg_8 p (0 : Int))); pure (__kayo_fn_psort_possible __k_arg_9)) else pure false)) __k_fi_7) else pure false)) __k_fi_5) else pure false))))))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_has_module (mods : (List KoreModule)) (root : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc m => (if acc then pure true else (pure ((__kayo_fn_module_name m) == root)))) __k_fi_1) : Id Bool)
def __kayo_fn_theory_sorted (sig : Sig) (ss : (List KoreSentence)) : Outcome Bool :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_theory_axioms ss)); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_3).1; let __k_p2_6 := (__k_lv_3).2; (let p := __k_p1_5; (if acc then (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_result_of sig p)); pure (__k_cmp_4 != Option.none)) else pure false)))))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_before_start (nmods : (List KoreModule)) (root : String) : Outcome (Option String) :=
  ((if (__kayo_fn_has_module nmods root) then (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_theory_sorted (__kayo_fn_sig_of_module nmods root) (__kayo_fn_scope_sentences nmods root))); if __k_if_0 then (pure Option.none) else (pure (Option.some T751))) else (pure (Option.some T462))) : KayoBody Unit Unit Empty (Option String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_alias_args_written (s : KoreSentence) : Bool :=
  Id.run ((match s with | (KoreSentence.AliasDecl _ _ _ (KoreApp.App _ _ ps) _ _) => (pure ((UInt64.ofNat ((__kayo_fn_formal_vars ps)).length) == (UInt64.ofNat (ps).length))) | _ => (pure true)) : Id Bool)
def __kayo_fn_all_sentences (mods : (List KoreModule)) : (List KoreSentence) :=
  Id.run ((do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure ([] : List KoreSentence)); __k_fl_0.foldlM (fun acc m => (pure (acc ++ (__kayo_fn_module_sentences m)))) __k_fi_1) : Id (List KoreSentence))
@[expose] def __kayo_fn_binary (sig : Sig) (a : KoreApp) : KayoRes Bool :=
  (match a with | (KoreApp.App f _ _) => (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_symbol_arity sig f)); pure (__k_cmp_0 == (Option.some (2 : UInt64)))))
@[expose] def __kayo_fn_instance_ok (sig : Sig) (params : (List String)) (a : KoreApp) : Outcome Bool :=
  ((match a with | (KoreApp.App f ss _) => (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_profile sig f ss)); pure (__k_cmp_0 != Option.none)); if __k_sc_1 then (KayoBody.lift (__kayo_fn_all_sorts_ok sig params ss)) else pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_supported (sig : Sig) (params : (List String)) (a : KoreApp) : Outcome Bool :=
  ((match a with | (KoreApp.App _ _ ps) => (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_binary sig a)); if __k_sc_0 then (pure (decide ((UInt64.ofNat (ps).length) > (0 : UInt64)))) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_instance_ok sig params a)) else pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_all_params_ok (params : (List String)) (ss : (List KoreSort)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc s => (if acc then (KayoBody.lift (__kayo_fn_params_ok params s)) else pure false)) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_env_ok (env : (List (String × KoreSort))) (n : String) (s : KoreSort) : Bool :=
  Id.run ((do let __k_lv_6 ← (do let __k_fl_0 ← (pure env); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let m := __k_p1_4; (let t := __k_p2_5; (match acc with | (Option.some _) => (pure acc) | Option.none => (if (m == n) then (pure (Option.some (t == s))) else (pure Option.none))))))))) __k_fi_1); (let found := __k_lv_6; (match found with | (Option.some ok) => (pure ok) | Option.none => (pure true)))) : Id Bool)
@[expose] section
inductive kayo_binding_okIn where
  | call_binding_ok (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern)
inductive kayo_binding_okOut where
  | ret_binding_ok : Bool → kayo_binding_okOut
abbrev __kayo_req_binding_ok {ε : Type} (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern) : KayoBody kayo_binding_okIn kayo_binding_okOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_binding_ok params env p)) fun
    | .ret_binding_ok v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_binding_ok (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern) : KayoBody kayo_binding_okIn kayo_binding_okOut Empty Bool :=
  (do let __k_sc_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_local_sorts p)); KayoBody.lift (__kayo_fn_all_params_ok params __k_arg_0)); if __k_sc_1 then (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (pure (__kayo_fn_env_ok env n s)) | (KorePattern.SetVar (KoreSetVar.SetVar n s)) => (pure (__kayo_fn_env_ok env n s)) | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) x) => ((__kayo_req_binding_ok params ([(n, s)] ++ env) x)) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) x) => ((__kayo_req_binding_ok params ([(n, s)] ++ env) x)) | (KorePattern.Mu (KoreSetVar.SetVar n s) x) => ((__kayo_req_binding_ok params ([(n, s)] ++ env) x)) | (KorePattern.Nu (KoreSetVar.SetVar n s) x) => ((__kayo_req_binding_ok params ([(n, s)] ++ env) x)) | _ => (do let __k_fl_2 ← (pure (__kayo_fn_children p)); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc c => (if acc then ((__kayo_req_binding_ok params env c)) else pure false)) __k_fi_3)) else pure false)
def kayo_binding_ok_body : kayo_binding_okIn → KayoBody kayo_binding_okIn kayo_binding_okOut Empty kayo_binding_okOut
  | .call_binding_ok params env p => do let v ← __kayo_body_binding_ok params env p; pure (.ret_binding_ok v)
def kayo_binding_ok_step (r : kayo_binding_okIn → Outcome kayo_binding_okOut) (s : kayo_binding_okIn) := (kayo_binding_ok_body s).run r
theorem kayo_binding_ok_fuel_mono : FuelMono (runFuel kayo_binding_ok_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_binding_ok_body)
def __kayo_fn_binding_ok_fuel (fuel : Nat) (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_binding_ok_step fuel (.call_binding_ok params env p) with
  | .ret_binding_ok v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_binding_ok := @__kayo_fn_binding_ok_fuel
def __kayo_fn_binding_ok (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern) : Outcome Bool := __kayo_fn_binding_ok_fuel defaultFuel params env p
end
@[expose] def __kayo_fn_bound (s : KoreSentence) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_sentence_params s)); (let ps := __k_lv_0; (do let __k_sc_4 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_all_params_ok ps (__kayo_fn_decl_sorts s))); if __k_sc_1 then (do let __k_fl_2 ← (pure (__kayo_fn_sentence_patterns s)); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc p => (if acc then (KayoBody.lift (__kayo_fn_binding_ok ps ([] : List (String × KoreSort)) p)) else pure false)) __k_fi_3) else pure false); if __k_sc_4 then (match s with | (KoreSentence.AliasDecl _ _ _ l _ _) => (KayoBody.lift (__kayo_fn_binding_ok ps ([] : List (String × KoreSort)) (KorePattern.App l))) | _ => (pure true)) else pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_has_fold (sig : Sig) (a : KoreApp) : KayoRes Bool :=
  (match a with | (KoreApp.App _ _ ps) => (if (decide ((UInt64.ofNat (ps).length) > (0 : UInt64))) then pure true else (do let __k_nb_0 ← (KayoLift.kLift (__kayo_fn_binary sig a)); pure (!__k_nb_0))))
def __kayo_fn_ordered (seen : (List String)) (ss : (List KoreSentence)) : Bool :=
  Id.run ((do let __k_lv_8 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (false, true)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_6 := (__k_lv_2).1; let __k_p2_7 := (__k_lv_2).2; (let past := __k_p1_6; (let ok := __k_p2_7; (let s := __fold_elem; (match s with | (KoreSentence.Import n _) => (do let __k_t2_5 ← (do let __k_sc_4 ← (if ok then (pure (!past)) else pure false); if __k_sc_4 then (pure (__kayo_fn_has seen n)) else pure false); pure (past, __k_t2_5)) | _ => (pure (true, ok))))))))) __k_fi_1); (let __k_p1_9 := (__k_lv_8).1; let __k_p2_10 := (__k_lv_8).2; (let ok := __k_p2_10; (pure ok)))) : Id Bool)
@[expose] def __kayo_fn_imports_ok (mods : (List KoreModule)) : Bool :=
  Id.run ((do let __k_lv_7 ← (do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure (([] : List String), true)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let seen := __k_p1_5; (let ok := __k_p2_6; (let m := __fold_elem; (do let __k_t2_4 ← (if ok then (pure (__kayo_fn_ordered seen (__kayo_fn_module_sentences m))) else pure false); pure ((seen ++ [(__kayo_fn_module_name m)]), __k_t2_4)))))))) __k_fi_1); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let ok := __k_p2_9; (pure ok)))) : Id Bool)
@[expose] def __kayo_fn_unique_names (mods : (List KoreModule)) : KayoRes Bool :=
  (let ss := (__kayo_fn_all_sentences mods); (do let __k_sc_11 ← (do let __k_sc_5 ← (do let __k_arg_4 ← (do let __k_fl_1 ← (pure mods); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let m := __fold_el_1; (pure (__fold_acc_0 ++ [(__kayo_fn_module_name m)])))) __k_fi_2); pure (__kayo_fn_unique __k_arg_4)); if __k_sc_5 then (do let __k_arg_10 ← (do let __k_fl_6 ← (pure ss); let __k_fi_7 ← (pure ([] : List String)); __k_fl_6.foldlM (fun __fold_acc_2 __fold_el_3 => (let s := __fold_el_3; (let __k_scrut_9 := (__kayo_fn_sentence_name s); (match __k_scrut_9 with | (Option.some __fm_val_4) => (pure (__fold_acc_2 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_2))))) __k_fi_7); pure (__kayo_fn_unique __k_arg_10)) else pure false); if __k_sc_11 then (do let __k_fl_12 ← (pure ss); let __k_fi_13 ← (pure true); __k_fl_12.foldlM (fun acc s => (if acc then (do let __k_arg_14 ← (KayoLift.kLift (__kayo_fn_sentence_params s)); pure (__kayo_fn_unique __k_arg_14)) else pure false)) __k_fi_13) else pure false))
@[expose] def __kayo_fn_surface_checks (mods : (List KoreModule)) (us : (List (Sig × ((List String) × KoreApp)))) : Outcome (Option String) :=
  ((do let __k_if_1 ← (do let __k_nb_0 ← (KayoLift.kLift (__kayo_fn_unique_names mods)); pure (!__k_nb_0)); if __k_if_1 then (pure (Option.some T414)) else (do let __k_if_5 ← (do let __k_nb_4 ← (do let __k_fl_2 ← (pure (__kayo_fn_all_sentences mods)); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc s => (if acc then (KayoBody.lift (__kayo_fn_bound s)) else pure false)) __k_fi_3); pure (!__k_nb_4)); if __k_if_5 then (pure (Option.some T418)) else (if (!(__kayo_fn_imports_ok mods)) then (pure (Option.some T415)) else (let scs := (__kayo_fn_scopes mods); (do let __k_if_8 ← (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_across_decl_sorts scs)); pure (!__k_nb_7)); if __k_if_8 then (pure (Option.some T416)) else (do let __k_if_10 ← (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_across_names scs)); pure (!__k_nb_9)); if __k_if_10 then (pure (Option.some T417)) else (do let __k_if_20 ← (do let __k_nb_19 ← (do let __k_fl_11 ← (pure us); let __k_fi_12 ← (pure true); __k_fl_11.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_14 ← (pure __fold_elem); (let __k_p1_15 := (__k_lv_14).1; let __k_p2_16 := (__k_lv_14).2; (let sig := __k_p1_15; (let __k_p1_17 := (__k_p2_16).1; let __k_p2_18 := (__k_p2_16).2; (let c := __k_p2_18; (if acc then (KayoLift.kLift (__kayo_fn_has_fold sig c)) else pure false)))))))) __k_fi_12); pure (!__k_nb_19)); if __k_if_20 then (pure (Option.some T691)) else (do let __k_if_31 ← (do let __k_nb_30 ← (do let __k_sc_29 ← (do let __k_fl_21 ← (pure us); let __k_fi_22 ← (pure true); __k_fl_21.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_24 ← (pure __fold_elem); (let __k_p1_25 := (__k_lv_24).1; let __k_p2_26 := (__k_lv_24).2; (let sig := __k_p1_25; (let __k_p1_27 := (__k_p2_26).1; let __k_p2_28 := (__k_p2_26).2; (let ps := __k_p1_27; (let c := __k_p2_28; (if acc then (KayoBody.lift (__kayo_fn_instance_ok sig ps c)) else pure false))))))))) __k_fi_22); if __k_sc_29 then (KayoBody.lift (__kayo_fn_across_partial scs)) else pure false); pure (!__k_nb_30)); if __k_if_31 then (pure (Option.some T412)) else (do let __k_if_33 ← (do let __k_nb_32 ← (KayoBody.lift (__kayo_fn_across_alias scs true)); pure (!__k_nb_32)); if __k_if_33 then (pure (Option.some T419)) else (if (!(__kayo_fn_across_alias_body scs)) then (pure (Option.some T751)) else (pure Option.none))))))))))) : KayoBody Unit Unit Empty (Option String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_chainsIn where
  | call_chains (p : KorePattern)
inductive kayo_chainsOut where
  | ret_chains : (List KoreApp) → kayo_chainsOut
abbrev __kayo_req_chains {ε : Type} (p : KorePattern) : KayoBody kayo_chainsIn kayo_chainsOut ε (List KoreApp) :=
  KayoBody.bind (KayoBody.request (.call_chains p)) fun
    | .ret_chains v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_chains (p : KorePattern) : KayoBody kayo_chainsIn kayo_chainsOut Empty (List KoreApp) :=
  (do let __k_lv_3 ← (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (pure ([] : List KoreApp)); __k_fl_0.foldlM (fun acc c => (do let __k_b_2 ← ((__kayo_req_chains c)); pure (acc ++ __k_b_2))) __k_fi_1); (let inner := __k_lv_3; (match p with | (KorePattern.LeftAssoc a) => (pure ([a] ++ inner)) | (KorePattern.RightAssoc a) => (pure ([a] ++ inner)) | _ => (pure inner))))
def kayo_chains_body : kayo_chainsIn → KayoBody kayo_chainsIn kayo_chainsOut Empty kayo_chainsOut
  | .call_chains p => do let v ← __kayo_body_chains p; pure (.ret_chains v)
def kayo_chains_step (r : kayo_chainsIn → Outcome kayo_chainsOut) (s : kayo_chainsIn) := (kayo_chains_body s).run r
theorem kayo_chains_fuel_mono : FuelMono (runFuel kayo_chains_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_chains_body)
def __kayo_fn_chains_fuel (fuel : Nat) (p : KorePattern) : Outcome (List KoreApp) := do
  match ← runFuel kayo_chains_step fuel (.call_chains p) with
  | .ret_chains v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_chains := @__kayo_fn_chains_fuel
def __kayo_fn_chains (p : KorePattern) : Outcome (List KoreApp) := __kayo_fn_chains_fuel defaultFuel p
end
def __kayo_fn_module_uses (table : (KayoMap String Sig)) (m : KoreModule) : Outcome (List (Sig × ((List String) × KoreApp))) :=
  ((do let __k_lv_11 ← (do let __k_fl_0 ← (pure (__kayo_fn_module_sentences m)); let __k_fi_1 ← (pure ([] : List ((List String) × KoreApp))); __k_fl_0.foldlM (fun acc s => (do let __k_b_10 ← (do let __k_fl_2 ← (pure (__kayo_fn_sentence_patterns s)); let __k_fi_3 ← (pure ([] : List ((List String) × KoreApp))); __k_fl_2.foldlM (fun b p => (do let __k_b_9 ← (do let __k_fl_4 ← (KayoBody.lift (__kayo_fn_chains p)); let __k_fi_5 ← (pure ([] : List ((List String) × KoreApp))); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let c := __fold_el_1; (do let __k_e_8 ← (do let __k_t1_7 ← (KayoLift.kLift (__kayo_fn_sentence_params s)); pure (__k_t1_7, c)); pure (__fold_acc_0 ++ [__k_e_8])))) __k_fi_5); pure (b ++ __k_b_9))) __k_fi_3); pure (acc ++ __k_b_10))) __k_fi_1); (let xs := __k_lv_11; (match xs with | [] => (pure ([] : List (Sig × ((List String) × KoreApp)))) | _ => (let __k_scrut_12 := (KayoMap.get table (__kayo_fn_module_name m)); (match __k_scrut_12 with | (Option.some sig) => (do let __k_fl_13 ← (pure xs); let __k_fi_14 ← (pure ([] : List (Sig × ((List String) × KoreApp)))); __k_fl_13.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_15 ← (pure __fold_el_3); (let __k_p1_16 := (__k_lv_15).1; let __k_p2_17 := (__k_lv_15).2; (let ps := __k_p1_16; (let c := __k_p2_17; (pure (__fold_acc_2 ++ [(sig, (ps, c))]))))))) __k_fi_14) | Option.none => (pure ([] : List (Sig × ((List String) × KoreApp))))))))) : KayoBody Unit Unit Empty (List (Sig × ((List String) × KoreApp)))).run (fun _ => .timeout)
@[expose] def __kayo_fn_uses (mods : (List KoreModule)) : Outcome (List (Sig × ((List String) × KoreApp))) :=
  ((let table := (__kayo_fn_sig_table mods); (do let __k_fl_1 ← (pure mods); let __k_fi_2 ← (pure ([] : List (Sig × ((List String) × KoreApp)))); __k_fl_1.foldlM (fun acc m => (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_module_uses table m)); pure (acc ++ __k_b_3))) __k_fi_2)) : KayoBody Unit Unit Empty (List (Sig × ((List String) × KoreApp)))).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_surface (mods : (List KoreModule)) : Outcome (Option P1Outcome) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_uses mods)); (let us := __k_lv_0; (do let __k_if_9 ← (do let __k_fl_1 ← (pure us); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let sig := __k_p1_5; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (let ps := __k_p1_7; (let c := __k_p2_8; (if acc then (KayoBody.lift (__kayo_fn_supported sig ps c)) else pure false))))))))) __k_fi_2); if __k_if_9 then (pure Option.none) else (do let __k_scrut_10 ← (KayoBody.lift (__kayo_fn_surface_checks mods us)); (match __k_scrut_10 with | (Option.some code) => (pure (Option.some (P1Outcome.Refuse code))) | Option.none => (pure (Option.some (P1Outcome.Unsupported ASSOC_UNSUPPORTED)))))))) : KayoBody Unit Unit Empty (Option P1Outcome)).run (fun _ => .timeout)
def __kayo_fn_alias_checks (scs : (List (Sig × (List KoreSentence)))) : Outcome (Option String) :=
  ((do let __k_if_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_across_alias scs false)); pure (!__k_nb_0)); if __k_if_1 then (pure (Option.some T419)) else (if (!(__kayo_fn_across_alias_body scs)) then (pure (Option.some T751)) else (pure Option.none))) : KayoBody Unit Unit Empty (Option String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_definition_checks (mods : (List KoreModule)) : Outcome (Option String) :=
  ((if ((UInt64.ofNat (mods).length) == (0 : UInt64)) then (pure (Option.some EMPTY_DEFINITION)) else (do let __k_if_1 ← (do let __k_nb_0 ← (KayoLift.kLift (__kayo_fn_unique_names mods)); pure (!__k_nb_0)); if __k_if_1 then (pure (Option.some T414)) else (do let __k_if_5 ← (do let __k_nb_4 ← (do let __k_fl_2 ← (pure (__kayo_fn_all_sentences mods)); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc s => (if acc then (KayoBody.lift (__kayo_fn_bound s)) else pure false)) __k_fi_3); pure (!__k_nb_4)); if __k_if_5 then (pure (Option.some T418)) else (if (!(__kayo_fn_imports_ok mods)) then (pure (Option.some T415)) else (let scs := (__kayo_fn_scopes mods); (do let __k_if_8 ← (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_across_decl_sorts scs)); pure (!__k_nb_7)); if __k_if_8 then (pure (Option.some T416)) else (do let __k_lv_9 ← (KayoBody.lift (__kayo_fn_across_scan scs)); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let names := __k_p1_10; (let nodes := __k_p2_11; (if (!names) then (pure (Option.some T417)) else (if (!nodes) then (pure (Option.some T412)) else (KayoBody.lift (__kayo_fn_alias_checks scs)))))))))))))) : KayoBody Unit Unit Empty (Option String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_nested_pastIn where
  | call_nested_past (p : KorePattern) (room : Int)
inductive kayo_nested_pastOut where
  | ret_nested_past : Bool → kayo_nested_pastOut
abbrev __kayo_req_nested_past {ε : Type} (p : KorePattern) (room : Int) : KayoBody kayo_nested_pastIn kayo_nested_pastOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_nested_past p room)) fun
    | .ret_nested_past v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_nested_past (p : KorePattern) (room : Int) : KayoBody kayo_nested_pastIn kayo_nested_pastOut Empty Bool :=
  (if (decide (room <= (0 : Int))) then pure true else (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub room (1 : Int))); (__kayo_req_nested_past x __k_arg_2)))) __k_fi_1))
def kayo_nested_past_body : kayo_nested_pastIn → KayoBody kayo_nested_pastIn kayo_nested_pastOut Empty kayo_nested_pastOut
  | .call_nested_past p room => do let v ← __kayo_body_nested_past p room; pure (.ret_nested_past v)
def kayo_nested_past_step (r : kayo_nested_pastIn → Outcome kayo_nested_pastOut) (s : kayo_nested_pastIn) := (kayo_nested_past_body s).run r
theorem kayo_nested_past_fuel_mono : FuelMono (runFuel kayo_nested_past_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_nested_past_body)
def __kayo_fn_nested_past_fuel (fuel : Nat) (p : KorePattern) (room : Int) : Outcome Bool := do
  match ← runFuel kayo_nested_past_step fuel (.call_nested_past p room) with
  | .ret_nested_past v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_nested_past := @__kayo_fn_nested_past_fuel
def __kayo_fn_nested_past (p : KorePattern) (room : Int) : Outcome Bool := __kayo_fn_nested_past_fuel defaultFuel p room
end
def __kayo_fn_sentence_nested_past (s : KoreSentence) (room : Int) : Outcome Bool :=
  ((match s with | (KoreSentence.AliasDecl _ _ _ _ p _) => (KayoBody.lift (__kayo_fn_nested_past p room)) | (KoreSentence.Axiom _ p _) => (KayoBody.lift (__kayo_fn_nested_past p room)) | (KoreSentence.Claim _ p _) => (KayoBody.lift (__kayo_fn_nested_past p room)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_definition (attrs : (List KoreApp)) (mods : (List KoreModule)) : Outcome (Except P1Outcome (List KoreModule)) :=
  ((do let __k_if_2 ← (do let __k_fl_0 ← (pure (__kayo_fn_all_sentences mods)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (KayoBody.lift (__kayo_fn_sentence_nested_past s MAX_NESTING)))) __k_fi_1); if __k_if_2 then (pure (Except.error (P1Outcome.Unsupported NESTING))) else (do let __k_scrut_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_definition_fault attrs mods)); pure (__kayo_fn_fault_code __k_arg_3)); (match __k_scrut_4 with | (Option.some code) => (pure (Except.error (P1Outcome.Refuse code))) | Option.none => (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_check_surface mods)); (match __k_scrut_5 with | (Option.some stop) => (pure (Except.error stop)) | Option.none => (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_definition_empty_chain mods)); if __k_if_6 then (pure (Except.error (P1Outcome.Refuse T691))) else (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_norm_modules mods)); (let nmods := __k_lv_7; (do let __k_scrut_8 ← (KayoBody.lift (__kayo_fn_definition_checks nmods)); (match __k_scrut_8 with | (Option.some code) => (pure (Except.error (P1Outcome.Refuse code))) | Option.none => (do let __k_if_12 ← (do let __k_nb_11 ← (do let __k_fl_9 ← (pure (__kayo_fn_all_sentences mods)); let __k_fi_10 ← (pure true); __k_fl_9.foldlM (fun acc s => (if acc then (pure (__kayo_fn_alias_args_written s)) else pure false)) __k_fi_10); pure (!__k_nb_11)); if __k_if_12 then (pure (Except.error (P1Outcome.Refuse T419))) else (pure (Except.ok nmods))))))))))))) : KayoBody Unit Unit Empty (Except P1Outcome (List KoreModule))).run (fun _ => .timeout)
@[expose] def __kayo_fn_start_ok (sig : Sig) (p : KorePattern) : Outcome Bool :=
  ((do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_binding_ok ([] : List String) ([] : List (String × KoreSort)) p)); if __k_sc_0 then (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_infer sig ([] : List String) p (0 : Int))); pure (__kayo_fn_psort_possible __k_arg_1)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_start (sig : Sig) (p : KorePattern) : Outcome (Option P1Outcome) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_chains p)); (let cs := __k_lv_0; (do let __k_if_4 ← (do let __k_fl_1 ← (pure cs); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc c => (do let __k_sc_3 ← (if acc then (KayoLift.kLift (__kayo_fn_has_fold sig c)) else pure false); if __k_sc_3 then (KayoBody.lift (__kayo_fn_instance_ok sig ([] : List String) c)) else pure false)) __k_fi_2); if __k_if_4 then (do let __k_if_7 ← (do let __k_fl_5 ← (pure cs); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc c => (if acc then (KayoLift.kLift (__kayo_fn_binary sig c)) else pure false)) __k_fi_6); if __k_if_7 then (pure Option.none) else (do let __k_if_8 ← (KayoBody.lift (__kayo_fn_start_ok sig p)); if __k_if_8 then (pure (Option.some (P1Outcome.Unsupported ASSOC_UNSUPPORTED))) else (pure (Option.some (P1Outcome.Refuse T463))))) else (pure (Option.some (P1Outcome.Refuse T463)))))) : KayoBody Unit Unit Empty (Option P1Outcome)).run (fun _ => .timeout)
@[expose] section
inductive kayo_no_outsideIn where
  | call_no_outside (sig : Sig) (p : KorePattern)
inductive kayo_no_outsideOut where
  | ret_no_outside : Bool → kayo_no_outsideOut
abbrev __kayo_req_no_outside {ε : Type} (sig : Sig) (p : KorePattern) : KayoBody kayo_no_outsideIn kayo_no_outsideOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_no_outside sig p)) fun
    | .ret_no_outside v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_no_outside (sig : Sig) (p : KorePattern) : KayoBody kayo_no_outsideIn kayo_no_outsideOut Empty Bool :=
  (do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_outside_domain sig p)); pure (!__k_nb_0)); if __k_sc_1 then (do let __k_fl_2 ← (pure (__kayo_fn_children p)); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc c => (if acc then ((__kayo_req_no_outside sig c)) else pure false)) __k_fi_3) else pure false)
def kayo_no_outside_body : kayo_no_outsideIn → KayoBody kayo_no_outsideIn kayo_no_outsideOut Empty kayo_no_outsideOut
  | .call_no_outside sig p => do let v ← __kayo_body_no_outside sig p; pure (.ret_no_outside v)
def kayo_no_outside_step (r : kayo_no_outsideIn → Outcome kayo_no_outsideOut) (s : kayo_no_outsideIn) := (kayo_no_outside_body s).run r
theorem kayo_no_outside_fuel_mono : FuelMono (runFuel kayo_no_outside_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_no_outside_body)
def __kayo_fn_no_outside_fuel (fuel : Nat) (sig : Sig) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_no_outside_step fuel (.call_no_outside sig p) with
  | .ret_no_outside v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_no_outside := @__kayo_fn_no_outside_fuel
def __kayo_fn_no_outside (sig : Sig) (p : KorePattern) : Outcome Bool := __kayo_fn_no_outside_fuel defaultFuel sig p
end
@[expose] def __kayo_fn_domain_ok (sig : Sig) (ss : (List KoreSentence)) (reading : (Option String)) (start : KorePattern) : Outcome Bool :=
  ((if (reading != (Option.some "not-valid")) then (pure true) else (do let __k_lv_3 ← (do let __k_b_2 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc s => (pure (acc ++ (__kayo_fn_sentence_patterns s)))) __k_fi_1); pure ([start] ++ __k_b_2)); (let written := __k_lv_3; (do let __k_fl_4 ← (pure written); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun acc p => (if acc then (KayoBody.lift (__kayo_fn_no_outside sig p)) else pure false)) __k_fi_5)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_pattern_ok (sig : Sig) (params : (List String)) (p : KorePattern) : Outcome Bool :=
  ((do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_binding_ok params ([] : List (String × KoreSort)) p)); if __k_sc_0 then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_checked (sig).sorts (sig).symbols params p)); pure (__k_cmp_1 != Option.none)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_disjoint (p : KorePattern) (q : KorePattern) (body : KorePattern) : Bool :=
  Id.run ((match body with | (KorePattern.Not _ (KorePattern.And _ (a :: [b]))) => (do let __k_sc_0 ← (if (a == p) then (pure (b == q)) else pure false); if __k_sc_0 then pure true else (if (a == q) then (pure (b == p)) else pure false)) | _ => (pure false)) : Id Bool)
def __kayo_fn_any_disjoint (bodies : (List KorePattern)) (p : KorePattern) (q : KorePattern) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure bodies); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc f => (if acc then pure true else (pure (__kayo_fn_disjoint p q f)))) __k_fi_1) : Id Bool)
def __kayo_fn_one (p : KorePattern) (body : KorePattern) : Bool :=
  Id.run ((match body with | (KorePattern.Exists _ (KoreElemVar.ElemVar xn xs) (KorePattern.Equals _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar yn ys)) q)) => (do let __k_sc_0 ← (if (xn == yn) then (pure (xs == ys)) else pure false); if __k_sc_0 then (pure (p == q)) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_any_one (bodies : (List KorePattern)) (p : KorePattern) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure bodies); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc f => (if acc then pure true else (pure (__kayo_fn_one p f)))) __k_fi_1) : Id Bool)
def __kayo_fn_constant (p : KorePattern) : Bool :=
  (match p with | (KorePattern.App (KoreApp.App _ _ [])) => true | _ => false)
@[expose] def __kayo_fn_priority_differs (ss : (List KoreSentence)) (mode : KoreMode) (rs : (List KoreReading)) (start : KorePattern) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_lookup_reading mode rs "priority-not-a-numeral")); (let numeral := __k_lv_0; (if (numeral != (Option.some "nonnegative-numeral-else-unstated")) then (pure false) else (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_theory_axioms ss)); (let fs := __k_lv_1; (do let __k_lv_7 ← (do let __k_fl_2 ← (pure fs); let __k_fi_3 ← (pure ([] : List KorePattern)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_4 ← (pure __fold_el_1); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let p := __k_p1_5; (pure (__fold_acc_0 ++ [p])))))) __k_fi_3); (let bodies := __k_lv_7; (do let __k_lv_14 ← (do let __k_fl_8 ← (pure fs); let __k_fi_9 ← (pure ([] : List (KorePattern × (KorePattern × (List KoreApp))))); __k_fl_8.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_10 ← (pure __fold_el_3); (let __k_p1_12 := (__k_lv_10).1; let __k_p2_13 := (__k_lv_10).2; (let p := __k_p1_12; (let attrs := __k_p2_13; (do let __k_scrut_11 ← (match p with | (KorePattern.Rewrites _ l r) => (pure (Option.some (l, (r, attrs)))) | _ => (pure Option.none)); (match __k_scrut_11 with | (Option.some __fm_val_4) => (pure (__fold_acc_2 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_2)))))))) __k_fi_9); (let rules := __k_lv_14; (match rules with | ((a, (b, r)) :: [(a2, (c, t))]) => (do let __k_lv_15 ← (KayoLift.kLift (__kayo_fn_lookup_reading mode rs "rule-with-two-priorities")); (let multiple := __k_lv_15; (do let __k_lv_16 ← (KayoLift.kLift (__kayo_fn_lookup_reading mode rs "rule-owise-beside-priority")); (let owise := __k_lv_16; (do let __k_lv_18 ← (do let __k_cmp_17 ← (KayoBody.lift (__kayo_fn_resolve_priority numeral multiple owise r)); pure (__k_cmp_17 != Option.none)); (let known_r := __k_lv_18; (do let __k_lv_20 ← (do let __k_cmp_19 ← (KayoBody.lift (__kayo_fn_resolve_priority numeral multiple owise t)); pure (__k_cmp_19 != Option.none)); (let known_t := __k_lv_20; (do let __k_if_25 ← (do let __k_nb_24 ← (do let __k_sc_22 ← (do let __k_sc_21 ← (KayoBody.lift (__kayo_fn_unstated r)); if __k_sc_21 then (pure known_t) else pure false); if __k_sc_22 then pure true else (do let __k_sc_23 ← (KayoBody.lift (__kayo_fn_unstated t)); if __k_sc_23 then (pure known_r) else pure false)); pure (!__k_nb_24)); if __k_if_25 then (pure false) else (do let __k_sc_35 ← (do let __k_sc_34 ← (do let __k_sc_33 ← (do let __k_sc_29 ← (do let __k_sc_28 ← (do let __k_sc_27 ← (do let __k_sc_26 ← (if (a == start) then (pure (a == a2)) else pure false); if __k_sc_26 then (pure (a != b)) else pure false); if __k_sc_27 then (pure (a != c)) else pure false); if __k_sc_28 then (pure (b != c)) else pure false); if __k_sc_29 then (do let __k_fl_30 ← (pure [a, b, c]); let __k_fi_31 ← (pure true); __k_fl_30.foldlM (fun acc p => (do let __k_sc_32 ← (if acc then (pure (__kayo_fn_constant p)) else pure false); if __k_sc_32 then (pure (__kayo_fn_any_one bodies p)) else pure false)) __k_fi_31) else pure false); if __k_sc_33 then (pure (__kayo_fn_any_disjoint bodies a b)) else pure false); if __k_sc_34 then (pure (__kayo_fn_any_disjoint bodies a c)) else pure false); if __k_sc_35 then (pure (__kayo_fn_any_disjoint bodies b c)) else pure false)))))))))) | _ => (pure false))))))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_alias_dependencies (ss : (List KoreSentence)) : Outcome (List (String × (List String))) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List (String × (List String)))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_5 ← (match s with | (KoreSentence.AliasDecl (KoreHead.Head n _) _ _ _ rhs _) => (do let __k_arg_4 ← (do let __k_t2_3 ← (KayoBody.lift (__kayo_fn_references rhs)); pure (n, __k_t2_3)); pure (Option.some __k_arg_4)) | _ => (pure Option.none)); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : KayoBody Unit Unit Empty (List (String × (List String)))).run (fun _ => .timeout)
def __kayo_fn_next_live (ds : (List (String × (List String)))) (live : (List String)) : (List String) :=
  Id.run ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure live); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc n => (pure (KayoSet.insert acc n))) __k_fi_1); (let alive := __k_lv_2; (do let __k_fl_3 ← (pure ds); let __k_fi_4 ← (pure ([] : List String)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_5 ← (pure __fold_el_1); (let __k_p1_10 := (__k_lv_5).1; let __k_p2_11 := (__k_lv_5).2; (let n := __k_p1_10; (let refs := __k_p2_11; (do let __k_scrut_9 ← (do let __k_if_8 ← (do let __k_fl_6 ← (pure refs); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc r => (if acc then pure true else (pure (KayoSet.contains alive r)))) __k_fi_7); if __k_if_8 then (pure (Option.some n)) else (pure Option.none)); (match __k_scrut_9 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0)))))))) __k_fi_4))) : Id (List String))
def __kayo_fn_survive (ds : (List (String × (List String)))) (live : (List String)) (rounds : UInt64) : KayoRes (List String) :=
  (do let __raw ← (pure rounds); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (do let __k_if_0 ← (if (rounds == (0 : UInt64)) then pure true else (pure ((UInt64.ofNat (live).length) == (0 : UInt64)))); if __k_if_0 then (pure live) else (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub rounds (1 : UInt64))); (if __lt : 0 ≤ KayoMeasure.kMeasure __k_arg_1 ∧ KayoMeasure.kMeasure __k_arg_1 < KayoMeasure.kMeasure rounds then KayoLift.kLift (__kayo_fn_survive ds (__kayo_fn_next_live ds live) __k_arg_1) else KayoLift.kRefuse (if KayoMeasure.kMeasure __k_arg_1 < 0 then "decreases-negative" else "decreases-not-decreasing")))))
termination_by (KayoMeasure.kMeasure rounds).toNat
decreasing_by all_goals first | omega | simp [KayoMeasure.kMeasure]
@[expose] def __kayo_fn_recursive_aliases (ss : (List KoreSentence)) : Outcome (List String) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_alias_dependencies ss)); (let ds := __k_lv_0; (do let __k_arg_6 ← (do let __k_fl_1 ← (pure ds); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let n := __k_p1_4; (pure (__fold_acc_0 ++ [n])))))) __k_fi_2); KayoLift.kLift (__kayo_fn_survive ds __k_arg_6 (UInt64.ofNat (ds).length))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_terminating (ss : (List KoreSentence)) (reading : (Option String)) (start : KorePattern) : Outcome Bool :=
  ((if (reading != (Option.some "undefined")) then (pure true) else (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_recursive_aliases ss)); (let bad := __k_lv_0; (do let __k_lv_7 ← (do let __k_b_6 ← (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_theory_axioms ss)); let __k_fi_2 ← (pure ([] : List KorePattern)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let p := __k_p1_4; (pure (__fold_acc_0 ++ [p])))))) __k_fi_2); pure ([start] ++ __k_b_6)); (let written := __k_lv_7; (if ((UInt64.ofNat (bad).length) == (0 : UInt64)) then pure true else (do let __k_fl_8 ← (pure written); let __k_fi_9 ← (pure true); __k_fl_8.foldlM (fun acc p => (if acc then (do let __k_fl_10 ← (KayoBody.lift (__kayo_fn_references p)); let __k_fi_11 ← (pure true); __k_fl_10.foldlM (fun a n => (if a then (pure (!(__kayo_fn_has bad n))) else pure false)) __k_fi_11) else pure false)) __k_fi_9))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_request_checks (mods : (List KoreModule)) (root : String) (mode : KoreMode) (rs : (List KoreReading)) (start : KorePattern) : Outcome (Option String) :=
  ((if (!(__kayo_fn_has_module mods root)) then (pure (Option.some T462)) else (let sig := (__kayo_fn_sig_of_module mods root); (let ss := (__kayo_fn_scope_sentences mods root); (do let __k_if_3 ← (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_theory_sorted sig ss)); pure (!__k_nb_2)); if __k_if_3 then (pure (Option.some T751)) else (do let __k_if_5 ← (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_pattern_ok sig ([] : List String) start)); pure (!__k_nb_4)); if __k_if_5 then (pure (Option.some T463)) else (do let __k_if_8 ← (do let __k_nb_7 ← (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_lookup_reading mode rs "recursive-alias-application")); KayoBody.lift (__kayo_fn_terminating ss __k_arg_6 start)); pure (!__k_nb_7)); if __k_if_8 then (pure (Option.some T481)) else (do let __k_if_9 ← (KayoBody.lift (__kayo_fn_priority_differs ss mode rs start)); if __k_if_9 then (pure (Option.some T409)) else (do let __k_if_12 ← (do let __k_nb_11 ← (do let __k_arg_10 ← (KayoLift.kLift (__kayo_fn_lookup_reading mode rs "dv-outside-domain")); KayoBody.lift (__kayo_fn_domain_ok sig ss __k_arg_10 start)); pure (!__k_nb_11)); if __k_if_12 then (pure (Option.some T815)) else (pure Option.none))))))))) : KayoBody Unit Unit Empty (Option String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_written_readings (rs : (List KoreReading)) : Outcome (List KoreReading) :=
  ((do let __k_fl_0 ← (pure rs); let __k_fi_1 ← (pure ([] : List KoreReading)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let r := __fold_el_1; (do let __k_e_7 ← (match r with | (KoreReading.Reading k v) => (do let __k_ca_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_print_lit k)); KayoLift.kLift (__kayo_fn_lit_body __k_arg_3)); let __k_ca_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_print_lit v)); KayoLift.kLift (__kayo_fn_lit_body __k_arg_5)); pure (KoreReading.Reading __k_ca_4 __k_ca_6))); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_1) : KayoBody Unit Unit Empty (List KoreReading)).run (fun _ => .timeout)
@[expose] def __kayo_fn_admit_request (root : String) (mode : KoreMode) (raw : (List KoreReading)) (start : KorePattern) (attrs : (List KoreApp)) (mods : (List KoreModule)) : Outcome (Except P1Outcome Admitted) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_written_readings raw)); (let rs := __k_lv_0; (do let __k_scrut_2 ← (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_nested_past start MAX_NESTING)); if __k_if_1 then (pure (Except.error (P1Outcome.Unsupported NESTING))) else (KayoBody.lift (__kayo_fn_check_definition attrs mods))); (match __k_scrut_2 with | (Except.error stop) => (pure (Except.error stop)) | (Except.ok nmods) => (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_before_start nmods root)); (match __k_scrut_3 with | (Option.some code) => (pure (Except.error (P1Outcome.Refuse code))) | Option.none => (do let __k_scrut_5 ← (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_pat_fault start)); pure (__kayo_fn_fault_code __k_arg_4)); (match __k_scrut_5 with | (Option.some code) => (pure (Except.error (P1Outcome.Refuse code))) | Option.none => (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_check_start (__kayo_fn_sig_of_module nmods root) start)); (match __k_scrut_6 with | (Option.some stop) => (pure (Except.error stop)) | Option.none => (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_norm_pat start)); (let nstart := __k_lv_7; (do let __k_scrut_8 ← (KayoBody.lift (__kayo_fn_request_checks nmods root mode rs nstart)); (match __k_scrut_8 with | (Option.some code) => (pure (Except.error (P1Outcome.Refuse code))) | Option.none => (if (!(__kayo_fn_accepts_readings rs)) then (pure (Except.error (P1Outcome.Unsupported READINGS_INADMISSIBLE))) else (pure (Except.ok (Admitted.Admitted nmods nstart rs)))))))))))))))))) : KayoBody Unit Unit Empty (Except P1Outcome Admitted)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_request (root : String) (mode : KoreMode) (raw : (List KoreReading)) (start : KorePattern) (attrs : (List KoreApp)) (mods : (List KoreModule)) : Outcome P1Outcome :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_admit_request root mode raw start attrs mods)); (match __k_scrut_0 with | (Except.error stop) => (pure stop) | (Except.ok (Admitted.Admitted _ nstart _)) => (do let __k_ca_2 ← (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_print_pat nstart)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "valid-request:" root) ":") __k_b_1)); pure (P1Outcome.Accept __k_ca_2)))) : KayoBody Unit Unit Empty P1Outcome).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_doc (doc : KoreDoc) : Outcome P1Outcome :=
  ((match doc with | (KoreDoc.Def attrs mods) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_check_definition attrs mods)); (match __k_scrut_0 with | (Except.error stop) => (pure stop) | (Except.ok _) => (pure (P1Outcome.Accept "valid-def")))) | (KoreDoc.Request root mode rs start attrs mods) => (KayoBody.lift (__kayo_fn_check_request root mode rs start attrs mods))) : KayoBody Unit Unit Empty P1Outcome).run (fun _ => .timeout)

end KayoSpec
