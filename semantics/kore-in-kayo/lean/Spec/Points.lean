module
public import Spec.PointsDecls
public import Spec.PointsCmp
public import Spec.PointsCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Helpers
public import Spec.Signature
public import Spec.Domain
public import Spec.Theory
public import Spec.Hooks
public import Spec.Conditional
public import Spec.Eval
public import Spec.BuiltinsInt
public import Spec.Values
public import Spec.HookViews

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_sort_attrs (ss : (List KoreSentence)) (r : KoreSort) : (List KoreApp) :=
  Id.run ((match r with | (KoreSort.App n []) => (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KoreApp)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SortDecl m _ attrs) => (if (m == n) then (pure attrs) else (pure acc)) | (KoreSentence.HookedSortDecl m _ attrs) => (if (m == n) then (pure attrs) else (pure acc)) | _ => (pure acc))) __k_fi_1) | _ => (pure ([] : List KoreApp))) : Id (List KoreApp))
def __kayo_fn_array_text (t : Text) : (List String) :=
  Id.run ((do let __k_if_3 ← (do let __k_fl_0 ← (pure (t).ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head _ []) (l :: (n :: [(KoreSort.App "SortKItem" [])])) (KoreSort.App "SortArray" []) attrs) => (do let __k_sc_2 ← (if (__kayo_fn_has_attr attrs "constructor") then (pure (__kayo_fn_has_attr (__kayo_fn_sort_attrs (t).ss l) "hook")) else pure false); if __k_sc_2 then (pure (__kayo_fn_has_attr (__kayo_fn_sort_attrs (t).ss n) "hook")) else pure false) | _ => (pure false)))) __k_fi_1); if __k_if_3 then (pure [T764]) else (pure ([] : List String))) : Id (List String))
def __kayo_fn_attrs_of (t : Text) (f : String) : (List KoreApp) :=
  Id.run ((do let __k_fl_0 ← (pure (t).ss); let __k_fi_1 ← (pure ([] : List KoreApp)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head g _) _ _ attrs) => (if (f == g) then (pure attrs) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id (List KoreApp))
@[expose] section
inductive kayo_equation_headIn where
  | call_equation_head (p : KorePattern)
inductive kayo_equation_headOut where
  | ret_equation_head : (Option String) → kayo_equation_headOut
abbrev __kayo_req_equation_head {ε : Type} (p : KorePattern) : KayoBody kayo_equation_headIn kayo_equation_headOut ε (Option String) :=
  KayoBody.bind (KayoBody.request (.call_equation_head p)) fun
    | .ret_equation_head v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_equation_head (p : KorePattern) : KayoBody kayo_equation_headIn kayo_equation_headOut Empty (Option String) :=
  (match p with | (KorePattern.Implies _ _ x) => ((__kayo_req_equation_head x)) | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f _ _)) _) => (pure (Option.some f)) | _ => (pure Option.none))
def kayo_equation_head_body : kayo_equation_headIn → KayoBody kayo_equation_headIn kayo_equation_headOut Empty kayo_equation_headOut
  | .call_equation_head p => do let v ← __kayo_body_equation_head p; pure (.ret_equation_head v)
def kayo_equation_head_step (r : kayo_equation_headIn → Outcome kayo_equation_headOut) (s : kayo_equation_headIn) := (kayo_equation_head_body s).run r
theorem kayo_equation_head_fuel_mono : FuelMono (runFuel kayo_equation_head_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_equation_head_body)
def __kayo_fn_equation_head_fuel (fuel : Nat) (p : KorePattern) : Outcome (Option String) := do
  match ← runFuel kayo_equation_head_step fuel (.call_equation_head p) with
  | .ret_equation_head v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_equation_head := @__kayo_fn_equation_head_fuel
def __kayo_fn_equation_head (p : KorePattern) : Outcome (Option String) := __kayo_fn_equation_head_fuel defaultFuel p
end
def __kayo_fn_heads_with (t : Text) (attr : String) : Outcome (List String) :=
  ((do let __k_fl_0 ← (pure (t).bodies); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_2 ← (pure __fold_el_1); (let __k_p1_4 := (__k_lv_2).1; let __k_p2_5 := (__k_lv_2).2; (let body := __k_p1_4; (let attrs := __k_p2_5; (do let __k_scrut_3 ← (if (__kayo_fn_has_attr attrs attr) then (KayoBody.lift (__kayo_fn_equation_head body)) else (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0)))))))) __k_fi_1) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_beside_owise (t : Text) : Outcome (List String) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_heads_with t "owise")); (let last := __k_lv_0; (do let __k_if_3 ← (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_heads_with t "non-executable")); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc f => (if acc then pure true else (pure (__kayo_fn_has last f)))) __k_fi_2); if __k_if_3 then (pure [T214]) else (pure ([] : List String))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_calls_symbolIn where
  | call_calls_symbol (f : String) (p : KorePattern)
inductive kayo_calls_symbolOut where
  | ret_calls_symbol : Bool → kayo_calls_symbolOut
abbrev __kayo_req_calls_symbol {ε : Type} (f : String) (p : KorePattern) : KayoBody kayo_calls_symbolIn kayo_calls_symbolOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_calls_symbol f p)) fun
    | .ret_calls_symbol v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_calls_symbol (f : String) (p : KorePattern) : KayoBody kayo_calls_symbolIn kayo_calls_symbolOut Empty Bool :=
  (do let __k_sc_0 ← (match p with | (KorePattern.App (KoreApp.App g _ _)) => (pure (f == g)) | _ => (pure false)); if __k_sc_0 then pure true else (do let __k_fl_1 ← (pure (__kayo_fn_children p)); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_calls_symbol f x)))) __k_fi_2))
def kayo_calls_symbol_body : kayo_calls_symbolIn → KayoBody kayo_calls_symbolIn kayo_calls_symbolOut Empty kayo_calls_symbolOut
  | .call_calls_symbol f p => do let v ← __kayo_body_calls_symbol f p; pure (.ret_calls_symbol v)
def kayo_calls_symbol_step (r : kayo_calls_symbolIn → Outcome kayo_calls_symbolOut) (s : kayo_calls_symbolIn) := (kayo_calls_symbol_body s).run r
theorem kayo_calls_symbol_fuel_mono : FuelMono (runFuel kayo_calls_symbol_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_calls_symbol_body)
def __kayo_fn_calls_symbol_fuel (fuel : Nat) (f : String) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_calls_symbol_step fuel (.call_calls_symbol f p) with
  | .ret_calls_symbol v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_calls_symbol := @__kayo_fn_calls_symbol_fuel
def __kayo_fn_calls_symbol (f : String) (p : KorePattern) : Outcome Bool := __kayo_fn_calls_symbol_fuel defaultFuel f p
end
def __kayo_fn_calls_hook (t : Text) (key : String) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (t).hooked); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc h => (if acc then pure true else (if ((h).key == key) then (do let __k_fl_2 ← (pure (t).rules); let __k_fi_3 ← (KayoBody.lift (__kayo_fn_calls_symbol (h).name (t).start)); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let r := __k_p2_7; (if b then pure true else (KayoBody.lift (__kayo_fn_calls_symbol (h).name r)))))))) __k_fi_3) else pure false))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_doubly_marked (t : Text) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (t).ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Rewrites _ _ _) attrs) => (if (__kayo_fn_has_attr attrs "owise") then (do let __k_cmp_7 ← (do let __k_w0_6 ← (do let __k_l_5 ← (do let __k_fl_2 ← (pure attrs); let __k_fi_3 ← (pure ([] : List KoreApp)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (if ((__kayo_fn_app_name a) == "priority") then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_3); pure (UInt64.ofNat (__k_l_5).length)); pure (Int.ofNat __k_w0_6.toNat)); pure (decide (__k_cmp_7 >= (2 : Int)))) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_beside_points (t : Text) (ids : (List String)) : Outcome (List String) :=
  ((do let __k_lv_1 ← (do let __k_if_0 ← (if (__kayo_fn_has ids T802) then (KayoBody.lift (__kayo_fn_calls_hook t "STRING.chr")) else pure false); if __k_if_0 then (pure [T712]) else (pure ([] : List String))); (let chars := __k_lv_1; (do let __k_lv_3 ← (do let __k_if_2 ← (if (__kayo_fn_has ids T410) then (pure (__kayo_fn_doubly_marked t)) else pure false); if __k_if_2 then (pure [T424]) else (pure ([] : List String))); (let marks := __k_lv_3; (do let __k_lv_8 ← (do let __k_if_7 ← (do let __k_sc_4 ← (if (__kayo_fn_has ids T176) then (pure ((t).rules != ([] : List (KorePattern × KorePattern)))) else pure false); if __k_sc_4 then (do let __k_fl_5 ← (pure (t).hooked); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc h => (if acc then pure true else (if ((h).key == "STRING.countAllOccurrences") then (pure (!(__kayo_fn_has_attr (h).attrs "functional"))) else pure false))) __k_fi_6) else pure false); if __k_if_7 then (pure [T03]) else (pure ([] : List String))); (let needle := __k_lv_8; (do let __k_lv_10 ← (do let __k_if_9 ← (if (__kayo_fn_has ids T710) then (KayoBody.lift (__kayo_fn_calls_symbol "kseq" (t).start)) else pure false); if __k_if_9 then (pure [T104, T396]) else (pure ([] : List String))); (let sequence := __k_lv_10; (pure (sequence ++ (chars ++ (marks ++ needle)))))))))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_call_countIn where
  | call_call_count (f : String) (p : KorePattern)
inductive kayo_call_countOut where
  | ret_call_count : Int → kayo_call_countOut
abbrev __kayo_req_call_count {ε : Type} (f : String) (p : KorePattern) : KayoBody kayo_call_countIn kayo_call_countOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_call_count f p)) fun
    | .ret_call_count v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_call_count (f : String) (p : KorePattern) : KayoBody kayo_call_countIn kayo_call_countOut Empty Int :=
  (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (match p with | (KorePattern.App (KoreApp.App g _ _)) => (if (f == g) then (pure (1 : Int)) else (pure (0 : Int))) | _ => (pure (0 : Int))); __k_fl_0.foldlM (fun acc x => (do let __k_b_2 ← ((__kayo_req_call_count f x)); KayoLift.kLift (KayoInt.kAdd acc __k_b_2))) __k_fi_1)
def kayo_call_count_body : kayo_call_countIn → KayoBody kayo_call_countIn kayo_call_countOut Empty kayo_call_countOut
  | .call_call_count f p => do let v ← __kayo_body_call_count f p; pure (.ret_call_count v)
def kayo_call_count_step (r : kayo_call_countIn → Outcome kayo_call_countOut) (s : kayo_call_countIn) := (kayo_call_count_body s).run r
theorem kayo_call_count_fuel_mono : FuelMono (runFuel kayo_call_count_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_call_count_body)
def __kayo_fn_call_count_fuel (fuel : Nat) (f : String) (p : KorePattern) : Outcome Int := do
  match ← runFuel kayo_call_count_step fuel (.call_call_count f p) with
  | .ret_call_count v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_call_count := @__kayo_fn_call_count_fuel
def __kayo_fn_call_count (f : String) (p : KorePattern) : Outcome Int := __kayo_fn_call_count_fuel defaultFuel f p
end
@[expose] section
inductive kayo_casts_collectionIn where
  | call_casts_collection (sorts : (List KoreSort)) (p : KorePattern)
inductive kayo_casts_collectionOut where
  | ret_casts_collection : Bool → kayo_casts_collectionOut
abbrev __kayo_req_casts_collection {ε : Type} (sorts : (List KoreSort)) (p : KorePattern) : KayoBody kayo_casts_collectionIn kayo_casts_collectionOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_casts_collection sorts p)) fun
    | .ret_casts_collection v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_casts_collection (sorts : (List KoreSort)) (p : KorePattern) : KayoBody kayo_casts_collectionIn kayo_casts_collectionOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App "inj" (a :: [_]) [(KorePattern.ElemVar _)])) => (pure (__kayo_fn_has_kore_sort sorts a)) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_casts_collection sorts x)))) __k_fi_1))
def kayo_casts_collection_body : kayo_casts_collectionIn → KayoBody kayo_casts_collectionIn kayo_casts_collectionOut Empty kayo_casts_collectionOut
  | .call_casts_collection sorts p => do let v ← __kayo_body_casts_collection sorts p; pure (.ret_casts_collection v)
def kayo_casts_collection_step (r : kayo_casts_collectionIn → Outcome kayo_casts_collectionOut) (s : kayo_casts_collectionIn) := (kayo_casts_collection_body s).run r
theorem kayo_casts_collection_fuel_mono : FuelMono (runFuel kayo_casts_collection_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_casts_collection_body)
def __kayo_fn_casts_collection_fuel (fuel : Nat) (sorts : (List KoreSort)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_casts_collection_step fuel (.call_casts_collection sorts p) with
  | .ret_casts_collection v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_casts_collection := @__kayo_fn_casts_collection_fuel
def __kayo_fn_casts_collection (sorts : (List KoreSort)) (p : KorePattern) : Outcome Bool := __kayo_fn_casts_collection_fuel defaultFuel sorts p
end
def __kayo_fn_cell_elements (t : Text) : (List KoreSort) :=
  Id.run ((do let __k_fl_0 ← (pure (t).hooked); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let h := __fold_el_1; (do let __k_scrut_4 ← (do let __k_if_3 ← (if ((h).key == "SET.element") then (pure ((h).args != [(__kayo_fn_named_sort "SortKItem")])) else pure false); if __k_if_3 then (pure (Option.some (h).result)) else (pure Option.none)); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List KoreSort))
def __kayo_fn_cell_below (t : Text) : Outcome (List String) :=
  ((let sorts := (__kayo_fn_cell_elements t); (do let __k_if_7 ← (do let __k_fl_1 ← (pure (t).rules); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let l := __k_p1_5; (if acc then pure true else (KayoBody.lift (__kayo_fn_casts_collection sorts l)))))))) __k_fi_2); if __k_if_7 then (pure [T260]) else (pure ([] : List String)))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_joins_variableIn where
  | call_joins_variable (f : String) (p : KorePattern)
inductive kayo_joins_variableOut where
  | ret_joins_variable : Bool → kayo_joins_variableOut
abbrev __kayo_req_joins_variable {ε : Type} (f : String) (p : KorePattern) : KayoBody kayo_joins_variableIn kayo_joins_variableOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_joins_variable f p)) fun
    | .ret_joins_variable v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_joins_variable (f : String) (p : KorePattern) : KayoBody kayo_joins_variableIn kayo_joins_variableOut Empty Bool :=
  (do let __k_sc_2 ← (match p with | (KorePattern.App (KoreApp.App g _ ps)) => (if (f == g) then (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KorePattern.ElemVar _) => (pure true) | _ => (pure false)))) __k_fi_1) else pure false) | _ => (pure false)); if __k_sc_2 then pure true else (do let __k_fl_3 ← (pure (__kayo_fn_children p)); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_joins_variable f x)))) __k_fi_4))
def kayo_joins_variable_body : kayo_joins_variableIn → KayoBody kayo_joins_variableIn kayo_joins_variableOut Empty kayo_joins_variableOut
  | .call_joins_variable f p => do let v ← __kayo_body_joins_variable f p; pure (.ret_joins_variable v)
def kayo_joins_variable_step (r : kayo_joins_variableIn → Outcome kayo_joins_variableOut) (s : kayo_joins_variableIn) := (kayo_joins_variable_body s).run r
theorem kayo_joins_variable_fuel_mono : FuelMono (runFuel kayo_joins_variable_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_joins_variable_body)
def __kayo_fn_joins_variable_fuel (fuel : Nat) (f : String) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_joins_variable_step fuel (.call_joins_variable f p) with
  | .ret_joins_variable v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_joins_variable := @__kayo_fn_joins_variable_fuel
def __kayo_fn_joins_variable (f : String) (p : KorePattern) : Outcome Bool := __kayo_fn_joins_variable_fuel defaultFuel f p
end
def __kayo_fn_cell_sets (t : Text) : Outcome (List String) :=
  ((let sorts := (__kayo_fn_cell_elements t); (do let __k_lv_6 ← (do let __k_fl_1 ← (pure (t).hooked); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let h := __fold_el_1; (do let __k_scrut_5 ← (do let __k_if_4 ← (if ((h).key == "SET.concat") then (pure (__kayo_fn_has_kore_sort sorts (h).result)) else pure false); if __k_if_4 then (pure (Option.some (h).name)) else (pure Option.none)); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_2); (let joins := __k_lv_6; (do let __k_if_23 ← (do let __k_fl_7 ← (pure joins); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun acc f => (do let __k_sc_15 ← (if acc then pure true else (do let __k_fl_9 ← (pure (t).rules); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_12 ← (pure __fold_elem); (let __k_p1_13 := (__k_lv_12).1; let __k_p2_14 := (__k_lv_12).2; (let l := __k_p1_13; (if b then pure true else (KayoBody.lift (__kayo_fn_joins_variable f l)))))))) __k_fi_10)); if __k_sc_15 then pure true else (do let __k_fl_16 ← (pure (t).bodies); let __k_fi_17 ← (pure false); __k_fl_16.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_19 ← (pure __fold_elem); (let __k_p1_21 := (__k_lv_19).1; let __k_p2_22 := (__k_lv_19).2; (let body := __k_p1_21; (if b then pure true else (match body with | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App g _ (x :: [y]))) z) => (do let __k_sc_20 ← (if (g == f) then (pure (x == y)) else pure false); if __k_sc_20 then (pure (y == z)) else pure false) | _ => (pure false)))))))) __k_fi_17))) __k_fi_8); if __k_if_23 then (pure [T207_m6points]) else (pure ([] : List String)))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_no_model (e : KoreEnd) : Bool :=
  (match e with | (KoreEnd.NoModel _) => true | _ => false)
def __kayo_fn_overload_pairs (t : Text) : (List (String × String)) :=
  Id.run ((do let __k_fl_0 ← (pure (t).bodies); let __k_fi_1 ← (pure ([] : List (String × String))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let attrs := __k_p2_8; (do let __k_fl_4 ← (pure attrs); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun done a => (match a with | (KoreApp.App n _ ((KorePattern.App (KoreApp.App q _ _)) :: [(KorePattern.App (KoreApp.App p _ _))])) => (do let __k_if_6 ← (if (n == "symbol-overload") then pure true else (pure (n == "overload"))); if __k_if_6 then (pure (done ++ [(q, p)])) else (pure done)) | _ => (pure done))) __k_fi_5)))))) __k_fi_1) : Id (List (String × String)))
def __kayo_fn_covered_axioms (t : Text) : (List (String × String)) :=
  Id.run ((do let __k_fl_0 ← (pure (t).bodies); let __k_fi_1 ← (pure ([] : List (String × String))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let body := __k_p1_4; (let attrs := __k_p2_5; (match body with | (KorePattern.Equals _ _ _ _) => (pure (acc ++ (__kayo_fn_overload_pairs ({ t with bodies := [(body, attrs)] } : Text)))) | _ => (pure acc)))))))) __k_fi_1) : Id (List (String × String)))
def __kayo_fn_enum_sorts (t : Text) : (List KoreSort) :=
  Id.run ((do let __k_fl_0 ← (pure (t).hooked); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun acc h => (let __k_scrut_2 := (h).args; (match __k_scrut_2 with | (_ :: (e :: [g])) => (if ((h).key == "BYTES.int2bytes") then (pure (acc ++ [g])) else (if ((h).key == "BYTES.bytes2int") then (pure ((acc ++ [e]) ++ [g])) else (pure acc))) | _ => (pure acc)))) __k_fi_1) : Id (List KoreSort))
def __kayo_fn_member_top (p : KorePattern) : String :=
  (match p with | (KorePattern.App (KoreApp.App f _ _)) => f | _ => "")
def __kayo_fn_equated_apart (t : Text) (f : String) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (t).bodies); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let body := __k_p1_7; (if acc then pure true else (match body with | (KorePattern.Equals _ _ l r) => (do let __k_sc_5 ← (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_calls_symbol f l)); if __k_sc_4 then pure true else (KayoBody.lift (__kayo_fn_calls_symbol f r))); if __k_sc_5 then (do let __k_nb_6 ← (if ((__kayo_fn_member_top l) == f) then (pure ((__kayo_fn_member_top r) == f)) else pure false); pure (!__k_nb_6)) else pure false) | _ => (pure false)))))))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_text_of (ss : (List KoreSentence)) (start : KorePattern) : KayoRes Text :=
  (do let __k_sf_5 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List Hooked)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_4 ← (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head f _) args r attrs) => (do let __k_scrut_3 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); (match __k_scrut_3 with | (Option.some key) => (pure (Option.some ({ name := f, key := key, args := args, result := r, attrs := attrs } : Hooked))) | Option.none => (pure Option.none))) | _ => (pure Option.none)); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); let __k_sf_10 ← (do let __k_fl_6 ← (pure ss); let __k_fi_7 ← (pure ([] : List (KorePattern × KorePattern))); __k_fl_6.foldlM (fun __fold_acc_3 __fold_el_4 => (let s := __fold_el_4; (do let __k_scrut_9 ← (match s with | (KoreSentence.Axiom _ (KorePattern.Rewrites _ l r) _) => (pure (Option.some (l, r))) | _ => (pure Option.none)); (match __k_scrut_9 with | (Option.some __fm_val_5) => (pure (__fold_acc_3 ++ [__fm_val_5])) | Option.none => (pure __fold_acc_3))))) __k_fi_7); let __k_sf_15 ← (do let __k_fl_11 ← (pure ss); let __k_fi_12 ← (pure ([] : List (KorePattern × (List KoreApp)))); __k_fl_11.foldlM (fun __fold_acc_6 __fold_el_7 => (let s := __fold_el_7; (do let __k_scrut_14 ← (match s with | (KoreSentence.Axiom _ body attrs) => (pure (Option.some (body, attrs))) | _ => (pure Option.none)); (match __k_scrut_14 with | (Option.some __fm_val_8) => (pure (__fold_acc_6 ++ [__fm_val_8])) | Option.none => (pure __fold_acc_6))))) __k_fi_12); pure ({ hooked := __k_sf_5, rules := __k_sf_10, bodies := __k_sf_15, start := start, ss := ss } : Text))
def __kayo_fn_stated_value (t : Text) (f : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (t).bodies); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let body := __k_p1_4; (if acc then pure true else (match body with | (KorePattern.Exists _ (KoreElemVar.ElemVar x _) (KorePattern.Equals _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar y _)) (KorePattern.App (KoreApp.App g _ _)))) => (if (x == y) then (pure (f == g)) else pure false) | _ => (pure false)))))))) __k_fi_1) : Id Bool)
@[expose] section
inductive kayo_uncounted_inIn where
  | call_uncounted_in (t : Text) (p : KorePattern)
inductive kayo_uncounted_inOut where
  | ret_uncounted_in : (List String) → kayo_uncounted_inOut
abbrev __kayo_req_uncounted_in {ε : Type} (t : Text) (p : KorePattern) : KayoBody kayo_uncounted_inIn kayo_uncounted_inOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_uncounted_in t p)) fun
    | .ret_uncounted_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_uncounted_in (t : Text) (p : KorePattern) : KayoBody kayo_uncounted_inIn kayo_uncounted_inOut Empty (List String) :=
  (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (match p with | (KorePattern.App (KoreApp.App f _ _)) => (do let __k_if_3 ← (do let __k_sc_2 ← (if (__kayo_fn_has_attr (__kayo_fn_attrs_of t f) "constructor") then (pure (__kayo_fn_has_attr (__kayo_fn_attrs_of t f) "functional")) else pure false); if __k_sc_2 then (pure (!(__kayo_fn_stated_value t f))) else pure false); if __k_if_3 then (pure [f]) else (pure ([] : List String))) | _ => (pure ([] : List String))); __k_fl_0.foldlM (fun acc x => (do let __k_b_4 ← ((__kayo_req_uncounted_in t x)); pure (acc ++ __k_b_4))) __k_fi_1)
def kayo_uncounted_in_body : kayo_uncounted_inIn → KayoBody kayo_uncounted_inIn kayo_uncounted_inOut Empty kayo_uncounted_inOut
  | .call_uncounted_in t p => do let v ← __kayo_body_uncounted_in t p; pure (.ret_uncounted_in v)
def kayo_uncounted_in_step (r : kayo_uncounted_inIn → Outcome kayo_uncounted_inOut) (s : kayo_uncounted_inIn) := (kayo_uncounted_in_body s).run r
theorem kayo_uncounted_in_fuel_mono : FuelMono (runFuel kayo_uncounted_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_uncounted_in_body)
def __kayo_fn_uncounted_in_fuel (fuel : Nat) (t : Text) (p : KorePattern) : Outcome (List String) := do
  match ← runFuel kayo_uncounted_in_step fuel (.call_uncounted_in t p) with
  | .ret_uncounted_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_uncounted_in := @__kayo_fn_uncounted_in_fuel
def __kayo_fn_uncounted_in (t : Text) (p : KorePattern) : Outcome (List String) := __kayo_fn_uncounted_in_fuel defaultFuel t p
end
@[expose] def __kayo_fn_uncounted_ids (ss : (List KoreSentence)) (start : KorePattern) : Outcome (List String) :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_text_of ss start)); (let t := __k_lv_0; (do let __k_if_8 ← (do let __k_fl_1 ← (pure (t).rules); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_4).1; let __k_p2_7 := (__k_lv_4).2; (let r := __k_p2_7; (if acc then pure true else (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_uncounted_in t r)); pure (__k_cmp_5 != ([] : List String))))))))) __k_fi_2); if __k_if_8 then (pure [T397, COUNT_CTOR]) else (pure ([] : List String))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_matched_term (t : Text) (f : String) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (t).rules); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let l := __k_p1_4; (if acc then pure true else (KayoBody.lift (__kayo_fn_calls_symbol f l)))))))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_member_matched (t : Text) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (__kayo_fn_overload_pairs t)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let q := __k_p1_7; (let p := __k_p2_8; (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (if acc then pure true else (KayoBody.lift (__kayo_fn_matched_term t q))); if __k_sc_4 then pure true else (KayoBody.lift (__kayo_fn_matched_term t p))); if __k_sc_5 then pure true else (KayoBody.lift (__kayo_fn_calls_symbol q (t).start))); if __k_sc_6 then pure true else (KayoBody.lift (__kayo_fn_calls_symbol p (t).start))))))))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_lawful_member (t : Text) (f : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ["assoc", "comm", "idem", "unit"]); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc m => (if acc then pure true else (pure (__kayo_fn_has_attr (__kayo_fn_attrs_of t f) m)))) __k_fi_1) : Id Bool)
@[expose] section
inductive kayo_injects_betweenIn where
  | call_injects_between (a : KoreSort) (b : KoreSort) (p : KorePattern)
inductive kayo_injects_betweenOut where
  | ret_injects_between : Bool → kayo_injects_betweenOut
abbrev __kayo_req_injects_between {ε : Type} (a : KoreSort) (b : KoreSort) (p : KorePattern) : KayoBody kayo_injects_betweenIn kayo_injects_betweenOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_injects_between a b p)) fun
    | .ret_injects_between v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_injects_between (a : KoreSort) (b : KoreSort) (p : KorePattern) : KayoBody kayo_injects_betweenIn kayo_injects_betweenOut Empty Bool :=
  (do let __k_sc_0 ← (match p with | (KorePattern.App (KoreApp.App "inj" (c :: [d]) _)) => (if (c == a) then (pure (d == b)) else pure false) | _ => (pure false)); if __k_sc_0 then pure true else (do let __k_fl_1 ← (pure (__kayo_fn_children p)); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_injects_between a b x)))) __k_fi_2))
def kayo_injects_between_body : kayo_injects_betweenIn → KayoBody kayo_injects_betweenIn kayo_injects_betweenOut Empty kayo_injects_betweenOut
  | .call_injects_between a b p => do let v ← __kayo_body_injects_between a b p; pure (.ret_injects_between v)
def kayo_injects_between_step (r : kayo_injects_betweenIn → Outcome kayo_injects_betweenOut) (s : kayo_injects_betweenIn) := (kayo_injects_between_body s).run r
theorem kayo_injects_between_fuel_mono : FuelMono (runFuel kayo_injects_between_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_injects_between_body)
def __kayo_fn_injects_between_fuel (fuel : Nat) (a : KoreSort) (b : KoreSort) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_injects_between_step fuel (.call_injects_between a b p) with
  | .ret_injects_between v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_injects_between := @__kayo_fn_injects_between_fuel
def __kayo_fn_injects_between (a : KoreSort) (b : KoreSort) (p : KorePattern) : Outcome Bool := __kayo_fn_injects_between_fuel defaultFuel a b p
end
def __kayo_fn_sort_below (t : Text) (a : KoreSort) (b : KoreSort) : Outcome Bool :=
  ((do let __k_sc_8 ← (if (a == b) then pure true else (do let __k_fl_0 ← (pure (t).bodies); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let attrs := __k_p2_7; (if acc then pure true else (do let __k_fl_4 ← (pure attrs); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun x m => (if x then pure true else (match m with | (KoreApp.App "subsort" (c :: [d]) _) => (if (c == a) then (pure (d == b)) else pure false) | _ => (pure false)))) __k_fi_5))))))) __k_fi_1)); if __k_sc_8 then pure true else (do let __k_fl_9 ← (pure (t).bodies); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_12 ← (pure __fold_elem); (let __k_p1_13 := (__k_lv_12).1; let __k_p2_14 := (__k_lv_12).2; (let body := __k_p1_13; (if acc then pure true else (KayoBody.lift (__kayo_fn_injects_between a b body)))))))) __k_fi_10)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_meet_sortsIn where
  | call_meet_sorts (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort))
inductive kayo_meet_sortsOut where
  | ret_meet_sorts : (Option (List KoreSort)) → kayo_meet_sortsOut
abbrev __kayo_req_meet_sorts {ε : Type} (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort)) : KayoBody kayo_meet_sortsIn kayo_meet_sortsOut ε (Option (List KoreSort)) :=
  KayoBody.bind (KayoBody.request (.call_meet_sorts t xs ys)) fun
    | .ret_meet_sorts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_meet_sorts (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort)) : KayoBody kayo_meet_sortsIn kayo_meet_sortsOut Empty (Option (List KoreSort)) :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ([], []) => (pure (Option.some ([] : List KoreSort))) | ((x :: xr), (y :: yr)) => (do let __k_scrut_5 ← (do let __k_t1_3 ← (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_sort_below t x y)); if __k_if_1 then (pure (Option.some x)) else (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_sort_below t y x)); if __k_if_2 then (pure (Option.some y)) else (pure Option.none))); let __k_t2_4 ← ((__kayo_req_meet_sorts t xr yr)); pure (__k_t1_3, __k_t2_4)); (match __k_scrut_5 with | ((Option.some m), (Option.some rest)) => (pure (Option.some ([m] ++ rest))) | _ => (pure Option.none))) | _ => (pure Option.none)))
def kayo_meet_sorts_body : kayo_meet_sortsIn → KayoBody kayo_meet_sortsIn kayo_meet_sortsOut Empty kayo_meet_sortsOut
  | .call_meet_sorts t xs ys => do let v ← __kayo_body_meet_sorts t xs ys; pure (.ret_meet_sorts v)
def kayo_meet_sorts_step (r : kayo_meet_sortsIn → Outcome kayo_meet_sortsOut) (s : kayo_meet_sortsIn) := (kayo_meet_sorts_body s).run r
theorem kayo_meet_sorts_fuel_mono : FuelMono (runFuel kayo_meet_sorts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_meet_sorts_body)
def __kayo_fn_meet_sorts_fuel (fuel : Nat) (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort)) : Outcome (Option (List KoreSort)) := do
  match ← runFuel kayo_meet_sorts_step fuel (.call_meet_sorts t xs ys) with
  | .ret_meet_sorts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_meet_sorts := @__kayo_fn_meet_sorts_fuel
def __kayo_fn_meet_sorts (t : Text) (xs : (List KoreSort)) (ys : (List KoreSort)) : Outcome (Option (List KoreSort)) := __kayo_fn_meet_sorts_fuel defaultFuel t xs ys
end
def __kayo_fn_member_sorts (t : Text) (f : String) : (List KoreSort) :=
  Id.run ((do let __k_fl_0 ← (pure (t).ss); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head g _) args _ _) => (if (f == g) then (pure args) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id (List KoreSort))
def __kayo_fn_meets_closed (t : Text) : Outcome Bool :=
  ((do let __k_lv_6 ← (do let __k_fl_0 ← (pure (__kayo_fn_overload_pairs t)); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let q := __k_p1_4; (let p := __k_p2_5; (pure (acc ++ [q, p])))))))) __k_fi_1); (let members := __k_lv_6; (do let __k_lv_10 ← (do let __k_fl_7 ← (pure members); let __k_fi_8 ← (pure ([] : List (List KoreSort))); __k_fl_7.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (pure (__fold_acc_0 ++ [(__kayo_fn_member_sorts t f)])))) __k_fi_8); (let shapes := __k_lv_10; (do let __k_fl_11 ← (pure shapes); let __k_fi_12 ← (pure true); __k_fl_11.foldlM (fun acc xs => (if acc then (do let __k_fl_13 ← (pure shapes); let __k_fi_14 ← (pure true); __k_fl_13.foldlM (fun b ys => (if b then (do let __k_scrut_15 ← (KayoBody.lift (__kayo_fn_meet_sorts t xs ys)); (match __k_scrut_15 with | (Option.some m) => (do let __k_fl_16 ← (pure shapes); let __k_fi_17 ← (pure false); __k_fl_16.foldlM (fun c zs => (if c then pure true else (pure (zs == m)))) __k_fi_17) | Option.none => (pure true))) else pure false)) __k_fi_14) else pure false)) __k_fi_12))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_splits_on_factIn where
  | call_splits_on_fact (p : KorePattern)
inductive kayo_splits_on_factOut where
  | ret_splits_on_fact : Bool → kayo_splits_on_factOut
abbrev __kayo_req_splits_on_fact {ε : Type} (p : KorePattern) : KayoBody kayo_splits_on_factIn kayo_splits_on_factOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_splits_on_fact p)) fun
    | .ret_splits_on_fact v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_splits_on_fact (p : KorePattern) : KayoBody kayo_splits_on_factIn kayo_splits_on_factOut Empty Bool :=
  (match p with | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KorePattern.Not _ _) => (pure true) | (KorePattern.Ceil _ _ _) => (pure true) | _ => ((__kayo_req_splits_on_fact x))))) __k_fi_1) | _ => (pure false))
def kayo_splits_on_fact_body : kayo_splits_on_factIn → KayoBody kayo_splits_on_factIn kayo_splits_on_factOut Empty kayo_splits_on_factOut
  | .call_splits_on_fact p => do let v ← __kayo_body_splits_on_fact p; pure (.ret_splits_on_fact v)
def kayo_splits_on_fact_step (r : kayo_splits_on_factIn → Outcome kayo_splits_on_factOut) (s : kayo_splits_on_factIn) := (kayo_splits_on_fact_body s).run r
theorem kayo_splits_on_fact_fuel_mono : FuelMono (runFuel kayo_splits_on_fact_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_splits_on_fact_body)
def __kayo_fn_splits_on_fact_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_splits_on_fact_step fuel (.call_splits_on_fact p) with
  | .ret_splits_on_fact v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_splits_on_fact := @__kayo_fn_splits_on_fact_fuel
def __kayo_fn_splits_on_fact (p : KorePattern) : Outcome Bool := __kayo_fn_splits_on_fact_fuel defaultFuel p
end
def __kayo_fn_split_end_m6points (e : KoreEnd) : Outcome Bool :=
  ((match e with | (KoreEnd.Finals ps) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_splits_on_fact p)))) __k_fi_1) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_one_way_bears (t : Text) (base : KoreEnd) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (__kayo_fn_covered_axioms t)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let q := __k_p1_7; (let p := __k_p2_8; (do let __k_sc_5 ← (if acc then pure true else (do let __k_sc_4 ← (if (__kayo_fn_lawful_member t q) then pure true else (pure (__kayo_fn_lawful_member t p))); if __k_sc_4 then (pure (__kayo_fn_has_attr (__kayo_fn_attrs_of t p) "injective")) else pure false)); if __k_sc_5 then pure true else (do let __k_sc_6 ← (if (__kayo_fn_has_attr (__kayo_fn_attrs_of t q) "injective") then (KayoBody.lift (__kayo_fn_split_end_m6points base)) else pure false); if __k_sc_6 then (KayoBody.lift (__kayo_fn_meets_closed t)) else pure false)))))))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_restriction_bears (t : Text) : Bool :=
  ((__kayo_fn_covered_axioms t) != [])
@[expose] def __kayo_fn_overload_ids (ss : (List KoreSentence)) (start : KorePattern) (base : KoreEnd) (unmoved : Bool) : Outcome (List String) :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_text_of ss start)); (let t := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_member_matched t)); (let matched := __k_lv_1; (do let __k_lv_10 ← (do let __k_if_2 ← (if matched then (pure (!unmoved)) else pure false); if __k_if_2 then (do let __k_fl_3 ← (pure (t).rules); let __k_fi_4 ← (pure ([] : List String)); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_8 := (__k_lv_6).1; let __k_p2_9 := (__k_lv_6).2; (let r := __k_p2_9; (do let __k_b_7 ← (KayoBody.lift (__kayo_fn_uncounted_in t r)); pure (acc ++ __k_b_7))))))) __k_fi_4) else (pure ([] : List String))); (let counts := __k_lv_10; (do let __k_lv_11 ← (if (__kayo_fn_restriction_bears t) then (pure [T197, T407_m6points]) else (pure [T407_m6points])); (let restricted := __k_lv_11; (do let __k_lv_12 ← (if (counts == ([] : List String)) then (pure restricted) else (pure (restricted ++ [T397, COUNT_CTOR]))); (let counted := __k_lv_12; (do let __k_if_16 ← (do let __k_sc_13 ← (if matched then (KayoBody.lift (__kayo_fn_one_way_bears t base)) else pure false); if __k_sc_13 then pure true else (do let __k_fl_14 ← (pure counts); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun acc f => (if acc then pure true else (pure (__kayo_fn_has_attr (__kayo_fn_attrs_of t f) "injective")))) __k_fi_15)); if __k_if_16 then (pure (counted ++ [COUNT_INJECTIVE])) else (pure counted)))))))))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_holds_literalIn where
  | call_holds_literal (ss : (List KoreSentence)) (p : KorePattern)
inductive kayo_holds_literalOut where
  | ret_holds_literal : Bool → kayo_holds_literalOut
abbrev __kayo_req_holds_literal {ε : Type} (ss : (List KoreSentence)) (p : KorePattern) : KayoBody kayo_holds_literalIn kayo_holds_literalOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_holds_literal ss p)) fun
    | .ret_holds_literal v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_holds_literal (ss : (List KoreSentence)) (p : KorePattern) : KayoBody kayo_holds_literalIn kayo_holds_literalOut Empty Bool :=
  (match p with | (KorePattern.Dv (KoreSort.App n []) raw) => (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.HookedSortDecl m _ attrs) => (do let __k_sc_3 ← (if (m == n) then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); pure (__k_cmp_2 == (Option.some "INT.Int"))) else pure false); if __k_sc_3 then (do let __k_cmp_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_int_literal __k_arg_4)); pure (__k_cmp_5 == Option.none)) else pure false) | _ => (pure false)))) __k_fi_1) | _ => (do let __k_fl_6 ← (pure (__kayo_fn_children p)); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_holds_literal ss x)))) __k_fi_7))
def kayo_holds_literal_body : kayo_holds_literalIn → KayoBody kayo_holds_literalIn kayo_holds_literalOut Empty kayo_holds_literalOut
  | .call_holds_literal ss p => do let v ← __kayo_body_holds_literal ss p; pure (.ret_holds_literal v)
def kayo_holds_literal_step (r : kayo_holds_literalIn → Outcome kayo_holds_literalOut) (s : kayo_holds_literalIn) := (kayo_holds_literal_body s).run r
theorem kayo_holds_literal_fuel_mono : FuelMono (runFuel kayo_holds_literal_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_holds_literal_body)
def __kayo_fn_holds_literal_fuel (fuel : Nat) (ss : (List KoreSentence)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_holds_literal_step fuel (.call_holds_literal ss p) with
  | .ret_holds_literal v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_literal := @__kayo_fn_holds_literal_fuel
def __kayo_fn_holds_literal (ss : (List KoreSentence)) (p : KorePattern) : Outcome Bool := __kayo_fn_holds_literal_fuel defaultFuel ss p
end
def __kayo_fn_never_steps (t : Text) : Bool :=
  Id.run ((do let __k_sc_2 ← (do let __k_fl_0 ← (pure (t).ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Not _ (KorePattern.Next _ _)) _) => (pure true) | _ => (pure false)))) __k_fi_1); if __k_sc_2 then (do let __k_fl_3 ← (pure (t).rules); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let l := __k_p1_7; (if acc then pure true else (pure (l == (t).start)))))))) __k_fi_4) else pure false) : Id Bool)
def __kayo_fn_loose_literals (t : Text) (rs : (List KoreReading)) (base : KoreEnd) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_11 ← (do let __k_sc_10 ← (do let __k_sc_3 ← (do let __k_nb_2 ← (do let __k_fl_0 ← (pure rs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc r => (if acc then pure true else (match r with | (KoreReading.Reading k _) => (pure (k == "rule-blocks-with-undefined-result"))))) __k_fi_1); pure (!__k_nb_2)); if __k_sc_3 then (do let __k_fl_4 ← (pure (t).rules); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_7 ← (pure __fold_elem); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let r := __k_p2_9; (if acc then pure true else (KayoBody.lift (__kayo_fn_holds_literal (t).ss r)))))))) __k_fi_5) else pure false); if __k_sc_10 then (pure (!(__kayo_fn_never_steps t))) else pure false); (let blocks := __k_lv_11; (match e with | (KoreEnd.Finals _) => (do let __k_if_12 ← (if blocks then (pure (base == (KoreEnd.Finals ([] : List KorePattern)))) else pure false); if __k_if_12 then (pure (KoreEnd.Open [T03])) else (pure e)) | (KoreEnd.Open ids) => (do let __k_if_13 ← (if blocks then (pure (ids == [T411])) else pure false); if __k_if_13 then (do let __k_ca_14 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq T03 ids)); pure (KoreEnd.Open __k_ca_14)) else (pure e)) | _ => (pure e)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_member_head (t : Text) (body : KorePattern) : (List String) :=
  (match body with | (KorePattern.In _ _ (KorePattern.App (KoreApp.App f _ (_ :: _))) (KorePattern.App (KoreApp.App _ _ []))) => [f] | (KorePattern.In _ _ (KorePattern.App (KoreApp.App _ _ [])) (KorePattern.App (KoreApp.App f _ (_ :: _)))) => [f] | _ => [])
def __kayo_fn_member_counts (t : Text) : Outcome (List String) :=
  ((do let __k_lv_14 ← (do let __k_fl_0 ← (pure (t).bodies); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_12 := (__k_lv_3).1; let __k_p2_13 := (__k_lv_3).2; (let body := __k_p1_12; (do let __k_b_11 ← (do let __k_fl_4 ← (pure (__kayo_fn_member_head t body)); let __k_fi_5 ← (pure ([] : List String)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_if_10 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (if (__kayo_fn_has_attr (__kayo_fn_attrs_of t f) "functional") then (pure (!(__kayo_fn_has_attr (__kayo_fn_attrs_of t f) "function"))) else pure false); if __k_sc_7 then (pure (!(__kayo_fn_stated_value t f))) else pure false); if __k_sc_8 then (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_equated_apart t f)); pure (!__k_nb_9)) else pure false); if __k_if_10 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_5); pure (acc ++ __k_b_11))))))) __k_fi_1); (let heads := __k_lv_14; (do let __k_if_23 ← (do let __k_fl_15 ← (pure (t).rules); let __k_fi_16 ← (pure false); __k_fl_15.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_18 ← (pure __fold_elem); (let __k_p1_21 := (__k_lv_18).1; let __k_p2_22 := (__k_lv_18).2; (let l := __k_p1_21; (if acc then pure true else (do let __k_fl_19 ← (pure heads); let __k_fi_20 ← (pure false); __k_fl_19.foldlM (fun b f => (if b then pure true else (KayoBody.lift (__kayo_fn_calls_symbol f l)))) __k_fi_20))))))) __k_fi_16); if __k_if_23 then (pure [T397, COUNT_CTOR]) else (pure ([] : List String))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_not_given (rs : (List KoreReading)) (keys : (List (String × String))) (id : String) : Bool :=
  Id.run ((do let __k_nb_8 ← (do let __k_fl_0 ← (pure keys); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let k := __k_p1_6; (let e := __k_p2_7; (if acc then pure true else (if (e == id) then (do let __k_fl_4 ← (pure rs); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b r => (if b then pure true else (match r with | (KoreReading.Reading n _) => (pure (n == k))))) __k_fi_5) else pure false)))))))) __k_fi_1); pure (!__k_nb_8)) : Id Bool)
def __kayo_fn_injective_functions (t : Text) : (List String) :=
  Id.run ((do let __k_if_9 ← (do let __k_fl_0 ← (pure (t).ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (do let __k_sc_2 ← (if (__kayo_fn_has_attr attrs "function") then (pure (__kayo_fn_has_attr attrs "injective")) else pure false); if __k_sc_2 then (if (__kayo_fn_has_attr attrs "unit") then pure true else (do let __k_fl_3 ← (pure (t).bodies); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let body := __k_p1_7; (if b then pure true else (match body with | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App g _ _)) (KorePattern.Bottom _)) => (pure (g == f)) | _ => (pure false)))))))) __k_fi_4)) else pure false) | _ => (pure false)))) __k_fi_1); if __k_if_9 then (pure [T801_m6points]) else (pure ([] : List String))) : Id (List String))
def __kayo_fn_head_sort (s : KoreSort) : String :=
  (match s with | (KoreSort.App n _) => n | (KoreSort.Var n) => n)
def __kayo_fn_io_members (t : Text) : (List String) :=
  Id.run ((do let __k_if_3 ← (do let __k_fl_0 ← (pure (t).ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head _ []) _ r attrs) => (do let __k_sc_2 ← (if (__kayo_fn_has_attr attrs "constructor") then (pure (__kayo_fn_has ["SortIOInt", "SortIOString", "SortIOFile"] (__kayo_fn_head_sort r))) else pure false); if __k_sc_2 then (pure (!((__kayo_fn_head_sort r) == "SortIOFile"))) else pure false) | _ => (pure false)))) __k_fi_1); if __k_if_3 then (pure [T770_m6points]) else (pure ([] : List String))) : Id (List String))
def __kayo_fn_range_injective (t : Text) : Outcome (List String) :=
  ((do let __k_if_4 ← (do let __k_fl_0 ← (pure (t).hooked); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc h => (if acc then pure true else (do let __k_sc_2 ← (if ((h).key == "RANGEMAP.elementRng") then (pure (__kayo_fn_has_attr (h).attrs "injective")) else pure false); if __k_sc_2 then (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_call_count (h).name (t).start)); pure (decide (__k_cmp_3 >= (2 : Int)))) else pure false))) __k_fi_1); if __k_if_4 then (pure [T469]) else (pure ([] : List String))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_token_sort (ss : (List KoreSentence)) (r : KoreSort) : Bool :=
  Id.run ((let attrs := (__kayo_fn_sort_attrs ss r); (if (__kayo_fn_has_attr attrs "hasDomainValues") then (pure (!(__kayo_fn_has_attr attrs "hook"))) else pure false)) : Id Bool)
def __kayo_fn_token_free (t : Text) : (List String) :=
  Id.run ((do let __k_if_9 ← (do let __k_fl_0 ← (pure (t).hooked); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc h => (if acc then pure true else (do let __k_sc_2 ← (if ((h).key == "STRING.string2token") then (pure (__kayo_fn_token_sort (t).ss (h).result)) else pure false); if __k_sc_2 then (do let __k_fl_3 ← (pure (t).bodies); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let body := __k_p1_7; (if b then pure true else (match body with | (KorePattern.Not _ (KorePattern.And _ ((KorePattern.App (KoreApp.App f _ [(KorePattern.ElemVar _)])) :: [(KorePattern.App _)]))) => (pure (f == (h).name)) | _ => (pure false)))))))) __k_fi_4) else pure false))) __k_fi_1); if __k_if_9 then (pure [T440, T766]) else (pure ([] : List String))) : Id (List String))
@[expose] section
inductive kayo_token_literalsIn where
  | call_token_literals (ss : (List KoreSentence)) (p : KorePattern)
inductive kayo_token_literalsOut where
  | ret_token_literals : Bool → kayo_token_literalsOut
abbrev __kayo_req_token_literals {ε : Type} (ss : (List KoreSentence)) (p : KorePattern) : KayoBody kayo_token_literalsIn kayo_token_literalsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_token_literals ss p)) fun
    | .ret_token_literals v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_token_literals (ss : (List KoreSentence)) (p : KorePattern) : KayoBody kayo_token_literalsIn kayo_token_literalsOut Empty Bool :=
  (match p with | (KorePattern.Dv s _) => (pure (__kayo_fn_token_sort ss s)) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_token_literals ss x)))) __k_fi_1))
def kayo_token_literals_body : kayo_token_literalsIn → KayoBody kayo_token_literalsIn kayo_token_literalsOut Empty kayo_token_literalsOut
  | .call_token_literals ss p => do let v ← __kayo_body_token_literals ss p; pure (.ret_token_literals v)
def kayo_token_literals_step (r : kayo_token_literalsIn → Outcome kayo_token_literalsOut) (s : kayo_token_literalsIn) := (kayo_token_literals_body s).run r
theorem kayo_token_literals_fuel_mono : FuelMono (runFuel kayo_token_literals_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_token_literals_body)
def __kayo_fn_token_literals_fuel (fuel : Nat) (ss : (List KoreSentence)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_token_literals_step fuel (.call_token_literals ss p) with
  | .ret_token_literals v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_token_literals := @__kayo_fn_token_literals_fuel
def __kayo_fn_token_literals (ss : (List KoreSentence)) (p : KorePattern) : Outcome Bool := __kayo_fn_token_literals_fuel defaultFuel ss p
end
def __kayo_fn_token_written_m6points (t : Text) : Outcome (List String) :=
  ((do let __k_if_6 ← (do let __k_fl_0 ← (pure (t).rules); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let r := __k_p2_5; (if acc then pure true else (KayoBody.lift (__kayo_fn_token_literals (t).ss r)))))))) __k_fi_1); if __k_if_6 then (do let __k_if_7 ← (KayoBody.lift (__kayo_fn_calls_hook t "STRING.token2string")); if __k_if_7 then (pure [T440]) else (pure [T03, T440])) else (pure ([] : List String))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_undomained (ss : (List KoreSentence)) (r : KoreSort) : Bool :=
  Id.run ((match r with | (KoreSort.App n []) => (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SortDecl m _ attrs) => (if (m == n) then (pure (!(__kayo_fn_bare attrs "hasDomainValues"))) else pure false) | _ => (pure false)))) __k_fi_1) | _ => (pure false)) : Id Bool)
def __kayo_fn_world_sorts (t : Text) : Outcome (List String) :=
  ((do let __k_fl_0 ← (pure (t).hooked); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc h => (do let __k_if_3 ← (do let __k_sc_2 ← (if (__kayo_fn_has_attr (h).attrs "total") then pure true else (pure (!(__kayo_fn_undomained (t).ss (h).result)))); if __k_sc_2 then pure true else (pure ((h).result == (__kayo_fn_named_sort "SortKItem")))); if __k_if_3 then (pure acc) else (do let __k_if_5 ← (do let __k_sc_4 ← (if (__kayo_fn_has ["IO.open", "IO.tell", "IO.getc", "IO.read"] (h).key) then (pure ((h).result != (__kayo_fn_named_sort "SortK"))) else pure false); if __k_sc_4 then (pure (!(kayoStrStartsWith (__kayo_fn_head_sort (h).result) "SortIO"))) else pure false); if __k_if_5 then (do let __k_b_13 ← (do let __k_if_12 ← (do let __k_fl_6 ← (pure (t).rules); let __k_fi_7 ← (KayoBody.lift (__kayo_fn_calls_symbol (h).name (t).start)); __k_fl_6.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_9 ← (pure __fold_elem); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let r := __k_p2_11; (if b then pure true else (KayoBody.lift (__kayo_fn_calls_symbol (h).name r)))))))) __k_fi_7); if __k_if_12 then (pure [T03, T207_m6points, T787]) else (pure [T207_m6points, T787])); pure (acc ++ __k_b_13)) else (do let __k_if_22 ← (do let __k_sc_15 ← (do let __k_sc_14 ← (if ((h).key == "FFI.free") then (pure ((UInt64.ofNat ((h).args).length) == (1 : UInt64))) else pure false); if __k_sc_14 then (pure ((h).args != [(__kayo_fn_named_sort "SortKItem")])) else pure false); if __k_sc_15 then (do let __k_fl_16 ← (pure (t).rules); let __k_fi_17 ← (pure false); __k_fl_16.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_19 ← (pure __fold_elem); (let __k_p1_20 := (__k_lv_19).1; let __k_p2_21 := (__k_lv_19).2; (let r := __k_p2_21; (if b then pure true else (KayoBody.lift (__kayo_fn_calls_symbol (h).name r)))))))) __k_fi_17) else pure false); if __k_if_22 then (pure (acc ++ [T03, T207_m6points])) else (pure acc))))) __k_fi_1) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_stated_points (t : Text) : Outcome (List String) :=
  ((do let __k_fl_0 ← (do let __k_el_2 ← (KayoBody.lift (__kayo_fn_cell_sets t)); let __k_el_3 ← (KayoBody.lift (__kayo_fn_cell_below t)); let __k_el_4 ← (KayoBody.lift (__kayo_fn_world_sorts t)); let __k_el_5 ← (KayoBody.lift (__kayo_fn_token_written_m6points t)); let __k_el_6 ← (KayoBody.lift (__kayo_fn_beside_owise t)); let __k_el_7 ← (KayoBody.lift (__kayo_fn_range_injective t)); pure [__k_el_2, __k_el_3, __k_el_4, (__kayo_fn_io_members t), (__kayo_fn_token_free t), __k_el_5, __k_el_6, __k_el_7, (__kayo_fn_array_text t), (__kayo_fn_injective_functions t)]); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc xs => (pure (acc ++ xs))) __k_fi_1) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_unbuilt_enums (t : Text) : Bool :=
  Id.run ((let sorts := (__kayo_fn_enum_sorts t); (do let __k_nb_3 ← (do let __k_fl_1 ← (pure (t).ss); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head _ []) [] r attrs) => (if (__kayo_fn_has_attr attrs "constructor") then (pure (__kayo_fn_has_kore_sort sorts r)) else pure false) | _ => (pure false)))) __k_fi_2); pure (!__k_nb_3))) : Id Bool)
@[expose] section
inductive kayo_premise_definedIn where
  | call_premise_defined (fs : (List String)) (p : KorePattern)
inductive kayo_premise_definedOut where
  | ret_premise_defined : Bool → kayo_premise_definedOut
abbrev __kayo_req_premise_defined {ε : Type} (fs : (List String)) (p : KorePattern) : KayoBody kayo_premise_definedIn kayo_premise_definedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_premise_defined fs p)) fun
    | .ret_premise_defined v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_premise_defined (fs : (List String)) (p : KorePattern) : KayoBody kayo_premise_definedIn kayo_premise_definedOut Empty Bool :=
  (match p with | (KorePattern.Ceil _ _ (KorePattern.App (KoreApp.App f _ _))) => (pure (__kayo_fn_has fs f)) | (KorePattern.Implies _ x _) => ((__kayo_req_premise_defined fs x)) | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_premise_defined fs x)))) __k_fi_1) | _ => (pure false))
def kayo_premise_defined_body : kayo_premise_definedIn → KayoBody kayo_premise_definedIn kayo_premise_definedOut Empty kayo_premise_definedOut
  | .call_premise_defined fs p => do let v ← __kayo_body_premise_defined fs p; pure (.ret_premise_defined v)
def kayo_premise_defined_step (r : kayo_premise_definedIn → Outcome kayo_premise_definedOut) (s : kayo_premise_definedIn) := (kayo_premise_defined_body s).run r
theorem kayo_premise_defined_fuel_mono : FuelMono (runFuel kayo_premise_defined_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_premise_defined_body)
def __kayo_fn_premise_defined_fuel (fuel : Nat) (fs : (List String)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_premise_defined_step fuel (.call_premise_defined fs p) with
  | .ret_premise_defined v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_premise_defined := @__kayo_fn_premise_defined_fuel
def __kayo_fn_premise_defined (fs : (List String)) (p : KorePattern) : Outcome Bool := __kayo_fn_premise_defined_fuel defaultFuel fs p
end
def __kayo_fn_stepped_to (t : Text) (ps : (List KorePattern)) (fs : (List String)) : Outcome Bool :=
  ((if ((t).rules != ([] : List (KorePattern × KorePattern))) then (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc f => (if acc then pure true else (do let __k_sc_3 ← (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_calls_symbol f (t).start)); pure (!__k_nb_2)); if __k_sc_3 then (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b p => (if b then pure true else (KayoBody.lift (__kayo_fn_calls_symbol f p)))) __k_fi_5) else pure false))) __k_fi_1) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_uncovered (attrs : (List KoreApp)) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_has_attr attrs "sortInjection") then pure true else (pure (__kayo_fn_has_attr attrs "anywhere"))); if __k_sc_0 then pure true else (pure (__kayo_fn_has_attr attrs "macro"))); if __k_sc_1 then pure true else (pure (__kayo_fn_has_attr attrs "macro-rec"))) : Id Bool)
def __kayo_fn_uncovered_with (t : Text) («by» : String) (other : String) : (List String) :=
  Id.run ((do let __k_lv_6 ← (do let __k_fl_0 ← (pure (t).bodies); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let attrs := __k_p2_5; (if acc then pure true else (pure (__kayo_fn_has_attr attrs "subsort")))))))) __k_fi_1); (let linked := __k_lv_6; (do let __k_fl_7 ← (pure (t).ss); let __k_fi_8 ← (pure ([] : List String)); __k_fl_7.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_16 ← (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (do let __k_if_15 ← (do let __k_sc_13 ← (do let __k_sc_12 ← (do let __k_sc_11 ← (do let __k_sc_10 ← (if (__kayo_fn_has_attr attrs «by») then (pure (!(__kayo_fn_has_attr attrs other))) else pure false); if __k_sc_10 then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_sc_11 then (pure (__kayo_fn_uncovered attrs)) else pure false); if __k_sc_12 then (pure (!(__kayo_fn_stated_value t f))) else pure false); if __k_sc_13 then (do let __k_nb_14 ← (if linked then (pure (__kayo_fn_has_attr attrs "sortInjection")) else pure false); pure (!__k_nb_14)) else pure false); if __k_if_15 then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none)); (match __k_scrut_16 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_8))) : Id (List String))
def __kayo_fn_unfixed_counts (t : Text) (base : KoreEnd) : Outcome (List String) :=
  ((do let __k_lv_0 ← (match base with | (KoreEnd.Finals xs) => (pure xs) | _ => (pure ([] : List KorePattern))); (let ps := __k_lv_0; (let named := (__kayo_fn_uncovered_with t "functional" "total"); (let marked := (__kayo_fn_uncovered_with t "total" "functional"); (do let __k_a_4 ← (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_stepped_to t ps named)); if __k_if_3 then (pure [T397]) else (pure ([] : List String))); let __k_b_13 ← (do let __k_if_5 ← (KayoBody.lift (__kayo_fn_stepped_to t ps marked)); if __k_if_5 then (pure [T03, T464]) else (do let __k_if_12 ← (do let __k_fl_6 ← (pure (t).bodies); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_9 ← (pure __fold_elem); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let body := __k_p1_10; (if acc then pure true else (KayoBody.lift (__kayo_fn_premise_defined marked body)))))))) __k_fi_7); if __k_if_12 then (pure [T464]) else (pure ([] : List String)))); pure (__k_a_4 ++ __k_b_13)))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_with_points (ss : (List KoreSentence)) (start : KorePattern) (rs : (List KoreReading)) (keys : (List (String × String))) (base : KoreEnd) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_text_of ss start)); (let t := __k_lv_0; (do let __k_lv_8 ← (match e with | (KoreEnd.Open ids) => (do let __k_if_2 ← (do let __k_sc_1 ← (if (__kayo_fn_has ids T495_m6points) then pure true else (pure (__kayo_fn_has ids T790))); if __k_sc_1 then (pure (__kayo_fn_unbuilt_enums t)) else pure false); if __k_if_2 then (do let __k_scrut_7 ← (do let __k_fl_3 ← (pure ids); let __k_fi_4 ← (pure ([] : List String)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let id := __fold_el_1; (do let __k_if_6 ← (if (id != T495_m6points) then (pure (id != T790)) else pure false); if __k_if_6 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_4); (match __k_scrut_7 with | [] => (pure base) | more => (pure (KoreEnd.Open more)))) else (pure e)) | _ => (pure e)); (let kept := __k_lv_8; (do let __k_lv_10 ← (do let __k_scrut_9 ← (KayoBody.lift (__kayo_fn_loose_literals t rs base kept)); (match __k_scrut_9 with | (KoreEnd.Open xs) => (pure (Option.some xs)) | (KoreEnd.Unsupported _) => (pure Option.none) | (KoreEnd.Undetermined _) => (pure Option.none) | (KoreEnd.Refused _) => (pure Option.none) | _ => (pure (Option.some ([] : List String))))); (let ids := __k_lv_10; (match ids with | Option.none => (KayoBody.lift (__kayo_fn_loose_literals t rs base kept)) | (Option.some xs) => (do let __k_scrut_23 ← (do let __k_fl_11 ← (do let __k_a_15 ← (do let __k_a_13 ← (KayoBody.lift (__kayo_fn_unfixed_counts t base)); let __k_b_14 ← (KayoBody.lift (__kayo_fn_member_counts t)); pure (__k_a_13 ++ __k_b_14)); let __k_b_18 ← (do let __k_a_16 ← (KayoBody.lift (__kayo_fn_stated_points t)); let __k_b_17 ← (KayoBody.lift (__kayo_fn_beside_points t xs)); pure (__k_a_16 ++ __k_b_17)); pure (__k_a_15 ++ __k_b_18)); let __k_fi_12 ← (pure ([] : List String)); __k_fl_11.foldlM (fun __fold_acc_2 __fold_el_3 => (let id := __fold_el_3; (do let __k_if_22 ← (if (__kayo_fn_not_given rs keys id) then (do let __k_nb_21 ← (do let __k_sc_20 ← (if (kept == base) then (pure (__kayo_fn_no_model base)) else pure false); if __k_sc_20 then (if (id == T03) then pure true else (pure (id == T207_m6points))) else pure false); pure (!__k_nb_21)) else pure false); if __k_if_22 then (pure (__fold_acc_2 ++ [__fold_el_3])) else (pure __fold_acc_2)))) __k_fi_12); (match __k_scrut_23 with | [] => (KayoBody.lift (__kayo_fn_loose_literals t rs base kept)) | more => (do let __k_ca_26 ← (do let __k_fl_24 ← (pure more); let __k_fi_25 ← (pure xs); __k_fl_24.foldlM (fun acc id => (KayoBody.lift (__kayo_fn_insert_sorted_uniq id acc))) __k_fi_25); pure (KoreEnd.Open __k_ca_26))))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)

end KayoSpec
