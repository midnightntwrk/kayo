module
public import Spec.BuiltinsJsonCmp
public import Spec.BuiltinsJsonCanon
public import Spec.BuiltinsScalar

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_above (es : (List (KoreSort × KoreSort))) (a : KoreSort) : (List KoreSort) :=
  Id.run ((do let __k_lv_7 ← (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_3).1; let __k_p2_6 := (__k_lv_3).2; (let x := __k_p1_5; (let y := __k_p2_6; (do let __k_if_4 ← (if (x == a) then (pure (!(__kayo_fn_has_kore_sort acc y))) else pure false); if __k_if_4 then (pure (acc ++ [y])) else (pure acc)))))))) __k_fi_1); (let first := __k_lv_7; (do let __k_fl_8 ← (pure es); let __k_fi_9 ← (pure first); __k_fl_8.foldlM (fun __fold_acc_1 __fold_elem_1 => (let seen := __fold_acc_1; (do let __k_lv_11 ← (pure __fold_elem_1); (do let __k_fl_12 ← (pure es); let __k_fi_13 ← (pure seen); __k_fl_12.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_15 ← (pure __fold_elem); (let __k_p1_17 := (__k_lv_15).1; let __k_p2_18 := (__k_lv_15).2; (let x := __k_p1_17; (let y := __k_p2_18; (do let __k_if_16 ← (if (__kayo_fn_has_kore_sort acc x) then (pure (!(__kayo_fn_has_kore_sort acc y))) else pure false); if __k_if_16 then (pure (acc ++ [y])) else (pure acc)))))))) __k_fi_13)))) __k_fi_9))) : Id (List KoreSort))
@[expose] def __kayo_fn_below (es : (List (KoreSort × KoreSort))) (a : KoreSort) (b : KoreSort) : Bool :=
  (__kayo_fn_has_kore_sort (__kayo_fn_above es a) b)
@[expose] def __kayo_fn_sort_domain_is (th : Theory) (a : KoreSort) (d : String) : Bool :=
  Id.run ((pure ((__kayo_fn_sort_domain (th).sort_hooks a) == (Option.some d))) : Id Bool)
def __kayo_fn_scalar_domain (th : Theory) (a : KoreSort) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_sort_domain_is th a "STRING.String") then pure true else (pure (__kayo_fn_sort_domain_is th a "INT.Int"))); if __k_sc_0 then pure true else (pure (__kayo_fn_sort_domain_is th a "FLOAT.Float"))); if __k_sc_1 then pure true else (pure (__kayo_fn_sort_domain_is th a "BOOL.Bool"))) : Id Bool)
def __kayo_fn_inherits (th : Theory) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (th).subsorts); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let a := __k_p1_4; (if acc then pure true else (if (__kayo_fn_below (th).subsorts a (__kayo_fn_named_sort JSON_SORT)) then (pure (!(__kayo_fn_scalar_domain th a))) else pure false))))))) __k_fi_1) : Id Bool)
@[expose] def __kayo_fn_reading_is (th : Theory) (key : String) (val : String) : Bool :=
  ((__kayo_fn_reading th key) == (Option.some val))
def __kayo_fn_by_id (th : Theory) : Bool :=
  (__kayo_fn_reading_is th "hook-constant-recognition" "by-id")
@[expose] def __kayo_fn_unhooked (th : Theory) (a : KoreSort) : Bool :=
  Id.run ((match a with | (KoreSort.App n []) => (pure (KayoSet.contains ((th).jw).plain_sorts n)) | _ => (pure false)) : Id Bool)
def __kayo_fn_library (th : Theory) (f : String) (hs : (List KoreSort)) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if ((UInt64.ofNat (hs).length) == (0 : UInt64)) then (pure (__kayo_fn_unhooked th (__kayo_fn_named_sort JSON_SORT))) else pure false); if __k_sc_0 then (pure (!(KayoSet.contains ((th).jw).loose_fn f))) else pure false); if __k_sc_1 then (do let __k_nb_2 ← (if (__kayo_fn_by_id th) then (pure ((th).jw).ext_byid) else (pure ((th).jw).ext_kw)); pure (!__k_nb_2)) else pure false) : Id Bool)
def __kayo_fn_own_sort (th : Theory) (a : KoreSort) : Bool :=
  Id.run ((if (!(__kayo_fn_below (th).subsorts (__kayo_fn_named_sort JSON_SORT) a)) then (do let __k_fl_0 ← (pure (((th).jw).ctor_at).entries); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let r := __k_p2_5; (if acc then pure true else (pure (r == a)))))))) __k_fi_1) else pure false) : Id Bool)
def __kayo_fn_text_domain (th : Theory) (a : KoreSort) : Bool :=
  (__kayo_fn_sort_domain_is th a "STRING.String")
def __kayo_fn_loose_subsort (th : Theory) : Outcome Bool :=
  ((let es := (th).subsorts; (do let __k_fl_1 ← (pure es); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_11 := (__k_lv_4).1; let __k_p2_12 := (__k_lv_4).2; (let a := __k_p1_11; (let b := __k_p2_12; (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (if acc then pure true else (do let __k_nb_6 ← (do let __k_sc_5 ← (KayoBody.lift (__kayo_fn_ground a)); if __k_sc_5 then (KayoBody.lift (__kayo_fn_ground b)) else pure false); pure (!__k_nb_6))); if __k_sc_7 then pure true else (pure (__kayo_fn_below es a (__kayo_fn_named_sort JSONS_SORT)))); if __k_sc_8 then pure true else (if (__kayo_fn_below es a (__kayo_fn_named_sort JKEY_SORT)) then (pure (!(__kayo_fn_text_domain th a))) else pure false)); if __k_sc_9 then pure true else (do let __k_sc_10 ← (if (b == (__kayo_fn_named_sort JSON_SORT)) then (pure (!(__kayo_fn_scalar_domain th a))) else pure false); if __k_sc_10 then (pure (!(__kayo_fn_own_sort th a))) else pure false)))))))) __k_fi_2)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_by_reading (th : Theory) (key : String) : Ruled :=
  (if (__kayo_fn_reading_is th key "converted") then (Ruled.Value ) else (if (__kayo_fn_reading_is th key "syntax") then (Ruled.Nothing ) else (Ruled.Silent )))
@[expose] def __kayo_fn_class_join (a : Int) (b : Int) : Int :=
  (if (decide (a ≤ b)) then b else a)
def __kayo_fn_cast (th : Theory) (g : String) (gs : (List KoreSort)) : Bool :=
  Id.run ((match gs with | (a :: [b]) => (do let __k_sc_0 ← (if (g == "inj") then (pure ((th).jw).injects) else pure false); if __k_sc_0 then (pure (__kayo_fn_below (th).subsorts a b)) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_key_class (th : Theory) (p : KorePattern) : Int :=
  Id.run ((match p with | (KorePattern.App (KoreApp.App g (a :: [b]) [(KorePattern.Dv d _)])) => (do let __k_if_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_cast th g [a, b]) then (pure (b == (__kayo_fn_named_sort JKEY_SORT))) else pure false); if __k_sc_0 then (pure (d == a)) else pure false); if __k_sc_1 then (pure (__kayo_fn_text_domain th a)) else pure false); if __k_if_2 then (pure WRITTEN) else (pure UNRULED)) | _ => (pure UNRULED)) : Id Int)
def __kayo_fn_kind (th : Theory) (g : String) (gs : (List KoreSort)) : (Option String) :=
  Id.run ((if ((UInt64.ofNat (gs).length) == (0 : UInt64)) then (do let __k_m_0 ← (if (__kayo_fn_by_id th) then (pure ((th).jw).byid) else (pure ((th).jw).bykw)); pure (KayoMap.get __k_m_0 g)) else (pure Option.none)) : Id (Option String))
def __kayo_fn_constructs (th : Theory) (name : String) (a : KoreSort) : Bool :=
  Id.run ((pure ((KayoMap.get ((th).jw).ctor_at name) == (Option.some a))) : Id Bool)
def __kayo_fn_literal_class (th : Theory) (a : KoreSort) (raw : String) : Outcome Int :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); (let text := __k_lv_0; (do let __k_if_3 ← (do let __k_sc_2 ← (if (__kayo_fn_text_domain th a) then pure true else (if (__kayo_fn_sort_domain_is th a "INT.Int") then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_int_literal text)); pure (__k_cmp_1 != Option.none)) else pure false)); if __k_sc_2 then pure true else (if (__kayo_fn_sort_domain_is th a "BOOL.Bool") then (pure ((__kayo_fn_bool_literal text) != Option.none)) else pure false)); if __k_if_3 then (pure WRITTEN) else (pure UNRULED)))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] section
inductive kayo_items_classIn where
  | call_items_class (th : Theory) (object : Bool) (p : KorePattern)
  | call_member_class (th : Theory) (p : KorePattern)
  | call_value_class (th : Theory) (p : KorePattern)
inductive kayo_items_classOut where
  | ret_items_class : Int → kayo_items_classOut
  | ret_member_class : Int → kayo_items_classOut
  | ret_value_class : Int → kayo_items_classOut
abbrev __kayo_req_items_class {ε : Type} (th : Theory) (object : Bool) (p : KorePattern) : KayoBody kayo_items_classIn kayo_items_classOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_items_class th object p)) fun
    | .ret_items_class v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_member_class {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_items_classIn kayo_items_classOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_member_class th p)) fun
    | .ret_member_class v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_value_class {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_items_classIn kayo_items_classOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_value_class th p)) fun
    | .ret_value_class v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_items_class (th : Theory) (object : Bool) (p : KorePattern) : KayoBody kayo_items_classIn kayo_items_classOut Empty Int :=
  (match p with | (KorePattern.App (KoreApp.App g gs ps)) => (let __k_scrut_0 := ((__kayo_fn_kind th g gs), ps); (match __k_scrut_0 with | ((Option.some k), []) => (if (k == "nil") then (pure WRITTEN) else (pure UNRULED)) | ((Option.some k), (x :: [xs])) => (if (k == "cons") then (do let __k_arg_1 ← (if object then ((__kayo_req_member_class th x)) else ((__kayo_req_value_class th x))); let __k_arg_2 ← ((__kayo_req_items_class th object xs)); pure (__kayo_fn_class_join __k_arg_1 __k_arg_2)) else (pure UNRULED)) | _ => (pure UNRULED))) | _ => (pure UNRULED))
def __kayo_body_member_class (th : Theory) (p : KorePattern) : KayoBody kayo_items_classIn kayo_items_classOut Empty Int :=
  (match p with | (KorePattern.App (KoreApp.App g gs (k :: [v]))) => (if ((__kayo_fn_kind th g gs) == (Option.some "entry")) then (do let __k_arg_0 ← ((__kayo_req_value_class th v)); pure (__kayo_fn_class_join (__kayo_fn_key_class th k) __k_arg_0)) else (pure LOOSE)) | _ => (pure LOOSE))
def __kayo_body_value_class (th : Theory) (p : KorePattern) : KayoBody kayo_items_classIn kayo_items_classOut Empty Int :=
  (match p with | (KorePattern.App (KoreApp.App g gs ps)) => (let __k_scrut_0 := (gs, ps); (match __k_scrut_0 with | ([], []) => (if ((__kayo_fn_kind th g gs) == (Option.some "null")) then (pure WRITTEN) else (pure UNRULED)) | ([], [m]) => (let __k_scrut_1 := (__kayo_fn_kind th g gs); (match __k_scrut_1 with | (Option.some k) => (if (k == "object") then ((__kayo_req_items_class th true m)) else (if (k == "array") then ((__kayo_req_items_class th false m)) else (pure UNRULED))) | Option.none => (pure UNRULED))) | ((a :: [b]), [(KorePattern.Dv d raw)]) => (do let __k_if_3 ← (do let __k_sc_2 ← (if (__kayo_fn_cast th g gs) then (pure (b == (__kayo_fn_named_sort JSON_SORT))) else pure false); if __k_sc_2 then (pure (d == a)) else pure false); if __k_if_3 then (KayoBody.lift (__kayo_fn_literal_class th a raw)) else (pure UNRULED)) | ((a :: [b]), [(KorePattern.App (KoreApp.App h [] _))]) => (do let __k_if_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (if (__kayo_fn_cast th g gs) then (pure (b == (__kayo_fn_named_sort JSON_SORT))) else pure false); if __k_sc_4 then (pure (__kayo_fn_unhooked th a)) else pure false); if __k_sc_5 then (pure (__kayo_fn_constructs th h a)) else pure false); if __k_sc_6 then (pure (!(__kayo_fn_below (th).subsorts (__kayo_fn_named_sort JSON_SORT) a))) else pure false); if __k_if_7 then (pure FOREIGN) else (pure UNRULED)) | _ => (pure UNRULED))) | _ => (pure UNRULED))
def kayo_items_class_body : kayo_items_classIn → KayoBody kayo_items_classIn kayo_items_classOut Empty kayo_items_classOut
  | .call_items_class th object p => do let v ← __kayo_body_items_class th object p; pure (.ret_items_class v)
  | .call_member_class th p => do let v ← __kayo_body_member_class th p; pure (.ret_member_class v)
  | .call_value_class th p => do let v ← __kayo_body_value_class th p; pure (.ret_value_class v)
def kayo_items_class_step (r : kayo_items_classIn → Outcome kayo_items_classOut) (s : kayo_items_classIn) := (kayo_items_class_body s).run r
theorem kayo_items_class_fuel_mono : FuelMono (runFuel kayo_items_class_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_items_class_body)
theorem kayo_items_class_step_eq (__r : kayo_items_classIn → Outcome kayo_items_classOut) (th : Theory) (object : Bool) (p : KorePattern) :
    kayo_items_class_step __r (.call_items_class th object p) =
      KayoProg.run (do let v ← __kayo_body_items_class th object p; pure (.ret_items_class v)) __r := rfl
abbrev kayo_member_classIn := kayo_items_classIn
abbrev kayo_member_classOut := kayo_items_classOut
abbrev kayo_member_class_step := kayo_items_class_step
theorem kayo_member_class_fuel_mono : FuelMono (runFuel kayo_member_class_step) := kayo_items_class_fuel_mono
theorem kayo_member_class_step_eq (__r : kayo_items_classIn → Outcome kayo_items_classOut) (th : Theory) (p : KorePattern) :
    kayo_member_class_step __r (.call_member_class th p) =
      KayoProg.run (do let v ← __kayo_body_member_class th p; pure (.ret_member_class v)) __r := rfl
abbrev kayo_value_classIn := kayo_items_classIn
abbrev kayo_value_classOut := kayo_items_classOut
abbrev kayo_value_class_step := kayo_items_class_step
theorem kayo_value_class_fuel_mono : FuelMono (runFuel kayo_value_class_step) := kayo_items_class_fuel_mono
theorem kayo_value_class_step_eq (__r : kayo_items_classIn → Outcome kayo_items_classOut) (th : Theory) (p : KorePattern) :
    kayo_value_class_step __r (.call_value_class th p) =
      KayoProg.run (do let v ← __kayo_body_value_class th p; pure (.ret_value_class v)) __r := rfl
def __kayo_fn_items_class_fuel (fuel : Nat) (th : Theory) (object : Bool) (p : KorePattern) : Outcome Int := do
  match ← runFuel kayo_items_class_step fuel (.call_items_class th object p) with
  | .ret_items_class v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_items_class := @__kayo_fn_items_class_fuel
def __kayo_fn_items_class (th : Theory) (object : Bool) (p : KorePattern) : Outcome Int := __kayo_fn_items_class_fuel defaultFuel th object p
def __kayo_fn_member_class_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Int := do
  match ← runFuel kayo_items_class_step fuel (.call_member_class th p) with
  | .ret_member_class v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_member_class := @__kayo_fn_member_class_fuel
def __kayo_fn_member_class (th : Theory) (p : KorePattern) : Outcome Int := __kayo_fn_member_class_fuel defaultFuel th p
def __kayo_fn_value_class_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Int := do
  match ← runFuel kayo_items_class_step fuel (.call_value_class th p) with
  | .ret_value_class v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_value_class := @__kayo_fn_value_class_fuel
def __kayo_fn_value_class (th : Theory) (p : KorePattern) : Outcome Int := __kayo_fn_value_class_fuel defaultFuel th p
end
@[expose] def __kayo_fn_top_class (th : Theory) (p : KorePattern) : Outcome Int :=
  ((match p with | (KorePattern.App (KoreApp.App g gs (k :: [v]))) => (if ((__kayo_fn_kind th g gs) == (Option.some "entry")) then (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_value_class th v)); pure (__kayo_fn_class_join (__kayo_fn_key_class th k) __k_arg_0)); pure (__kayo_fn_class_join FOREIGN __k_arg_1)) else (KayoBody.lift (__kayo_fn_value_class th p))) | _ => (KayoBody.lift (__kayo_fn_value_class th p))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_ruled (th : Theory) (p : KorePattern) : Outcome Ruled :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_top_class th p)); (let c := __k_lv_0; (if (c == WRITTEN) then (pure Ruled.Value) else (if (c == FOREIGN) then (pure (__kayo_fn_by_reading th "json2string-non-json-term")) else (if (c == LOOSE) then (pure (__kayo_fn_by_reading th "json2string-object-non-entry")) else (pure Ruled.Silent)))))) : KayoBody Unit Unit Empty Ruled).run (fun _ => .timeout)
@[expose] section
inductive kayo_singleIn where
  | call_single (th : Theory) (p : KorePattern)
inductive kayo_singleOut where
  | ret_single : Bool → kayo_singleOut
abbrev __kayo_req_single {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_singleIn kayo_singleOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_single th p)) fun
    | .ret_single v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_single (th : Theory) (p : KorePattern) : KayoBody kayo_singleIn kayo_singleOut Empty Bool :=
  (match p with | (KorePattern.Dv s raw) => (do let __k_sc_2 ← (if (__kayo_fn_text_domain th s) then pure true else (if (__kayo_fn_sort_domain_is th s "INT.Int") then (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_int_literal __k_arg_0)); pure (__k_cmp_1 != Option.none)) else pure false)); if __k_sc_2 then pure true else (if (__kayo_fn_sort_domain_is th s "BOOL.Bool") then (do let __k_cmp_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); pure (__kayo_fn_bool_literal __k_arg_3)); pure (__k_cmp_4 != Option.none)) else pure false)) | (KorePattern.App (KoreApp.App f _ ps)) => (if (KayoSet.contains (th).total f) then (do let __k_fl_5 ← (pure ps); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc x => (if acc then ((__kayo_req_single th x)) else pure false)) __k_fi_6) else pure false) | _ => (pure false))
def kayo_single_body : kayo_singleIn → KayoBody kayo_singleIn kayo_singleOut Empty kayo_singleOut
  | .call_single th p => do let v ← __kayo_body_single th p; pure (.ret_single v)
def kayo_single_step (r : kayo_singleIn → Outcome kayo_singleOut) (s : kayo_singleIn) := (kayo_single_body s).run r
theorem kayo_single_fuel_mono : FuelMono (runFuel kayo_single_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_single_body)
def __kayo_fn_single_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_single_step fuel (.call_single th p) with
  | .ret_single v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_single := @__kayo_fn_single_fuel
def __kayo_fn_single (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_single_fuel defaultFuel th p
end
def __kayo_fn_unextended (th : Theory) (f : String) (hs : (List KoreSort)) : Outcome Bool :=
  ((do let __k_sc_1 ← (if (__kayo_fn_library th f hs) then (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_loose_subsort th)); pure (!__k_nb_0)) else pure false); if __k_sc_1 then (if (__kayo_fn_reading_is th "json-subsort-extension" "own-sort-productions") then pure true else (pure (!(__kayo_fn_inherits th)))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_unruled_json (th : Theory) : JwOut :=
  (if (__kayo_fn_reading_is th "function-application-without-equation" "closure-none") then (JwOut.NoVal ) else (if (__kayo_fn_reading_is th "function-application-without-equation" "any-member") then (JwOut.Itself true) else (JwOut.Unknown )))
@[expose] def __kayo_fn_blank (c : Int) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (c == (32 : Int)) then pure true else (pure (c == (9 : Int)))); if __k_sc_0 then pure true else (pure (c == (10 : Int)))); if __k_sc_1 then pure true else (pure (c == (13 : Int)))) : Id Bool)
def __kayo_fn_cp (cs : (List Int)) (i : Int) : Int :=
  Id.run ((if (decide (i < (0 : Int))) then (pure NONE_CP) else (pure (kayoListGetOr cs (UInt64.ofInt i) NONE_CP))) : Id Int)
@[expose] section
inductive kayo_skipIn where
  | call_skip (cs : (List Int)) (i : Int)
inductive kayo_skipOut where
  | ret_skip : Int → kayo_skipOut
abbrev __kayo_req_skip {ε : Type} (cs : (List Int)) (i : Int) : KayoBody kayo_skipIn kayo_skipOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_skip cs i)) fun
    | .ret_skip v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_skip (cs : (List Int)) (i : Int) : KayoBody kayo_skipIn kayo_skipOut Empty Int :=
  (if (__kayo_fn_blank (__kayo_fn_cp cs i)) then (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); (__kayo_req_skip cs __k_arg_0)) else (pure i))
def kayo_skip_body : kayo_skipIn → KayoBody kayo_skipIn kayo_skipOut Empty kayo_skipOut
  | .call_skip cs i => do let v ← __kayo_body_skip cs i; pure (.ret_skip v)
def kayo_skip_step (r : kayo_skipIn → Outcome kayo_skipOut) (s : kayo_skipIn) := (kayo_skip_body s).run r
theorem kayo_skip_fuel_mono : FuelMono (runFuel kayo_skip_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_skip_body)
def __kayo_fn_skip_fuel (fuel : Nat) (cs : (List Int)) (i : Int) : Outcome Int := do
  match ← runFuel kayo_skip_step fuel (.call_skip cs i) with
  | .ret_skip v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_skip := @__kayo_fn_skip_fuel
def __kayo_fn_skip (cs : (List Int)) (i : Int) : Outcome Int := __kayo_fn_skip_fuel defaultFuel cs i
end
@[expose] def __kayo_fn_digit (c : Int) : Bool :=
  Id.run ((if (decide (c >= (48 : Int))) then (pure (decide (c <= (57 : Int)))) else pure false) : Id Bool)
@[expose] section
inductive kayo_digitsIn where
  | call_digits (cs : (List Int)) (i : Int)
inductive kayo_digitsOut where
  | ret_digits : Int → kayo_digitsOut
abbrev __kayo_req_digits {ε : Type} (cs : (List Int)) (i : Int) : KayoBody kayo_digitsIn kayo_digitsOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_digits cs i)) fun
    | .ret_digits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_digits (cs : (List Int)) (i : Int) : KayoBody kayo_digitsIn kayo_digitsOut Empty Int :=
  (if (__kayo_fn_digit (__kayo_fn_cp cs i)) then (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); (__kayo_req_digits cs __k_arg_0)) else (pure i))
def kayo_digits_body : kayo_digitsIn → KayoBody kayo_digitsIn kayo_digitsOut Empty kayo_digitsOut
  | .call_digits cs i => do let v ← __kayo_body_digits cs i; pure (.ret_digits v)
def kayo_digits_step (r : kayo_digitsIn → Outcome kayo_digitsOut) (s : kayo_digitsIn) := (kayo_digits_body s).run r
theorem kayo_digits_fuel_mono : FuelMono (runFuel kayo_digits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_digits_body)
def __kayo_fn_digits_fuel (fuel : Nat) (cs : (List Int)) (i : Int) : Outcome Int := do
  match ← runFuel kayo_digits_step fuel (.call_digits cs i) with
  | .ret_digits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_digits := @__kayo_fn_digits_fuel
def __kayo_fn_digits (cs : (List Int)) (i : Int) : Outcome Int := __kayo_fn_digits_fuel defaultFuel cs i
end
def __kayo_fn_some_digits (cs : (List Int)) (i : Int) : Outcome (Option Int) :=
  ((if (__kayo_fn_digit (__kayo_fn_cp cs i)) then (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoBody.lift (__kayo_fn_digits cs __k_arg_0)); pure (Option.some __k_arg_1)) else (pure Option.none)) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_exponent (cs : (List Int)) (i : Int) : Outcome (Option Int) :=
  ((let c := (__kayo_fn_cp cs i); (do let __k_if_1 ← (if (c == (101 : Int)) then pure true else (pure (c == (69 : Int)))); if __k_if_1 then (do let __k_lv_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); pure (__kayo_fn_cp cs __k_arg_2)); (let s := __k_lv_3; (if (s == NONE_CP) then (pure Option.none) else (do let __k_if_4 ← (if (s == (43 : Int)) then pure true else (pure (s == (45 : Int)))); if __k_if_4 then (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kAdd i (2 : Int))); KayoBody.lift (__kayo_fn_some_digits cs __k_arg_5)) else (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoBody.lift (__kayo_fn_some_digits cs __k_arg_6)))))) else (pure (Option.some i)))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_fraction (cs : (List Int)) (i : Int) : Outcome (Option Int) :=
  ((if ((__kayo_fn_cp cs i) == (46 : Int)) then (do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoBody.lift (__kayo_fn_some_digits cs __k_arg_0)); (match __k_scrut_1 with | (Option.some j) => (KayoBody.lift (__kayo_fn_exponent cs j)) | Option.none => (pure Option.none))) else (KayoBody.lift (__kayo_fn_exponent cs i))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_magnitude (cs : (List Int)) (i : Int) : Outcome (Option Int) :=
  ((let c := (__kayo_fn_cp cs i); (if (c == (48 : Int)) then (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoBody.lift (__kayo_fn_fraction cs __k_arg_1)) else (if (__kayo_fn_digit c) then (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoBody.lift (__kayo_fn_digits cs __k_arg_2)); KayoBody.lift (__kayo_fn_fraction cs __k_arg_3)) else (pure Option.none)))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_json_number (cs : (List Int)) (i : Int) : Outcome (Option Int) :=
  ((if ((__kayo_fn_cp cs i) == (45 : Int)) then (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoBody.lift (__kayo_fn_magnitude cs __k_arg_0)) else (KayoBody.lift (__kayo_fn_magnitude cs i))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_hex_digit (c : Int) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (__kayo_fn_digit c) then pure true else (if (decide (c >= (65 : Int))) then (pure (decide (c <= (70 : Int)))) else pure false)); if __k_sc_0 then pure true else (if (decide (c >= (97 : Int))) then (pure (decide (c <= (102 : Int)))) else pure false)) : Id Bool)
@[expose] def __kayo_fn_simple_escape (c : Int) : Bool :=
  Id.run ((do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (c == (34 : Int)) then pure true else (pure (c == (92 : Int)))); if __k_sc_0 then pure true else (pure (c == (47 : Int)))); if __k_sc_1 then pure true else (pure (c == (98 : Int)))); if __k_sc_2 then pure true else (pure (c == (102 : Int)))); if __k_sc_3 then pure true else (pure (c == (110 : Int)))); if __k_sc_4 then pure true else (pure (c == (114 : Int)))); if __k_sc_5 then pure true else (pure (c == (116 : Int)))) : Id Bool)
@[expose] section
inductive kayo_json_quotedIn where
  | call_json_quoted (cs : (List Int)) (i : Int) (place : Int)
inductive kayo_json_quotedOut where
  | ret_json_quoted : (Option Int) → kayo_json_quotedOut
abbrev __kayo_req_json_quoted {ε : Type} (cs : (List Int)) (i : Int) (place : Int) : KayoBody kayo_json_quotedIn kayo_json_quotedOut ε (Option Int) :=
  KayoBody.bind (KayoBody.request (.call_json_quoted cs i place)) fun
    | .ret_json_quoted v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_json_quoted (cs : (List Int)) (i : Int) (place : Int) : KayoBody kayo_json_quotedIn kayo_json_quotedOut Empty (Option Int) :=
  (let c := (__kayo_fn_cp cs i); (if (c == NONE_CP) then (pure Option.none) else (if (place == (0 : Int)) then (if (c == (34 : Int)) then (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); pure (Option.some __k_arg_1)) else (if (c == (92 : Int)) then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); (__kayo_req_json_quoted cs __k_arg_2 (1 : Int))) else (if (decide (c < (32 : Int))) then (pure Option.none) else (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); (__kayo_req_json_quoted cs __k_arg_3 (0 : Int)))))) else (if (place == (1 : Int)) then (if (c == (117 : Int)) then (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); (__kayo_req_json_quoted cs __k_arg_4 (5 : Int))) else (if (__kayo_fn_simple_escape c) then (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); (__kayo_req_json_quoted cs __k_arg_5 (0 : Int))) else (pure Option.none))) else (if (__kayo_fn_hex_digit c) then (if (place == (2 : Int)) then (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); (__kayo_req_json_quoted cs __k_arg_6 (0 : Int))) else (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); let __k_arg_8 ← (KayoLift.kLift (KayoInt.kSub place (1 : Int))); (__kayo_req_json_quoted cs __k_arg_7 __k_arg_8))) else (pure Option.none))))))
def kayo_json_quoted_body : kayo_json_quotedIn → KayoBody kayo_json_quotedIn kayo_json_quotedOut Empty kayo_json_quotedOut
  | .call_json_quoted cs i place => do let v ← __kayo_body_json_quoted cs i place; pure (.ret_json_quoted v)
def kayo_json_quoted_step (r : kayo_json_quotedIn → Outcome kayo_json_quotedOut) (s : kayo_json_quotedIn) := (kayo_json_quoted_body s).run r
theorem kayo_json_quoted_fuel_mono : FuelMono (runFuel kayo_json_quoted_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_json_quoted_body)
def __kayo_fn_json_quoted_fuel (fuel : Nat) (cs : (List Int)) (i : Int) (place : Int) : Outcome (Option Int) := do
  match ← runFuel kayo_json_quoted_step fuel (.call_json_quoted cs i place) with
  | .ret_json_quoted v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_json_quoted := @__kayo_fn_json_quoted_fuel
def __kayo_fn_json_quoted (cs : (List Int)) (i : Int) (place : Int) : Outcome (Option Int) := __kayo_fn_json_quoted_fuel defaultFuel cs i place
end
def __kayo_fn_scan_of (o : (Option Int)) : Scan :=
  (match o with | (Option.some i) => (Scan.Rest i) | Option.none => (Scan.Reject ))
@[expose] section
inductive kayo_word_atIn where
  | call_word_at (cs : (List Int)) (i : Int) (name : (List Int))
inductive kayo_word_atOut where
  | ret_word_at : (Option Int) → kayo_word_atOut
abbrev __kayo_req_word_at {ε : Type} (cs : (List Int)) (i : Int) (name : (List Int)) : KayoBody kayo_word_atIn kayo_word_atOut ε (Option Int) :=
  KayoBody.bind (KayoBody.request (.call_word_at cs i name)) fun
    | .ret_word_at v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_word_at (cs : (List Int)) (i : Int) (name : (List Int)) : KayoBody kayo_word_atIn kayo_word_atOut Empty (Option Int) :=
  (match name with | [] => (pure (Option.some i)) | (c :: rest) => (if ((__kayo_fn_cp cs i) == c) then (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); (__kayo_req_word_at cs __k_arg_0 rest)) else (pure Option.none)))
def kayo_word_at_body : kayo_word_atIn → KayoBody kayo_word_atIn kayo_word_atOut Empty kayo_word_atOut
  | .call_word_at cs i name => do let v ← __kayo_body_word_at cs i name; pure (.ret_word_at v)
def kayo_word_at_step (r : kayo_word_atIn → Outcome kayo_word_atOut) (s : kayo_word_atIn) := (kayo_word_at_body s).run r
theorem kayo_word_at_fuel_mono : FuelMono (runFuel kayo_word_at_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_word_at_body)
def __kayo_fn_word_at_fuel (fuel : Nat) (cs : (List Int)) (i : Int) (name : (List Int)) : Outcome (Option Int) := do
  match ← runFuel kayo_word_at_step fuel (.call_word_at cs i name) with
  | .ret_word_at v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_word_at := @__kayo_fn_word_at_fuel
def __kayo_fn_word_at (cs : (List Int)) (i : Int) (name : (List Int)) : Outcome (Option Int) := __kayo_fn_word_at_fuel defaultFuel cs i name
end
@[expose] section
inductive kayo_itemsIn where
  | call_items (fuel : Int) (cs : (List Int)) (i : Int)
  | call_members (fuel : Int) (cs : (List Int)) (i : Int)
  | call_value (fuel : Int) (cs : (List Int)) (i : Int)
inductive kayo_itemsOut where
  | ret_items : Scan → kayo_itemsOut
  | ret_members : Scan → kayo_itemsOut
  | ret_value : Scan → kayo_itemsOut
abbrev __kayo_req_items {ε : Type} (fuel : Int) (cs : (List Int)) (i : Int) : KayoBody kayo_itemsIn kayo_itemsOut ε Scan :=
  KayoBody.bind (KayoBody.request (.call_items fuel cs i)) fun
    | .ret_items v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_members {ε : Type} (fuel : Int) (cs : (List Int)) (i : Int) : KayoBody kayo_itemsIn kayo_itemsOut ε Scan :=
  KayoBody.bind (KayoBody.request (.call_members fuel cs i)) fun
    | .ret_members v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_value {ε : Type} (fuel : Int) (cs : (List Int)) (i : Int) : KayoBody kayo_itemsIn kayo_itemsOut ε Scan :=
  KayoBody.bind (KayoBody.request (.call_value fuel cs i)) fun
    | .ret_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_items (fuel : Int) (cs : (List Int)) (i : Int) : KayoBody kayo_itemsIn kayo_itemsOut Empty Scan :=
  (if (decide (fuel <= (0 : Int))) then (pure Scan.Exhausted) else (do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); (__kayo_req_value __k_arg_0 cs i)); (match __k_scrut_1 with | (Scan.Rest after) => (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_skip cs after)); (let j := __k_lv_2; (let d := (__kayo_fn_cp cs j); (if (d == (44 : Int)) then (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); let __k_arg_6 ← (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kAdd j (1 : Int))); KayoBody.lift (__kayo_fn_skip cs __k_arg_5)); (__kayo_req_items __k_arg_4 cs __k_arg_6)) else (if (d == (93 : Int)) then (do let __k_ca_7 ← (KayoLift.kLift (KayoInt.kAdd j (1 : Int))); pure (Scan.Rest __k_ca_7)) else (pure Scan.Reject)))))) | other => (pure other))))
def __kayo_body_members (fuel : Int) (cs : (List Int)) (i : Int) : KayoBody kayo_itemsIn kayo_itemsOut Empty Scan :=
  (if (decide (fuel <= (0 : Int))) then (pure Scan.Exhausted) else (if ((__kayo_fn_cp cs i) != (34 : Int)) then (pure Scan.Reject) else (do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoBody.lift (__kayo_fn_json_quoted cs __k_arg_0 (0 : Int))); (match __k_scrut_1 with | Option.none => (pure Scan.Reject) | (Option.some q) => (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_skip cs q)); (let j := __k_lv_2; (if ((__kayo_fn_cp cs j) != (58 : Int)) then (pure Scan.Reject) else (do let __k_scrut_6 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); let __k_arg_5 ← (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd j (1 : Int))); KayoBody.lift (__kayo_fn_skip cs __k_arg_4)); (__kayo_req_value __k_arg_3 cs __k_arg_5)); (match __k_scrut_6 with | (Scan.Rest after) => (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_skip cs after)); (let k := __k_lv_7; (let d := (__kayo_fn_cp cs k); (if (d == (44 : Int)) then (do let __k_arg_9 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); let __k_arg_11 ← (do let __k_arg_10 ← (KayoLift.kLift (KayoInt.kAdd k (1 : Int))); KayoBody.lift (__kayo_fn_skip cs __k_arg_10)); (__kayo_req_members __k_arg_9 cs __k_arg_11)) else (if (d == (125 : Int)) then (do let __k_ca_12 ← (KayoLift.kLift (KayoInt.kAdd k (1 : Int))); pure (Scan.Rest __k_ca_12)) else (pure Scan.Reject)))))) | other => (pure other))))))))))
def __kayo_body_value (fuel : Int) (cs : (List Int)) (i : Int) : KayoBody kayo_itemsIn kayo_itemsOut Empty Scan :=
  (if (decide (fuel <= (0 : Int))) then (pure Scan.Exhausted) else (let c := (__kayo_fn_cp cs i); (if (c == NONE_CP) then (pure Scan.Reject) else (if (c == (123 : Int)) then (do let __k_lv_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoBody.lift (__kayo_fn_skip cs __k_arg_1)); (let j := __k_lv_2; (let d := (__kayo_fn_cp cs j); (if (d == NONE_CP) then (pure Scan.Reject) else (if (d == (125 : Int)) then (do let __k_ca_4 ← (KayoLift.kLift (KayoInt.kAdd j (1 : Int))); pure (Scan.Rest __k_ca_4)) else (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); (__kayo_req_members __k_arg_5 cs j))))))) else (if (c == (91 : Int)) then (do let __k_lv_7 ← (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoBody.lift (__kayo_fn_skip cs __k_arg_6)); (let j := __k_lv_7; (let d := (__kayo_fn_cp cs j); (if (d == NONE_CP) then (pure Scan.Reject) else (if (d == (93 : Int)) then (do let __k_ca_9 ← (KayoLift.kLift (KayoInt.kAdd j (1 : Int))); pure (Scan.Rest __k_ca_9)) else (do let __k_arg_10 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); (__kayo_req_items __k_arg_10 cs j))))))) else (if (c == (34 : Int)) then (do let __k_arg_12 ← (do let __k_arg_11 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoBody.lift (__kayo_fn_json_quoted cs __k_arg_11 (0 : Int))); pure (__kayo_fn_scan_of __k_arg_12)) else (do let __k_if_13 ← (if (c == (45 : Int)) then pure true else (pure (__kayo_fn_digit c))); if __k_if_13 then (do let __k_arg_14 ← (KayoBody.lift (__kayo_fn_json_number cs i)); pure (__kayo_fn_scan_of __k_arg_14)) else (if (c == (116 : Int)) then (do let __k_arg_15 ← (KayoBody.lift (__kayo_fn_word_at cs i [(116 : Int), (114 : Int), (117 : Int), (101 : Int)])); pure (__kayo_fn_scan_of __k_arg_15)) else (if (c == (102 : Int)) then (do let __k_arg_16 ← (KayoBody.lift (__kayo_fn_word_at cs i [(102 : Int), (97 : Int), (108 : Int), (115 : Int), (101 : Int)])); pure (__kayo_fn_scan_of __k_arg_16)) else (if (c == (110 : Int)) then (do let __k_arg_17 ← (KayoBody.lift (__kayo_fn_word_at cs i [(110 : Int), (117 : Int), (108 : Int), (108 : Int)])); pure (__kayo_fn_scan_of __k_arg_17)) else (pure Scan.Reject)))))))))))
def kayo_items_body : kayo_itemsIn → KayoBody kayo_itemsIn kayo_itemsOut Empty kayo_itemsOut
  | .call_items fuel cs i => do let v ← __kayo_body_items fuel cs i; pure (.ret_items v)
  | .call_members fuel cs i => do let v ← __kayo_body_members fuel cs i; pure (.ret_members v)
  | .call_value fuel cs i => do let v ← __kayo_body_value fuel cs i; pure (.ret_value v)
def kayo_items_step (r : kayo_itemsIn → Outcome kayo_itemsOut) (s : kayo_itemsIn) := (kayo_items_body s).run r
theorem kayo_items_fuel_mono : FuelMono (runFuel kayo_items_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_items_body)
theorem kayo_items_step_eq (__r : kayo_itemsIn → Outcome kayo_itemsOut) (fuel : Int) (cs : (List Int)) (i : Int) :
    kayo_items_step __r (.call_items fuel cs i) =
      KayoProg.run (do let v ← __kayo_body_items fuel cs i; pure (.ret_items v)) __r := rfl
abbrev kayo_membersIn := kayo_itemsIn
abbrev kayo_membersOut := kayo_itemsOut
abbrev kayo_members_step := kayo_items_step
theorem kayo_members_fuel_mono : FuelMono (runFuel kayo_members_step) := kayo_items_fuel_mono
theorem kayo_members_step_eq (__r : kayo_itemsIn → Outcome kayo_itemsOut) (fuel : Int) (cs : (List Int)) (i : Int) :
    kayo_members_step __r (.call_members fuel cs i) =
      KayoProg.run (do let v ← __kayo_body_members fuel cs i; pure (.ret_members v)) __r := rfl
abbrev kayo_valueIn := kayo_itemsIn
abbrev kayo_valueOut := kayo_itemsOut
abbrev kayo_value_step := kayo_items_step
theorem kayo_value_fuel_mono : FuelMono (runFuel kayo_value_step) := kayo_items_fuel_mono
theorem kayo_value_step_eq (__r : kayo_itemsIn → Outcome kayo_itemsOut) (fuel : Int) (cs : (List Int)) (i : Int) :
    kayo_value_step __r (.call_value fuel cs i) =
      KayoProg.run (do let v ← __kayo_body_value fuel cs i; pure (.ret_value v)) __r := rfl
def __kayo_fn_items_fuel (fuel' : Nat) (fuel : Int) (cs : (List Int)) (i : Int) : Outcome Scan := do
  match ← runFuel kayo_items_step fuel' (.call_items fuel cs i) with
  | .ret_items v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_items := @__kayo_fn_items_fuel
def __kayo_fn_items (fuel : Int) (cs : (List Int)) (i : Int) : Outcome Scan := __kayo_fn_items_fuel defaultFuel fuel cs i
def __kayo_fn_members_fuel (fuel' : Nat) (fuel : Int) (cs : (List Int)) (i : Int) : Outcome Scan := do
  match ← runFuel kayo_items_step fuel' (.call_members fuel cs i) with
  | .ret_members v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_members := @__kayo_fn_members_fuel
def __kayo_fn_members (fuel : Int) (cs : (List Int)) (i : Int) : Outcome Scan := __kayo_fn_members_fuel defaultFuel fuel cs i
def __kayo_fn_value_fuel (fuel' : Nat) (fuel : Int) (cs : (List Int)) (i : Int) : Outcome Scan := do
  match ← runFuel kayo_items_step fuel' (.call_value fuel cs i) with
  | .ret_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_value := @__kayo_fn_value_fuel
def __kayo_fn_value (fuel : Int) (cs : (List Int)) (i : Int) : Outcome Scan := __kayo_fn_value_fuel defaultFuel fuel cs i
end
@[expose] def __kayo_fn_valid_json (cs : (List Int)) : Outcome (Option Bool) :=
  ((let n := (Int.ofNat (UInt64.ofNat (cs).length).toNat); (do let __k_scrut_4 ← (do let __k_arg_2 ← (do let __k_a_1 ← (KayoLift.kLift (KayoInt.kMul (2 : Int) n)); KayoLift.kLift (KayoInt.kAdd __k_a_1 (2 : Int))); let __k_arg_3 ← (KayoBody.lift (__kayo_fn_skip cs (0 : Int))); KayoBody.lift (__kayo_fn_value __k_arg_2 cs __k_arg_3)); (match __k_scrut_4 with | (Scan.Rest after) => (do let __k_arg_6 ← (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_skip cs after)); pure (__k_cmp_5 == n)); pure (Option.some __k_arg_6)) | (Scan.Reject ) => (pure (Option.some false)) | (Scan.Exhausted ) => (pure Option.none)))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
@[expose] def __kayo_fn_json_hook (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) : Outcome JwOut :=
  ((let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym _ [s] r)) => (match args with | [(KorePattern.Dv u raw)] => (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (key == "JSON.string2json") then (pure (r == (__kayo_fn_named_sort JSON_SORT))) else pure false); if __k_sc_1 then (pure (u == s)) else pure false); if __k_sc_2 then (pure (__kayo_fn_text_domain th s)) else pure false); if __k_sc_3 then (pure (__kayo_fn_library th f hs)) else pure false); if __k_if_4 then (do let __k_scrut_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); KayoBody.lift (__kayo_fn_valid_json __k_arg_5)); (match __k_scrut_6 with | (Option.some true) => (pure (JwOut.Itself true)) | (Option.some false) => (pure JwOut.NoVal) | Option.none => (pure JwOut.Unknown))) else (pure JwOut.Unknown)) | [p] => (do let __k_if_11 ← (do let __k_sc_10 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (if (key == "JSON.json2string") then (pure (s == (__kayo_fn_named_sort JSON_SORT))) else pure false); if __k_sc_7 then (pure (__kayo_fn_text_domain th r)) else pure false); if __k_sc_8 then (do let __k_cmp_9 ← (KayoBody.lift (__kayo_fn_result_in (th).syms p)); pure (__k_cmp_9 == (Option.some (__kayo_fn_named_sort JSON_SORT)))) else pure false); if __k_sc_10 then (KayoBody.lift (__kayo_fn_single th p)) else pure false); if __k_if_11 then (do let __k_if_14 ← (if ((__kayo_fn_reading th "hook-constant-recognition") == Option.none) then (do let __k_cmp_12 ← (KayoBody.lift (__kayo_fn_top_class ({ th with readings := (KayoMap.insert (th).readings "hook-constant-recognition" "by-id") } : Theory) p)); let __k_cmp_13 ← (KayoBody.lift (__kayo_fn_top_class ({ th with readings := (KayoMap.insert (th).readings "hook-constant-recognition" "by-kywd") } : Theory) p)); pure (__k_cmp_12 != __k_cmp_13)) else pure false); if __k_if_14 then (pure (JwOut.Halt (KoreEnd.Unsupported "reading:hook-constant-recognition"))) else (do let __k_if_15 ← (KayoBody.lift (__kayo_fn_unextended th f hs)); if __k_if_15 then (do let __k_scrut_16 ← (KayoBody.lift (__kayo_fn_ruled th p)); (match __k_scrut_16 with | (Ruled.Value ) => (pure (JwOut.Itself true)) | (Ruled.Nothing ) => (pure JwOut.NoVal) | (Ruled.Silent ) => (pure JwOut.Unknown))) else (do let __k_if_20 ← (do let __k_sc_19 ← (do let __k_sc_18 ← (if (__kayo_fn_library th f hs) then (do let __k_nb_17 ← (KayoBody.lift (__kayo_fn_loose_subsort th)); pure (!__k_nb_17)) else pure false); if __k_sc_18 then (pure (__kayo_fn_inherits th)) else pure false); if __k_sc_19 then (pure (__kayo_fn_reading_is th "json-subsort-extension" "inherited-constructors")) else pure false); if __k_if_20 then (pure (__kayo_fn_unruled_json th)) else (pure JwOut.Unknown)))) else (pure JwOut.Unknown)) | _ => (pure JwOut.Unknown)) | _ => (pure JwOut.Unknown))) : KayoBody Unit Unit Empty JwOut).run (fun _ => .timeout)
def __kayo_law_json_class_join_is_the_worse_class (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide ((__kayo_fn_class_join a b) >= a)) then (pure (decide ((__kayo_fn_class_join a b) >= b))) else pure false); if __k_sc_0 then (if ((__kayo_fn_class_join a b) == a) then pure true else (pure ((__kayo_fn_class_join a b) == b))) else pure false); if __k_sc_1 then (pure ((__kayo_fn_class_join a b) == (__kayo_fn_class_join b a))) else pure false)

def law_json_class_join_is_the_worse_class : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_json_class_join_is_the_worse_class __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_json_blank_is_ascii_whitespace (__kayo_hooks : __KayoHooks) (c : Int) : Outcome Bool :=
  (do let __k_cmp_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (c == (9 : Int)) then pure true else (pure (c == (10 : Int)))); if __k_sc_0 then pure true else (pure (c == (13 : Int)))); if __k_sc_1 then pure true else (pure (c == (32 : Int)))); pure ((__kayo_fn_blank c) == __k_cmp_2))

def law_json_blank_is_ascii_whitespace : Prop :=
  ∀ (c : Int), __kayo_law_json_blank_is_ascii_whitespace __KayoHooks.empty c = Outcome.ok true

def __kayo_law_json_class_join_is_a_semilattice (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) (c : Int) : Outcome Bool :=
  (if ((__kayo_fn_class_join a (__kayo_fn_class_join b c)) == (__kayo_fn_class_join (__kayo_fn_class_join a b) c)) then (pure (((__kayo_fn_class_join a b) == b) == (decide (a <= b)))) else pure false)

def law_json_class_join_is_a_semilattice : Prop :=
  ∀ (a : Int) (b : Int) (c : Int), __kayo_law_json_class_join_is_a_semilattice __KayoHooks.empty a b c = Outcome.ok true

def __kayo_law_json_simple_escape_excludes_unicode_and_digits (__kayo_hooks : __KayoHooks) (c : Int) : Outcome Bool :=
  (if (__kayo_fn_simple_escape c) then (do let __k_sc_1 ← (do let __k_sc_0 ← (if (c != (117 : Int)) then (pure (!(__kayo_fn_blank c))) else pure false); if __k_sc_0 then (pure (!(__kayo_fn_digit c))) else pure false); if __k_sc_1 then (do let __k_cmp_2 ← (if (c == (98 : Int)) then pure true else (pure (c == (102 : Int)))); pure ((__kayo_fn_hex_digit c) == __k_cmp_2)) else pure false) else pure true)

def law_json_simple_escape_excludes_unicode_and_digits : Prop :=
  ∀ (c : Int), __kayo_law_json_simple_escape_excludes_unicode_and_digits __KayoHooks.empty c = Outcome.ok true

def __kayo_law_json_class_join_is_monotone (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) (c : Int) : Outcome Bool :=
  (if (decide (a <= b)) then (if (decide ((__kayo_fn_class_join a c) <= (__kayo_fn_class_join b c))) then (do let __k_sc_1 ← (do let __k_sc_0 ← (if ((__kayo_fn_class_join a c) == WRITTEN) then (pure (decide (a >= WRITTEN))) else pure false); if __k_sc_0 then (pure (decide (c >= WRITTEN))) else pure false); if __k_sc_1 then (if (a == WRITTEN) then (pure (c == WRITTEN)) else pure false) else pure true) else pure false) else pure true)

def law_json_class_join_is_monotone : Prop :=
  ∀ (a : Int) (b : Int) (c : Int), __kayo_law_json_class_join_is_monotone __KayoHooks.empty a b c = Outcome.ok true


end KayoSpec
