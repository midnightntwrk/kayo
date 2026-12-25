module
public import Spec.ConditionalDecls
public import Spec.ConditionalCmp
public import Spec.ConditionalCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Theory
public import Spec.Signature
public import Spec.Matching
public import Spec.Eval
public import Spec.Readings
public import Spec.ReadingsData
public import Spec.Helpers
public import Spec.Values
public import Spec.Pretty
public import Spec.Hooks
public import Spec.HookViews
public import Spec.Facts
public import Spec.Endform
public import Spec.BuiltinsColl
public import Spec.BuiltinsRangemap
public import Spec.BuiltinsWorld
public import Spec.BuiltinsFloat
public import Spec.MintWidth
public import Spec.BuiltinsInt
public import Spec.Domain
public import Spec.Overload
public import Spec.Symbolic
public import Spec.BuiltinsJson

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_cd_unread (th : Theory) : KayoRes (List (String × (String × String))) :=
  (do let __k_fl_0 ← (pure (__kayo_fn_registry )); let __k_fi_1 ← (pure ([] : List (String × (String × String)))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_scrut_4 ← (if (KayoMap.contains (th).readings (__kayo_fn_param_key p)) then (pure Option.none) else (do let __k_scrut_3 ← (KayoLift.kLift (__kayo_fn_param_default p)); (match __k_scrut_3 with | (Option.some v) => (pure (Option.some ((__kayo_fn_param_key p), ((__kayo_fn_param_entry p), v)))) | Option.none => (pure Option.none)))); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1)
def __kayo_fn_cd_with (th : Theory) (ps : (List (String × (String × String)))) : Theory :=
  Id.run ((do let __k_lv_11 ← (do let __k_if_8 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let k := __k_p1_4; (let __k_p1_6 := (__k_p2_5).1; let __k_p2_7 := (__k_p2_5).2; (let v := __k_p2_7; (if acc then pure true else (if (k == "injective-attribute-meaning") then (pure (kayoStrStartsWith v "injectivity-")) else pure false))))))))) __k_fi_1); if __k_if_8 then (do let __k_fl_9 ← (pure (th).inj_marks); let __k_fi_10 ← (pure (th).injective); __k_fl_9.foldlM (fun acc f => (pure (KayoSet.insert acc f))) __k_fi_10) else (pure (th).injective)); (let injective := __k_lv_11; (do let __k_lv_24 ← (do let __k_if_21 ← (do let __k_fl_12 ← (pure ps); let __k_fi_13 ← (pure false); __k_fl_12.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_15 ← (pure __fold_elem); (let __k_p1_17 := (__k_lv_15).1; let __k_p2_18 := (__k_lv_15).2; (let k := __k_p1_17; (let __k_p1_19 := (__k_p2_18).1; let __k_p2_20 := (__k_p2_18).2; (let v := __k_p2_20; (if acc then pure true else (do let __k_sc_16 ← (if (k == "injective-function-symbol-meaning") then (pure (kayoStrStartsWith v "injectiv")) else pure false); if __k_sc_16 then (pure (v != "injective-gloss")) else pure false))))))))) __k_fi_13); if __k_if_21 then (do let __k_fl_22 ← (pure (th).fn_marks); let __k_fi_23 ← (pure injective); __k_fl_22.foldlM (fun acc f => (pure (KayoSet.insert acc f))) __k_fi_23) else (pure injective)); (let injective := __k_lv_24; (do let __k_arg_34 ← (do let __k_sf_33 ← (do let __k_fl_25 ← (pure ps); let __k_fi_26 ← (pure (th).readings); __k_fl_25.foldlM (fun __fold_acc __fold_elem => (let m := __fold_acc; (do let __k_lv_28 ← (pure __fold_elem); (let __k_p1_29 := (__k_lv_28).1; let __k_p2_30 := (__k_lv_28).2; (let k := __k_p1_29; (let __k_p1_31 := (__k_p2_30).1; let __k_p2_32 := (__k_p2_30).2; (let v := __k_p2_32; (pure (KayoMap.insert m k v))))))))) __k_fi_26); pure ({ th with injective := injective, readings := __k_sf_33 } : Theory)); pure (__kayo_fn_with_anywhere __k_arg_34)))))) : Id Theory)
def __kayo_fn_cn_rule_rhs (r : Rule) : KorePattern :=
  (match r with | (Rule.Rule _ _ _ x _ _) => x)
def __kayo_fn_mask_has (m : Int) (bit : Int) : Bool :=
  Id.run ((if (bit == BY_COUNT) then (pure (decide (m >= BY_COUNT))) else (if (bit == BY_FUNCTIONAL) then (pure (decide (((m : Int) % (4 : Int)) >= BY_FUNCTIONAL))) else (pure (((m : Int) % (2 : Int)) == BY_INJECTIVE)))) : Id Bool)
def __kayo_checked_mask_has (m : Int) (bit : Int) : KayoRes Bool :=
  (if (bit == BY_COUNT) then (pure (decide (m >= BY_COUNT))) else (if (bit == BY_FUNCTIONAL) then (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kRem m (4 : Int))); pure (decide (__k_cmp_0 >= BY_FUNCTIONAL))) else (do let __k_cmp_1 ← (KayoLift.kLift (KayoInt.kRem m (2 : Int))); pure (__k_cmp_1 == BY_INJECTIVE))))
def __kayo_fn_masks_met (ms : (List Int)) (chosen : Int) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ms); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc m => (if acc then (do let __k_sc_3 ← (do let __k_sc_2 ← (if (__kayo_fn_mask_has m BY_COUNT) then (pure (__kayo_fn_mask_has chosen BY_COUNT)) else pure false); if __k_sc_2 then pure true else (if (__kayo_fn_mask_has m BY_FUNCTIONAL) then (pure (__kayo_fn_mask_has chosen BY_FUNCTIONAL)) else pure false)); if __k_sc_3 then pure true else (if (__kayo_fn_mask_has m BY_INJECTIVE) then (pure (__kayo_fn_mask_has chosen BY_INJECTIVE)) else pure false)) else pure false)) __k_fi_1) : Id Bool)
def __kayo_checked_masks_met (ms : (List Int)) (chosen : Int) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure ms); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc m => (if acc then (do let __k_sc_5 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (KayoLift.kLift (__kayo_checked_mask_has m BY_COUNT)); if __k_sc_2 then (KayoLift.kLift (__kayo_checked_mask_has chosen BY_COUNT)) else pure false); if __k_sc_3 then pure true else (do let __k_sc_4 ← (KayoLift.kLift (__kayo_checked_mask_has m BY_FUNCTIONAL)); if __k_sc_4 then (KayoLift.kLift (__kayo_checked_mask_has chosen BY_FUNCTIONAL)) else pure false)); if __k_sc_5 then pure true else (do let __k_sc_6 ← (KayoLift.kLift (__kayo_checked_mask_has m BY_INJECTIVE)); if __k_sc_6 then (KayoLift.kLift (__kayo_checked_mask_has chosen BY_INJECTIVE)) else pure false)) else pure false)) __k_fi_1)
def __kayo_fn_count_bears (ms : (List Int)) (bit : Int) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure [(0 : Int), (1 : Int), (2 : Int), (3 : Int), (4 : Int), (5 : Int), (6 : Int), (7 : Int)]); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (do let __k_sc_2 ← (if (!(__kayo_fn_mask_has s bit)) then (pure (!(__kayo_fn_masks_met ms s))) else pure false); if __k_sc_2 then (pure (__kayo_fn_masks_met ms ((s : Int) + bit))) else pure false))) __k_fi_1) : Id Bool)
def __kayo_checked_count_bears (ms : (List Int)) (bit : Int) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure [(0 : Int), (1 : Int), (2 : Int), (3 : Int), (4 : Int), (5 : Int), (6 : Int), (7 : Int)]); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (do let __k_sc_5 ← (do let __k_sc_3 ← (do let __k_nb_2 ← (KayoLift.kLift (__kayo_checked_mask_has s bit)); pure (!__k_nb_2)); if __k_sc_3 then (do let __k_nb_4 ← (KayoLift.kLift (__kayo_checked_masks_met ms s)); pure (!__k_nb_4)) else pure false); if __k_sc_5 then (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kAdd s bit)); KayoLift.kLift (__kayo_checked_masks_met ms __k_arg_6)) else pure false))) __k_fi_1)
@[expose] section
inductive kayo_every_maskIn where
  | call_every_mask (th : Theory) (p : KorePattern) (acc : (List Int))
inductive kayo_every_maskOut where
  | ret_every_mask : (List Int) → kayo_every_maskOut
abbrev __kayo_req_every_mask {ε : Type} (th : Theory) (p : KorePattern) (acc : (List Int)) : KayoBody kayo_every_maskIn kayo_every_maskOut ε (List Int) :=
  KayoBody.bind (KayoBody.request (.call_every_mask th p acc)) fun
    | .ret_every_mask v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_every_mask (th : Theory) (p : KorePattern) (acc : (List Int)) : KayoBody kayo_every_maskIn kayo_every_maskOut Empty (List Int) :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (let __k_scrut_2 := (KayoMap.get (th).uncounted f); (match __k_scrut_2 with | (Option.some m) => (do let __k_if_5 ← (do let __k_fl_3 ← (pure acc); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun b x => (if b then pure true else (pure (x == m)))) __k_fi_4); if __k_if_5 then (pure acc) else (pure (acc ++ [m]))) | Option.none => (pure acc))); __k_fl_0.foldlM (fun a x => ((__kayo_req_every_mask th x a))) __k_fi_1) | (KorePattern.And _ xs) => (do let __k_fl_6 ← (pure xs); let __k_fi_7 ← (pure acc); __k_fl_6.foldlM (fun a x => ((__kayo_req_every_mask th x a))) __k_fi_7) | _ => (pure acc))
def kayo_every_mask_body : kayo_every_maskIn → KayoBody kayo_every_maskIn kayo_every_maskOut Empty kayo_every_maskOut
  | .call_every_mask th p acc => do let v ← __kayo_body_every_mask th p acc; pure (.ret_every_mask v)
def kayo_every_mask_step (r : kayo_every_maskIn → Outcome kayo_every_maskOut) (s : kayo_every_maskIn) := (kayo_every_mask_body s).run r
theorem kayo_every_mask_fuel_mono : FuelMono (runFuel kayo_every_mask_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_every_mask_body)
def __kayo_fn_every_mask_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) : Outcome (List Int) := do
  match ← runFuel kayo_every_mask_step fuel (.call_every_mask th p acc) with
  | .ret_every_mask v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_every_mask := @__kayo_fn_every_mask_fuel
def __kayo_fn_every_mask (th : Theory) (p : KorePattern) (acc : (List Int)) : Outcome (List Int) := __kayo_fn_every_mask_fuel defaultFuel th p acc
end
def __kayo_fn_applied_masks (th : Theory) (t : KorePattern) (acc : (List Int)) : Outcome (List Int) :=
  ((do let __k_fl_0 ← (pure (th).rules); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun ms r => (match r with | (Rule.Rule _ lhs [] rhs [] _) => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_match_in th (__kayo_fn_empty_env ) lhs t)); (match __k_scrut_2 with | (Matches.Envs (_ :: _)) => (KayoBody.lift (__kayo_fn_every_mask th rhs ms)) | _ => (pure ms))) | _ => (pure ms))) __k_fi_1) : KayoBody Unit Unit Empty (List Int)).run (fun _ => .timeout)
def __kayo_fn_cn_one_rule (th : Theory) (r : Rule) (t : KorePattern) : Outcome (Option (List KorePattern)) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_step ({ th with rules := [r] } : Theory) MAX_FUEL t)); (match __k_scrut_0 with | ((StepOut.Succ xs), _) => (pure (Option.some xs)) | ((StepOut.Final ), _) => (pure (Option.some ([] : List KorePattern))) | ((StepOut.Halt _), _) => (pure Option.none))) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
def __kayo_fn_called_value (th : Theory) (p : KorePattern) : Outcome (List KorePattern) :=
  ((do let __k_if_0 ← (KayoBody.lift (__kayo_fn_has_vars p)); if __k_if_0 then (pure ([] : List KorePattern)) else (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL p)); (match __k_scrut_1 with | ((Ev.Val v), _) => (if (v == p) then (pure ([] : List KorePattern)) else (pure [v])) | _ => (pure ([] : List KorePattern))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_cn_built_coll (th : Theory) (f : String) : Bool :=
  Id.run ((let __k_scrut_0 := (KayoMap.get (th).hooks f); (match __k_scrut_0 with | (Option.some h) => (pure (__kayo_fn_is_coll_ctor h)) | Option.none => (pure false))) : Id Bool)
@[expose] section
inductive kayo_count_masksIn where
  | call_count_masks (th : Theory) (p : KorePattern) (acc : (List Int))
inductive kayo_count_masksOut where
  | ret_count_masks : (List Int) → kayo_count_masksOut
abbrev __kayo_req_count_masks {ε : Type} (th : Theory) (p : KorePattern) (acc : (List Int)) : KayoBody kayo_count_masksIn kayo_count_masksOut ε (List Int) :=
  KayoBody.bind (KayoBody.request (.call_count_masks th p acc)) fun
    | .ret_count_masks v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_count_masks (th : Theory) (p : KorePattern) (acc : (List Int)) : KayoBody kayo_count_masksIn kayo_count_masksOut Empty (List Int) :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_fl_0 ← (do let __k_if_2 ← (if (KayoSet.contains (th).funcs f) then (pure (!(__kayo_fn_cn_built_coll th f))) else pure false); if __k_if_2 then (KayoBody.lift (__kayo_fn_called_value th p)) else (pure ps)); let __k_fi_1 ← (let __k_scrut_3 := (KayoMap.get (th).uncounted f); (match __k_scrut_3 with | (Option.some m) => (do let __k_if_6 ← (do let __k_fl_4 ← (pure acc); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b x => (if b then pure true else (pure (x == m)))) __k_fi_5); if __k_if_6 then (pure acc) else (pure (acc ++ [m]))) | Option.none => (pure acc))); __k_fl_0.foldlM (fun a x => ((__kayo_req_count_masks th x a))) __k_fi_1) | (KorePattern.And _ xs) => (do let __k_fl_7 ← (pure xs); let __k_fi_8 ← (pure acc); __k_fl_7.foldlM (fun a x => ((__kayo_req_count_masks th x a))) __k_fi_8) | _ => (pure acc))
def kayo_count_masks_body : kayo_count_masksIn → KayoBody kayo_count_masksIn kayo_count_masksOut Empty kayo_count_masksOut
  | .call_count_masks th p acc => do let v ← __kayo_body_count_masks th p acc; pure (.ret_count_masks v)
def kayo_count_masks_step (r : kayo_count_masksIn → Outcome kayo_count_masksOut) (s : kayo_count_masksIn) := (kayo_count_masks_body s).run r
theorem kayo_count_masks_fuel_mono : FuelMono (runFuel kayo_count_masks_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_count_masks_body)
def __kayo_fn_count_masks_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (acc : (List Int)) : Outcome (List Int) := do
  match ← runFuel kayo_count_masks_step fuel (.call_count_masks th p acc) with
  | .ret_count_masks v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_count_masks := @__kayo_fn_count_masks_fuel
def __kayo_fn_count_masks (th : Theory) (p : KorePattern) (acc : (List Int)) : Outcome (List Int) := __kayo_fn_count_masks_fuel defaultFuel th p acc
end
@[expose] section
inductive kayo_raw_headIn where
  | call_raw_head (th : Theory) (p : KorePattern)
inductive kayo_raw_headOut where
  | ret_raw_head : Bool → kayo_raw_headOut
abbrev __kayo_req_raw_head {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_raw_headIn kayo_raw_headOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_raw_head th p)) fun
    | .ret_raw_head v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_raw_head (th : Theory) (p : KorePattern) : KayoBody kayo_raw_headIn kayo_raw_headOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (let __k_scrut_0 := (__kayo_fn_hook_of th f); (match __k_scrut_0 with | (Option.some key) => (KayoBody.lift (__kayo_fn_held_app th key f ss ps)) | Option.none => (pure false))) | _ => (pure false))
def kayo_raw_head_body : kayo_raw_headIn → KayoBody kayo_raw_headIn kayo_raw_headOut Empty kayo_raw_headOut
  | .call_raw_head th p => do let v ← __kayo_body_raw_head th p; pure (.ret_raw_head v)
def kayo_raw_head_step (r : kayo_raw_headIn → Outcome kayo_raw_headOut) (s : kayo_raw_headIn) := (kayo_raw_head_body s).run r
theorem kayo_raw_head_fuel_mono : FuelMono (runFuel kayo_raw_head_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_raw_head_body)
def __kayo_fn_raw_head_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_raw_head_step fuel (.call_raw_head th p) with
  | .ret_raw_head v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_raw_head := @__kayo_fn_raw_head_fuel
def __kayo_fn_raw_head (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_raw_head_fuel defaultFuel th p
end
@[expose] section
inductive kayo_unsure_valueIn where
  | call_unsure_value (th : Theory) (p : KorePattern)
inductive kayo_unsure_valueOut where
  | ret_unsure_value : (List String) → kayo_unsure_valueOut
abbrev __kayo_req_unsure_value {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_unsure_valueIn kayo_unsure_valueOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_unsure_value th p)) fun
    | .ret_unsure_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unsure_value (th : Theory) (p : KorePattern) : KayoBody kayo_unsure_valueIn kayo_unsure_valueOut Empty (List String) :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_lv_3 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc x => (do let __k_arg_2 ← ((__kayo_req_unsure_value th x)); KayoBody.lift (__kayo_fn_cite __k_arg_2 acc))) __k_fi_1); (let inside := __k_lv_3; (do let __k_if_5 ← (do let __k_sc_4 ← (if (!(KayoSet.contains (th).funcs f)) then pure true else (pure (KayoSet.contains (th).total f))); if __k_sc_4 then pure true else (pure (__kayo_fn_cn_built_coll th f))); if __k_if_5 then (pure inside) else (let __k_scrut_6 := (__kayo_fn_hook_of th f); (match __k_scrut_6 with | (Option.some key) => (do let __k_if_11 ← (do let __k_sc_10 ← (if (KayoMap.contains (th).readings HELD) then (do let __k_nb_9 ← (do let __k_fl_7 ← (pure ps); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_held_arg th x)))) __k_fi_8); pure (!__k_nb_9)) else pure false); if __k_sc_10 then (KayoBody.lift (__kayo_fn_held_app th key f ss ps)) else pure false); if __k_if_11 then (KayoBody.lift (__kayo_fn_cite [T03] inside)) else (pure inside)) | Option.none => (do let __k_if_12 ← (KayoBody.lift (__kayo_fn_valued_by_equation th p)); if __k_if_12 then (pure inside) else (KayoBody.lift (__kayo_fn_cite [T03, T13] inside)))))))) | _ => (pure ([] : List String)))
def kayo_unsure_value_body : kayo_unsure_valueIn → KayoBody kayo_unsure_valueIn kayo_unsure_valueOut Empty kayo_unsure_valueOut
  | .call_unsure_value th p => do let v ← __kayo_body_unsure_value th p; pure (.ret_unsure_value v)
def kayo_unsure_value_step (r : kayo_unsure_valueIn → Outcome kayo_unsure_valueOut) (s : kayo_unsure_valueIn) := (kayo_unsure_value_body s).run r
theorem kayo_unsure_value_fuel_mono : FuelMono (runFuel kayo_unsure_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unsure_value_body)
def __kayo_fn_unsure_value_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (List String) := do
  match ← runFuel kayo_unsure_value_step fuel (.call_unsure_value th p) with
  | .ret_unsure_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unsure_value := @__kayo_fn_unsure_value_fuel
def __kayo_fn_unsure_value (th : Theory) (p : KorePattern) : Outcome (List String) := __kayo_fn_unsure_value_fuel defaultFuel th p
end
@[expose] section
inductive kayo_unsure_callsIn where
  | call_unsure_calls (th : Theory) (p : KorePattern)
inductive kayo_unsure_callsOut where
  | ret_unsure_calls : (List String) → kayo_unsure_callsOut
abbrev __kayo_req_unsure_calls {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_unsure_callsIn kayo_unsure_callsOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_unsure_calls th p)) fun
    | .ret_unsure_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unsure_calls (th : Theory) (p : KorePattern) : KayoBody kayo_unsure_callsIn kayo_unsure_callsOut Empty (List String) :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_lv_3 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc x => (do let __k_arg_2 ← ((__kayo_req_unsure_calls th x)); KayoBody.lift (__kayo_fn_cite __k_arg_2 acc))) __k_fi_1); (let inside := __k_lv_3; (do let __k_if_4 ← (if ((__kayo_fn_hook_of th f) != Option.none) then (pure (!(__kayo_fn_cn_built_coll th f))) else pure false); if __k_if_4 then (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL p)); (match __k_scrut_5 with | ((Ev.Val v), _) => (do let __k_if_6 ← (if (v == p) then pure true else (KayoBody.lift (__kayo_fn_raw_head th v))); if __k_if_6 then (KayoBody.lift (__kayo_fn_unsure_value th v)) else (pure ([] : List String))) | _ => (pure ([] : List String)))) else (do let __k_if_7 ← (if (KayoSet.contains (th).funcs f) then (pure (!(__kayo_fn_cn_built_coll th f))) else pure false); if __k_if_7 then (do let __k_scrut_8 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL p)); (match __k_scrut_8 with | ((Ev.Val v), _) => (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_unsure_value th v)); KayoBody.lift (__kayo_fn_cite __k_arg_9 inside)) | _ => (pure inside))) else (pure inside))))) | _ => (do let __k_fl_10 ← (pure (__kayo_fn_direct_children p)); let __k_fi_11 ← (pure ([] : List String)); __k_fl_10.foldlM (fun acc x => (do let __k_arg_12 ← ((__kayo_req_unsure_calls th x)); KayoBody.lift (__kayo_fn_cite __k_arg_12 acc))) __k_fi_11))
def kayo_unsure_calls_body : kayo_unsure_callsIn → KayoBody kayo_unsure_callsIn kayo_unsure_callsOut Empty kayo_unsure_callsOut
  | .call_unsure_calls th p => do let v ← __kayo_body_unsure_calls th p; pure (.ret_unsure_calls v)
def kayo_unsure_calls_step (r : kayo_unsure_callsIn → Outcome kayo_unsure_callsOut) (s : kayo_unsure_callsIn) := (kayo_unsure_calls_body s).run r
theorem kayo_unsure_calls_fuel_mono : FuelMono (runFuel kayo_unsure_calls_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unsure_calls_body)
def __kayo_fn_unsure_calls_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (List String) := do
  match ← runFuel kayo_unsure_calls_step fuel (.call_unsure_calls th p) with
  | .ret_unsure_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unsure_calls := @__kayo_fn_unsure_calls_fuel
def __kayo_fn_unsure_calls (th : Theory) (p : KorePattern) : Outcome (List String) := __kayo_fn_unsure_calls_fuel defaultFuel th p
end
def __kayo_fn_unsure_fired (th : Theory) (r : Rule) (t : KorePattern) : Outcome (List String) :=
  ((match r with | (Rule.Rule _ lhs _ rhs _ _) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_match_in th (__kayo_fn_empty_env ) lhs t)); (match __k_scrut_0 with | (Matches.Envs es) => (do let __k_fl_1 ← (pure es); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun acc env => (do let __k_arg_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_instantiate env rhs)); KayoBody.lift (__kayo_fn_unsure_calls th __k_arg_3)); KayoBody.lift (__kayo_fn_cite __k_arg_4 acc))) __k_fi_2) | _ => (pure ([] : List String))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_fired_masksIn where
  | call_fired_masks (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int)
inductive kayo_fired_masksOut where
  | ret_fired_masks : Fired → kayo_fired_masksOut
abbrev __kayo_req_fired_masks {ε : Type} (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int) : KayoBody kayo_fired_masksIn kayo_fired_masksOut ε Fired :=
  KayoBody.bind (KayoBody.request (.call_fired_masks th partials queue seen acc budget)) fun
    | .ret_fired_masks v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fired_masks (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int) : KayoBody kayo_fired_masksIn kayo_fired_masksOut Empty Fired :=
  (match queue with | [] => (pure acc) | (t :: rest) => (if (decide (budget <= (0 : Int))) then (pure acc) else (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_step th MAX_FUEL t)); (match __k_scrut_0 with | ((StepOut.Succ xs), _) => (do let __k_lv_11 ← (do let __k_fl_1 ← (pure (th).rules); let __k_fi_2 ← (pure acc); __k_fl_1.foldlM (fun a r => (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_count_masks th (__kayo_fn_cn_rule_rhs r) (a).masks)); (let ms := __k_lv_3; (do let __k_if_4 ← (if (ms == (a).masks) then (pure (!partials)) else pure false); if __k_if_4 then (pure a) else (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_cn_one_rule th r t)); (match __k_scrut_5 with | (Option.some ys) => (do let __k_if_8 ← (do let __k_fl_6 ← (pure ys); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun b y => (if b then pure true else (pure (__kayo_fn_has_pat xs y)))) __k_fi_7); if __k_if_8 then (do let __k_sf_10 ← (if partials then (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_unsure_fired th r t)); KayoBody.lift (__kayo_fn_cite __k_arg_9 (a).unsure)) else (pure (a).unsure)); pure ({ masks := ms, unsure := __k_sf_10 } : Fired)) else (pure a)) | Option.none => (pure a))))))) __k_fi_2); (let more := __k_lv_11; (do let __k_lv_19 ← (do let __k_fl_12 ← (pure xs); let __k_fi_13 ← (pure (([] : List KorePattern), seen)); __k_fl_12.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_14 ← (pure __fold_acc); (let __k_p1_17 := (__k_lv_14).1; let __k_p2_18 := (__k_lv_14).2; (let out := __k_p1_17; (let sn := __k_p2_18; (let x := __fold_elem; (do let __k_lv_16 ← (KayoBody.lift (__kayo_fn_print_pat x)); (let key := __k_lv_16; (if (KayoSet.contains sn key) then (pure (out, sn)) else (pure ((out ++ [x]), (KayoSet.insert sn key)))))))))))) __k_fi_13); (let __k_p1_21 := (__k_lv_19).1; let __k_p2_22 := (__k_lv_19).2; (let fresh := __k_p1_21; (let seen2 := __k_p2_22; (do let __k_arg_20 ← (KayoLift.kLift (KayoInt.kSub budget (1 : Int))); (__kayo_req_fired_masks th partials (rest ++ fresh) seen2 more __k_arg_20)))))))) | ((StepOut.Halt (KoreEnd.Unsupported ticket)), _) => (do let __k_arg_24 ← (do let __k_sf_23 ← (if (ticket == "held-dv") then (KayoBody.lift (__kayo_fn_applied_masks th t (acc).masks)) else (pure (acc).masks)); pure ({ acc with masks := __k_sf_23 } : Fired)); let __k_arg_25 ← (KayoLift.kLift (KayoInt.kSub budget (1 : Int))); (__kayo_req_fired_masks th partials rest seen __k_arg_24 __k_arg_25)) | _ => (do let __k_arg_26 ← (KayoLift.kLift (KayoInt.kSub budget (1 : Int))); (__kayo_req_fired_masks th partials rest seen acc __k_arg_26))))))
def kayo_fired_masks_body : kayo_fired_masksIn → KayoBody kayo_fired_masksIn kayo_fired_masksOut Empty kayo_fired_masksOut
  | .call_fired_masks th partials queue seen acc budget => do let v ← __kayo_body_fired_masks th partials queue seen acc budget; pure (.ret_fired_masks v)
def kayo_fired_masks_step (r : kayo_fired_masksIn → Outcome kayo_fired_masksOut) (s : kayo_fired_masksIn) := (kayo_fired_masks_body s).run r
theorem kayo_fired_masks_fuel_mono : FuelMono (runFuel kayo_fired_masks_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fired_masks_body)
def __kayo_fn_fired_masks_fuel (fuel : Nat) (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int) : Outcome Fired := do
  match ← runFuel kayo_fired_masks_step fuel (.call_fired_masks th partials queue seen acc budget) with
  | .ret_fired_masks v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fired_masks := @__kayo_fn_fired_masks_fuel
def __kayo_fn_fired_masks (th : Theory) (partials : Bool) (queue : (List KorePattern)) (seen : (KayoSet String)) (acc : Fired) (budget : Int) : Outcome Fired := __kayo_fn_fired_masks_fuel defaultFuel th partials queue seen acc budget
end
@[expose] section
inductive kayo_calls_partialIn where
  | call_calls_partial (th : Theory) (p : KorePattern)
inductive kayo_calls_partialOut where
  | ret_calls_partial : Bool → kayo_calls_partialOut
abbrev __kayo_req_calls_partial {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_calls_partialIn kayo_calls_partialOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_calls_partial th p)) fun
    | .ret_calls_partial v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_calls_partial (th : Theory) (p : KorePattern) : KayoBody kayo_calls_partialIn kayo_calls_partialOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_1 ← (do let __k_sc_0 ← (if (KayoSet.contains (th).funcs f) then (pure (!(KayoSet.contains (th).total f))) else pure false); if __k_sc_0 then (pure (!(__kayo_fn_cn_built_coll th f))) else pure false); if __k_sc_1 then pure true else (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_calls_partial th x)))) __k_fi_3)) | _ => (do let __k_fl_4 ← (pure (__kayo_fn_direct_children p)); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_calls_partial th x)))) __k_fi_5))
def kayo_calls_partial_body : kayo_calls_partialIn → KayoBody kayo_calls_partialIn kayo_calls_partialOut Empty kayo_calls_partialOut
  | .call_calls_partial th p => do let v ← __kayo_body_calls_partial th p; pure (.ret_calls_partial v)
def kayo_calls_partial_step (r : kayo_calls_partialIn → Outcome kayo_calls_partialOut) (s : kayo_calls_partialIn) := (kayo_calls_partial_body s).run r
theorem kayo_calls_partial_fuel_mono : FuelMono (runFuel kayo_calls_partial_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_calls_partial_body)
def __kayo_fn_calls_partial_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_calls_partial_step fuel (.call_calls_partial th p) with
  | .ret_calls_partial v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_calls_partial := @__kayo_fn_calls_partial_fuel
def __kayo_fn_calls_partial (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_calls_partial_fuel defaultFuel th p
end
def __kayo_fn_holds_partial (th : Theory) (start : KorePattern) : Outcome Bool :=
  ((do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_calls_partial th start)); if __k_sc_0 then pure true else (do let __k_fl_1 ← (pure (th).rules); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc r => (if acc then pure true else (KayoBody.lift (__kayo_fn_calls_partial th (__kayo_fn_cn_rule_rhs r))))) __k_fi_2)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_counted_end (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_0 ← (match e with | (KoreEnd.Finals []) => (pure Option.none) | (KoreEnd.Finals _) => (pure (Option.some ([] : List String))) | (KoreEnd.Open ids) => (pure (Option.some ids)) | _ => (pure Option.none)); (let kept := __k_lv_0; (match kept with | Option.none => (pure e) | (Option.some ids) => (do let __k_lv_7 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (KayoMap.contains (th).readings "rule-blocks-with-undefined-result") then pure true else (pure (KayoMap.contains (th).readings "constructor-term-value-count"))); if __k_sc_1 then pure true else (pure (KayoMap.contains (th).readings "functional-attribute-meaning"))); if __k_sc_2 then pure true else (pure (KayoMap.contains (th).readings "injective-attribute-meaning"))); if __k_sc_3 then pure true else (do let __k_cmp_6 ← (do let __k_fl_4 ← (pure (th).rules); let __k_fi_5 ← (pure ([] : List Int)); __k_fl_4.foldlM (fun a r => (KayoBody.lift (__kayo_fn_every_mask th (__kayo_fn_cn_rule_rhs r) a))) __k_fi_5); pure (__k_cmp_6 == ([] : List Int)))); (let settled := __k_lv_7; (do let __k_lv_8 ← (if (!(KayoMap.contains (th).readings "rule-blocks-with-undefined-result")) then (KayoBody.lift (__kayo_fn_holds_partial th start)) else pure false); (let partials := __k_lv_8; (do let __k_if_9 ← (if settled then (pure (!partials)) else pure false); if __k_if_9 then (pure e) else (do let __k_lv_11 ← (do let __k_arg_10 ← (KayoLift.kLift (__kayo_fn_cd_unread th)); pure (__kayo_fn_cd_with th __k_arg_10)); (let run := __k_lv_11; (do let __k_scrut_12 ← (KayoBody.lift (__kayo_fn_norm run MAX_FUEL start)); (match __k_scrut_12 with | ((Ev.Stop _), _) => (pure e) | ((Ev.Val s0), _) => (do let __k_lv_13 ← (KayoBody.lift (__kayo_fn_fired_masks run partials [s0] (KayoSet.empty : KayoSet String) ({ masks := ([] : List Int), unsure := ([] : List String) } : Fired) COUNT_STATES)); (let out := __k_lv_13; (do let __k_lv_23 ← (if settled then (pure ([] : List String)) else (do let __k_fl_14 ← (pure [(BY_COUNT, ("constructor-term-value-count", T400)), (BY_FUNCTIONAL, ("functional-attribute-meaning", T397)), (BY_INJECTIVE, ("injective-attribute-meaning", T493))]); let __k_fi_15 ← (pure ([] : List String)); __k_fl_14.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_16 ← (pure __fold_el_1); (let __k_p1_19 := (__k_lv_16).1; let __k_p2_20 := (__k_lv_16).2; (let bit := __k_p1_19; (let __k_p1_21 := (__k_p2_20).1; let __k_p2_22 := (__k_p2_20).2; (let key := __k_p1_21; (let id := __k_p2_22; (do let __k_scrut_18 ← (do let __k_if_17 ← (if (!(KayoMap.contains (th).readings key)) then (KayoLift.kLift (__kayo_checked_count_bears (out).masks bit)) else pure false); if __k_if_17 then (pure (Option.some id)) else (pure Option.none)); (match __k_scrut_18 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0)))))))))) __k_fi_15)); (let more := __k_lv_23; (do let __k_lv_28 ← (do let __k_fl_24 ← (pure (out).unsure); let __k_fi_25 ← (pure ([] : List String)); __k_fl_24.foldlM (fun __fold_acc_3 __fold_el_4 => (let id := __fold_el_4; (do let __k_if_27 ← (if (id != T13) then pure true else (pure (!(KayoMap.contains (th).readings "function-application-without-equation")))); if __k_if_27 then (pure (__fold_acc_3 ++ [__fold_el_4])) else (pure __fold_acc_3)))) __k_fi_25); (let loose := __k_lv_28; (let __k_scrut_29 := (more ++ loose); (match __k_scrut_29 with | [] => (pure e) | all => (do let __k_ca_30 ← (KayoBody.lift (__kayo_fn_cite all ids)); pure (KoreEnd.Open __k_ca_30)))))))))))))))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] section
inductive kayo_calls_function_m11conditionalIn where
  | call_calls_function_m11conditional (th : Theory) (p : KorePattern)
inductive kayo_calls_function_m11conditionalOut where
  | ret_calls_function_m11conditional : Bool → kayo_calls_function_m11conditionalOut
abbrev __kayo_req_calls_function_m11conditional {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_calls_function_m11conditionalIn kayo_calls_function_m11conditionalOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_calls_function_m11conditional th p)) fun
    | .ret_calls_function_m11conditional v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_calls_function_m11conditional (th : Theory) (p : KorePattern) : KayoBody kayo_calls_function_m11conditionalIn kayo_calls_function_m11conditionalOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (if (KayoSet.contains (th).funcs f) then pure true else (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_calls_function_m11conditional th x)))) __k_fi_1)) | _ => (do let __k_fl_2 ← (pure (__kayo_fn_direct_children p)); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_calls_function_m11conditional th x)))) __k_fi_3))
def kayo_calls_function_m11conditional_body : kayo_calls_function_m11conditionalIn → KayoBody kayo_calls_function_m11conditionalIn kayo_calls_function_m11conditionalOut Empty kayo_calls_function_m11conditionalOut
  | .call_calls_function_m11conditional th p => do let v ← __kayo_body_calls_function_m11conditional th p; pure (.ret_calls_function_m11conditional v)
def kayo_calls_function_m11conditional_step (r : kayo_calls_function_m11conditionalIn → Outcome kayo_calls_function_m11conditionalOut) (s : kayo_calls_function_m11conditionalIn) := (kayo_calls_function_m11conditional_body s).run r
theorem kayo_calls_function_m11conditional_fuel_mono : FuelMono (runFuel kayo_calls_function_m11conditional_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_calls_function_m11conditional_body)
def __kayo_fn_calls_function_m11conditional_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_calls_function_m11conditional_step fuel (.call_calls_function_m11conditional th p) with
  | .ret_calls_function_m11conditional v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_calls_function_m11conditional := @__kayo_fn_calls_function_m11conditional_fuel
def __kayo_fn_calls_function_m11conditional (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_calls_function_m11conditional_fuel defaultFuel th p
end
def __kayo_fn_cn_sides_reach (th : Theory) (l : KorePattern) (r : KorePattern) : Outcome Bool :=
  ((match l with | (KorePattern.App (KoreApp.App f _ _)) => (if (KayoSet.contains (th).funcs f) then pure true else (do let __k_nb_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_has_vars l)); if __k_sc_0 then (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_calls_function_m11conditional th l)); if __k_sc_1 then pure true else (KayoBody.lift (__kayo_fn_calls_function_m11conditional th r))) else pure false); pure (!__k_nb_2))) | _ => (pure true)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cn_facts_reach (th : Theory) : Outcome Bool :=
  ((do let __k_sc_5 ← (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc s => (if acc then (match s with | (KoreSentence.Axiom _ (KorePattern.Equals _ _ l r) attrs) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_cn_sides_reach th l r))) | (KoreSentence.Axiom _ (KorePattern.Implies _ _ (KorePattern.Equals _ _ l r)) attrs) => (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_sc_3 then pure true else (KayoBody.lift (__kayo_fn_cn_sides_reach th l r))) | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (do let __k_nb_4 ← (if (__kayo_fn_bare attrs "assoc") then (pure (KayoSet.contains (th).law_heads f)) else pure false); pure (!__k_nb_4)) | _ => (pure true)) else pure false)) __k_fi_1); if __k_sc_5 then (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_void_facts th)); pure (!__k_nb_6)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_cn_two_valuedIn where
  | call_cn_two_valued (th : Theory) (p : KorePattern)
inductive kayo_cn_two_valuedOut where
  | ret_cn_two_valued : Bool → kayo_cn_two_valuedOut
abbrev __kayo_req_cn_two_valued {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_cn_two_valuedIn kayo_cn_two_valuedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_cn_two_valued th p)) fun
    | .ret_cn_two_valued v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cn_two_valued (th : Theory) (p : KorePattern) : KayoBody kayo_cn_two_valuedIn kayo_cn_two_valuedOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_sc_1 ← (if (ps != ([] : List KorePattern)) then (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_result_in (th).syms p)); (match __k_scrut_0 with | (Option.some (KoreSort.App n [])) => (pure ((KayoMap.get (th).sort_hooks n) == (Option.some "BOOL.Bool"))) | _ => (pure false))) else pure false); if __k_sc_1 then pure true else (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_cn_two_valued th x)))) __k_fi_3)) | _ => (pure false))
def kayo_cn_two_valued_body : kayo_cn_two_valuedIn → KayoBody kayo_cn_two_valuedIn kayo_cn_two_valuedOut Empty kayo_cn_two_valuedOut
  | .call_cn_two_valued th p => do let v ← __kayo_body_cn_two_valued th p; pure (.ret_cn_two_valued v)
def kayo_cn_two_valued_step (r : kayo_cn_two_valuedIn → Outcome kayo_cn_two_valuedOut) (s : kayo_cn_two_valuedIn) := (kayo_cn_two_valued_body s).run r
theorem kayo_cn_two_valued_fuel_mono : FuelMono (runFuel kayo_cn_two_valued_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cn_two_valued_body)
def __kayo_fn_cn_two_valued_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_cn_two_valued_step fuel (.call_cn_two_valued th p) with
  | .ret_cn_two_valued v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_two_valued := @__kayo_fn_cn_two_valued_fuel
def __kayo_fn_cn_two_valued (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_cn_two_valued_fuel defaultFuel th p
end
def __kayo_fn_cn_unbounded (th : Theory) (start : KorePattern) : Outcome Bool :=
  ((do let __k_sc_2 ← (do let __k_sc_0 ← (if ((th).unit_ctors == ([] : List String)) then (pure (((th).units).entries == ([] : List (String × String)))) else pure false); if __k_sc_0 then (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_cn_two_valued th start)); pure (!__k_nb_1)) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (if (th).explicit then (pure (((th).ovl).marked != (KayoSet.empty : KayoSet String))) else pure false); pure (!__k_nb_3)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cn_walkable (th : Theory) (start : KorePattern) : Outcome Bool :=
  ((do let __k_sc_0 ← (if ((th).stop == Option.none) then (pure ((th).rules != ([] : List Rule))) else pure false); if __k_sc_0 then (do let __k_sc_2 ← (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_has_vars start)); pure (!__k_nb_1)); if __k_sc_2 then pure true else (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_open_start th start)); if __k_sc_3 then (KayoBody.lift (__kayo_fn_cn_unbounded th start)) else pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_choices (p : (String × (String × String))) : KayoRes (List (String × (String × String))) :=
  (do let __k_lv_0 ← (pure p); (let __k_p1_5 := (__k_lv_0).1; let __k_p2_6 := (__k_lv_0).2; (let k := __k_p1_5; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (let id := __k_p1_7; (let __k_scrut_1 := (__kayo_fn_find_param k); (match __k_scrut_1 with | (Option.some (KoreParam.Param _ _ _ vals _)) => (do let __k_fl_2 ← (pure vals); let __k_fi_3 ← (pure ([] : List (String × (String × String)))); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (pure (__fold_acc_0 ++ [(k, (id, v))])))) __k_fi_3) | Option.none => (pure ([] : List (String × (String × String)))))))))))
def __kayo_fn_cd_marked (th : Theory) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_3 ← (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) (_ :: _) _ attrs) => (if (__kayo_fn_bare attrs "injective") then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List String))
def __kayo_fn_cd_marked_with (th : Theory) (ps : (List (String × (String × String)))) : Theory :=
  Id.run ((let out := (__kayo_fn_cd_with th ps); (do let __k_if_9 ← (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let k := __k_p1_5; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (let v := __k_p2_8; (if acc then pure true else (if (k == "injective-attribute-meaning") then (pure (v == "injectivity-axiom")) else pure false))))))))) __k_fi_2); if __k_if_9 then (do let __k_sf_12 ← (do let __k_fl_10 ← (pure (__kayo_fn_cd_marked th)); let __k_fi_11 ← (pure (out).injective); __k_fl_10.foldlM (fun acc f => (pure (KayoSet.insert acc f))) __k_fi_11); pure ({ out with injective := __k_sf_12 } : Theory)) else (pure out))) : Id Theory)
def __kayo_fn_cd_settled (e : KoreEnd) : Bool :=
  (match e with | (KoreEnd.Finals _) => true | (KoreEnd.NoModel _) => true | _ => false)
def __kayo_fn_cn_thin (th : Theory) : Theory :=
  Id.run ((pure ({ th with rules := ([] : List Rule), eqns := (KayoMap.empty : KayoMap String (List Eqn)), facts := ([] : List KorePattern) } : Theory)) : Id Theory)
def __kayo_fn_cn_tight (th : Theory) : Theory :=
  Id.run ((if ((__kayo_fn_reading th "constructor-attribute-meaning") == Option.none) then (pure ({ th with readings := (KayoMap.insert (th).readings "constructor-attribute-meaning" "constructors-unless-equated") } : Theory)) else (pure th)) : Id Theory)
def __kayo_fn_cn_held_state (th : Theory) (c : CnState) : Outcome Bool :=
  ((match c with | (CnState.At t _ _) => (KayoBody.lift (__kayo_fn_unwritten_beside_held th t))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cn_state_key (c : CnState) : Outcome String :=
  ((match c with | (CnState.At t ps ns) => (do let __k_a_8 ← (do let __k_a_7 ← (do let __k_a_1 ← (do let __k_a_0 ← (KayoBody.lift (__kayo_fn_print_pat t)); pure (KayoConcat.kConcat __k_a_0 "|")); let __k_b_6 ← (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure ""); __k_fl_2.foldlM (fun acc p => (do let __k_a_5 ← (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (KayoConcat.kConcat acc __k_b_4)); pure (KayoConcat.kConcat __k_a_5 ";"))) __k_fi_3); pure (KayoConcat.kConcat __k_a_1 __k_b_6)); pure (KayoConcat.kConcat __k_a_7 "|")); let __k_b_13 ← (do let __k_fl_9 ← (pure ns); let __k_fi_10 ← (pure ""); __k_fl_9.foldlM (fun acc p => (do let __k_a_12 ← (do let __k_b_11 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (KayoConcat.kConcat acc __k_b_11)); pure (KayoConcat.kConcat __k_a_12 ";"))) __k_fi_10); pure (KayoConcat.kConcat __k_a_8 __k_b_13))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_cn_detailed (v : CnVerdict) : Bool :=
  (match v with | (CnVerdict.Taken ) => true | (CnVerdict.Held _) => true | (CnVerdict.Unknown ) => true | _ => false)
@[expose] section
inductive kayo_cn_term_varsIn where
  | call_cn_term_vars (p : KorePattern) (acc : (List KoreElemVar))
inductive kayo_cn_term_varsOut where
  | ret_cn_term_vars : (List KoreElemVar) → kayo_cn_term_varsOut
abbrev __kayo_req_cn_term_vars {ε : Type} (p : KorePattern) (acc : (List KoreElemVar)) : KayoBody kayo_cn_term_varsIn kayo_cn_term_varsOut ε (List KoreElemVar) :=
  KayoBody.bind (KayoBody.request (.call_cn_term_vars p acc)) fun
    | .ret_cn_term_vars v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cn_term_vars (p : KorePattern) (acc : (List KoreElemVar)) : KayoBody kayo_cn_term_varsIn kayo_cn_term_varsOut Empty (List KoreElemVar) :=
  (match p with | (KorePattern.ElemVar v) => (do let __k_if_2 ← (do let __k_fl_0 ← (pure acc); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun b w => (if b then pure true else (pure (w == v)))) __k_fi_1); if __k_if_2 then (pure acc) else (pure (acc ++ [v]))) | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure acc); __k_fl_3.foldlM (fun a x => ((__kayo_req_cn_term_vars x a))) __k_fi_4) | _ => (pure acc))
def kayo_cn_term_vars_body : kayo_cn_term_varsIn → KayoBody kayo_cn_term_varsIn kayo_cn_term_varsOut Empty kayo_cn_term_varsOut
  | .call_cn_term_vars p acc => do let v ← __kayo_body_cn_term_vars p acc; pure (.ret_cn_term_vars v)
def kayo_cn_term_vars_step (r : kayo_cn_term_varsIn → Outcome kayo_cn_term_varsOut) (s : kayo_cn_term_varsIn) := (kayo_cn_term_vars_body s).run r
theorem kayo_cn_term_vars_fuel_mono : FuelMono (runFuel kayo_cn_term_vars_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cn_term_vars_body)
def __kayo_fn_cn_term_vars_fuel (fuel : Nat) (p : KorePattern) (acc : (List KoreElemVar)) : Outcome (List KoreElemVar) := do
  match ← runFuel kayo_cn_term_vars_step fuel (.call_cn_term_vars p acc) with
  | .ret_cn_term_vars v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_term_vars := @__kayo_fn_cn_term_vars_fuel
def __kayo_fn_cn_term_vars (p : KorePattern) (acc : (List KoreElemVar)) : Outcome (List KoreElemVar) := __kayo_fn_cn_term_vars_fuel defaultFuel p acc
end
def __kayo_fn_cn_bound (s : KoreSort) (l : KorePattern) : Outcome KorePattern :=
  ((do let __k_arg_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_cn_term_vars l ([] : List KoreElemVar))); KayoBody.lift (__kayo_fn_bound_over s __k_arg_0 l)); KayoBody.lift (__kayo_fn_alpha_form __k_arg_1)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_cn_chainIn where
  | call_cn_chain (s : KoreSort) (xs : (List KorePattern))
inductive kayo_cn_chainOut where
  | ret_cn_chain : KorePattern → kayo_cn_chainOut
abbrev __kayo_req_cn_chain {ε : Type} (s : KoreSort) (xs : (List KorePattern)) : KayoBody kayo_cn_chainIn kayo_cn_chainOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_cn_chain s xs)) fun
    | .ret_cn_chain v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cn_chain (s : KoreSort) (xs : (List KorePattern)) : KayoBody kayo_cn_chainIn kayo_cn_chainOut Empty KorePattern :=
  (match xs with | [] => (pure (KorePattern.Top s)) | [x] => (pure x) | (x :: rest) => (do let __k_ca_1 ← (do let __k_el_0 ← ((__kayo_req_cn_chain s rest)); pure [x, __k_el_0]); pure (KorePattern.And s __k_ca_1)))
def kayo_cn_chain_body : kayo_cn_chainIn → KayoBody kayo_cn_chainIn kayo_cn_chainOut Empty kayo_cn_chainOut
  | .call_cn_chain s xs => do let v ← __kayo_body_cn_chain s xs; pure (.ret_cn_chain v)
def kayo_cn_chain_step (r : kayo_cn_chainIn → Outcome kayo_cn_chainOut) (s : kayo_cn_chainIn) := (kayo_cn_chain_body s).run r
theorem kayo_cn_chain_fuel_mono : FuelMono (runFuel kayo_cn_chain_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cn_chain_body)
def __kayo_fn_cn_chain_fuel (fuel : Nat) (s : KoreSort) (xs : (List KorePattern)) : Outcome KorePattern := do
  match ← runFuel kayo_cn_chain_step fuel (.call_cn_chain s xs) with
  | .ret_cn_chain v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_chain := @__kayo_fn_cn_chain_fuel
def __kayo_fn_cn_chain (s : KoreSort) (xs : (List KorePattern)) : Outcome KorePattern := __kayo_fn_cn_chain_fuel defaultFuel s xs
end
def __kayo_fn_cn_final_of (s : KoreSort) (t : KorePattern) (ps : (List KorePattern)) (ns : (List KorePattern)) : Outcome KorePattern :=
  ((do let __k_lv_5 ← (do let __k_fl_0 ← (pure ns); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let l := __fold_el_1; (do let __k_e_4 ← (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_cn_bound s l)); pure (KorePattern.Not s __k_ca_3)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1); (let cuts := __k_lv_5; (do let __k_lv_8 ← (do let __k_fl_6 ← (pure (cuts ++ ps)); let __k_fi_7 ← (pure ([] : List KorePattern)); __k_fl_6.foldlM (fun acc p => (if (__kayo_fn_has_pat acc p) then (pure acc) else (pure (acc ++ [p])))) __k_fi_7); (let preds := __k_lv_8; (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_sort_pats ([t] ++ preds))); KayoBody.lift (__kayo_fn_cn_chain s __k_arg_9)))))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_cn_plain_visit (th : Theory) (t : KorePattern) (ps : (List KorePattern)) (ns : (List KorePattern)) : Outcome CnVisit :=
  ((do let __k_if_0 ← (if (ps != ([] : List KorePattern)) then pure true else (pure (ns != ([] : List KorePattern)))); if __k_if_0 then (pure CnVisit.Stop) else (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_step th MAX_FUEL t)); (match __k_scrut_1 with | ((StepOut.Halt _), _) => (pure CnVisit.Stop) | ((StepOut.Final ), _) => (pure (CnVisit.Final t)) | ((StepOut.Succ xs), _) => (do let __k_ca_8 ← (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure ([] : List CnState)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_7 ← (do let __k_ca_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_may_miss th t ([] : List KorePattern))); KayoBody.lift (__kayo_fn_definedness th t __k_arg_5)); pure (CnState.At x __k_ca_6 ([] : List KorePattern))); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_3); pure (CnVisit.Next __k_ca_8 false))))) : KayoBody Unit Unit Empty CnVisit).run (fun _ => .timeout)
def __kayo_fn_cn_add_pred (p : KorePattern) (ps : (List KorePattern)) : Outcome (List KorePattern) :=
  ((if (__kayo_fn_has_pat ps p) then (pure ps) else (KayoBody.lift (__kayo_fn_insert_ordered p ps))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_cn_is_known (p : Prio) : Bool :=
  (match p with | (Prio.Known _) => true | (Prio.Unknown _) => false)
def __kayo_fn_cn_meet (s : KoreSort) (l : KorePattern) (t : KorePattern) : Outcome KorePattern :=
  ((do let __k_ca_3 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (do let __k_el_0 ← (KayoBody.lift (__kayo_fn_cn_bound s l)); pure [__k_el_0, t]); KayoBody.lift (__kayo_fn_sort_pats __k_arg_1)); KayoBody.lift (__kayo_fn_cn_chain s __k_arg_2)); pure (KorePattern.Ceil s s __k_ca_3)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_cn_canon_litIn where
  | call_cn_canon_lit (th : Theory) (p : KorePattern)
inductive kayo_cn_canon_litOut where
  | ret_cn_canon_lit : KorePattern → kayo_cn_canon_litOut
abbrev __kayo_req_cn_canon_lit {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_cn_canon_litIn kayo_cn_canon_litOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_cn_canon_lit th p)) fun
    | .ret_cn_canon_lit v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cn_canon_lit (th : Theory) (p : KorePattern) : KayoBody kayo_cn_canon_litIn kayo_cn_canon_litOut Empty KorePattern :=
  (match p with | (KorePattern.Dv s raw) => (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_width_of (th).words s)); pure (__k_cmp_0 != Option.none)); if __k_if_1 then (do let __k_scrut_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_word_parts __k_arg_2)); (match __k_scrut_3 with | (Option.some (x, w)) => (pure (KorePattern.Dv s (KayoConcat.kConcat (KayoConcat.kConcat "\"" (__kayo_fn_print_word x w)) "\""))) | Option.none => (pure p))) else (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_canon th p)); KayoBody.lift (__kayo_fn_respell_floats th __k_arg_4))) | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_ca_10 ← (do let __k_ca_9 ← (do let __k_fl_5 ← (pure ps); let __k_fi_6 ← (pure ([] : List KorePattern)); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_8 ← ((__kayo_req_cn_canon_lit th x)); pure (__fold_acc_0 ++ [__k_e_8])))) __k_fi_6); pure (KoreApp.App f ss __k_ca_9)); pure (KorePattern.App __k_ca_10)) | _ => (pure p))
def kayo_cn_canon_lit_body : kayo_cn_canon_litIn → KayoBody kayo_cn_canon_litIn kayo_cn_canon_litOut Empty kayo_cn_canon_litOut
  | .call_cn_canon_lit th p => do let v ← __kayo_body_cn_canon_lit th p; pure (.ret_cn_canon_lit v)
def kayo_cn_canon_lit_step (r : kayo_cn_canon_litIn → Outcome kayo_cn_canon_litOut) (s : kayo_cn_canon_litIn) := (kayo_cn_canon_lit_body s).run r
theorem kayo_cn_canon_lit_fuel_mono : FuelMono (runFuel kayo_cn_canon_lit_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cn_canon_lit_body)
def __kayo_fn_cn_canon_lit_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_cn_canon_lit_step fuel (.call_cn_canon_lit th p) with
  | .ret_cn_canon_lit v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_canon_lit := @__kayo_fn_cn_canon_lit_fuel
def __kayo_fn_cn_canon_lit (th : Theory) (p : KorePattern) : Outcome KorePattern := __kayo_fn_cn_canon_lit_fuel defaultFuel th p
end
def __kayo_fn_cn_canon_pred (th : Theory) (q : KorePattern) : Outcome KorePattern :=
  ((match q with | (KorePattern.Equals a b x y) => (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_cn_canon_lit th x)); (let u := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_cn_canon_lit th y)); (let v := __k_lv_1; (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_pat_lt v u)); if __k_if_2 then (pure (KorePattern.Equals a b v u)) else (pure (KorePattern.Equals a b u v))))))) | _ => (pure q)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_cn_conds (r : Rule) : (List KorePattern) :=
  Id.run ((match r with | (Rule.Rule _ _ cs _ _ _) => (do let __k_fl_0 ← (pure cs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let c := __fold_el_1; (do let __k_if_3 ← (match c with | (KorePattern.Top _) => (pure false) | _ => (pure true)); if __k_if_3 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1)) : Id (List KorePattern))
def __kayo_fn_cn_some_value (env : Env) (a : KoreSort) (b : KoreSort) (x : KorePattern) : Outcome (Option KorePattern) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_instantiate env x)); (let u := __k_lv_0; (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_has_vars u)); if __k_if_1 then (pure Option.none) else (pure (Option.some (KorePattern.Ceil a b u)))))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_cn_req_pred (r : Rule) (env : Env) : Outcome (Option KorePattern) :=
  ((let __k_scrut_0 := (r, (__kayo_fn_cn_conds r)); (match __k_scrut_0 with | ((Rule.Rule _ _ _ _ [] _), [(KorePattern.Ceil a b x)]) => (KayoBody.lift (__kayo_fn_cn_some_value env a b x)) | ((Rule.Rule _ _ _ _ [] _), [(KorePattern.In a b x y)]) => (do let __k_if_3 ← (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_instantiate env x)); let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_instantiate env y)); pure (__k_cmp_1 == __k_cmp_2)); if __k_if_3 then (KayoBody.lift (__kayo_fn_cn_some_value env a b x)) else (pure Option.none)) | ((Rule.Rule _ _ _ _ [] _), [(KorePattern.Equals a b x y)]) => (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_instantiate env x)); (let u := __k_lv_4; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_instantiate env y)); (let v := __k_lv_5; (do let __k_if_7 ← (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_has_vars u)); if __k_sc_6 then pure true else (KayoBody.lift (__kayo_fn_has_vars v))); if __k_if_7 then (pure Option.none) else (do let __k_if_8 ← (KayoBody.lift (__kayo_fn_pat_lt v u)); if __k_if_8 then (pure (Option.some (KorePattern.Equals a b v u))) else (pure (Option.some (KorePattern.Equals a b u v))))))))) | _ => (pure Option.none))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_cn_rule_lhs (r : Rule) : KorePattern :=
  (match r with | (Rule.Rule _ l _ _ _ _) => l)
@[expose] section
inductive kayo_cn_stuck_totalIn where
  | call_cn_stuck_total (th : Theory) (p : KorePattern)
inductive kayo_cn_stuck_totalOut where
  | ret_cn_stuck_total : Bool → kayo_cn_stuck_totalOut
abbrev __kayo_req_cn_stuck_total {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_cn_stuck_totalIn kayo_cn_stuck_totalOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_cn_stuck_total th p)) fun
    | .ret_cn_stuck_total v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cn_stuck_total (th : Theory) (p : KorePattern) : KayoBody kayo_cn_stuck_totalIn kayo_cn_stuck_totalOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ _)) => (do let __k_sc_0 ← (if (KayoSet.contains (th).funcs f) then (pure (KayoSet.contains (th).total f)) else pure false); if __k_sc_0 then (pure (!(KayoMap.contains (th).hooks f))) else pure false) | _ => (pure false))
def kayo_cn_stuck_total_body : kayo_cn_stuck_totalIn → KayoBody kayo_cn_stuck_totalIn kayo_cn_stuck_totalOut Empty kayo_cn_stuck_totalOut
  | .call_cn_stuck_total th p => do let v ← __kayo_body_cn_stuck_total th p; pure (.ret_cn_stuck_total v)
def kayo_cn_stuck_total_step (r : kayo_cn_stuck_totalIn → Outcome kayo_cn_stuck_totalOut) (s : kayo_cn_stuck_totalIn) := (kayo_cn_stuck_total_body s).run r
theorem kayo_cn_stuck_total_fuel_mono : FuelMono (runFuel kayo_cn_stuck_total_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cn_stuck_total_body)
def __kayo_fn_cn_stuck_total_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_cn_stuck_total_step fuel (.call_cn_stuck_total th p) with
  | .ret_cn_stuck_total v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_stuck_total := @__kayo_fn_cn_stuck_total_fuel
def __kayo_fn_cn_stuck_total (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_cn_stuck_total_fuel defaultFuel th p
end
def __kayo_fn_cn_silent (th : Theory) (q : KorePattern) : Outcome Bool :=
  ((match q with | (KorePattern.Ceil _ _ x) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL x)); (match __k_scrut_0 with | ((Ev.Val u), _) => (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_held th u)); if __k_sc_1 then pure true else (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_may_miss th u ([] : List KorePattern))); pure (__k_cmp_2 != ([] : List KorePattern)))) | _ => (pure false))) | (KorePattern.Equals _ _ x y) => (do let __k_scrut_5 ← (do let __k_t1_3 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL x)); let __k_t2_4 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL y)); pure (__k_t1_3, __k_t2_4)); (match __k_scrut_5 with | (((Ev.Val u), _), ((Ev.Val v), _)) => (do let __k_sc_7 ← (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_cn_stuck_total th u)); if __k_sc_6 then (KayoBody.lift (__kayo_fn_is_value th v)) else pure false); if __k_sc_7 then pure true else (do let __k_sc_8 ← (KayoBody.lift (__kayo_fn_cn_stuck_total th v)); if __k_sc_8 then (KayoBody.lift (__kayo_fn_is_value th u)) else pure false)) | _ => (pure false))) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cn_req_open (th : Theory) (ps : (List KorePattern)) (s : KoreSort) (t : KorePattern) (r : Rule) : Outcome (Option KorePattern) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_match_all th (__kayo_fn_empty_env ) (__kayo_fn_cn_rule_lhs r) t)); (match __k_scrut_0 with | (Matches.Envs [env]) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_cn_req_pred r env)); (match __k_scrut_1 with | (Option.some raw) => (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_cn_canon_pred th raw)); (let q := __k_lv_2; (do let __k_if_4 ← (do let __k_sc_3 ← (if (!(__kayo_fn_has_pat ps q)) then (pure (!(__kayo_fn_has_pat ps (KorePattern.Not s q)))) else pure false); if __k_sc_3 then (KayoBody.lift (__kayo_fn_cn_silent th raw)) else pure false); if __k_if_4 then (pure (Option.some q)) else (pure Option.none)))) | Option.none => (pure Option.none))) | _ => (pure Option.none))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_cn_successors (th : Theory) (xs : (List KorePattern)) (ps : (List KorePattern)) (ns : (List KorePattern)) (s : KoreSort) (t : KorePattern) : Outcome (List CnState) :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_may_miss th t ([] : List KorePattern))); KayoBody.lift (__kayo_fn_definedness th t __k_arg_2)); let __k_fi_1 ← (pure ps); __k_fl_0.foldlM (fun acc c => (KayoBody.lift (__kayo_fn_cn_add_pred c acc))) __k_fi_1); (let kept := __k_lv_3; (do let __k_lv_8 ← (do let __k_fl_4 ← (pure ns); let __k_fi_5 ← (pure kept); __k_fl_4.foldlM (fun acc l => (do let __k_arg_7 ← (do let __k_ca_6 ← (KayoBody.lift (__kayo_fn_cn_meet s l t)); pure (KorePattern.Not s __k_ca_6)); KayoBody.lift (__kayo_fn_cn_add_pred __k_arg_7 acc))) __k_fi_5); (let carried := __k_lv_8; (do let __k_fl_9 ← (pure xs); let __k_fi_10 ← (pure ([] : List CnState)); __k_fl_9.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (pure (__fold_acc_0 ++ [(CnState.At x carried ([] : List KorePattern))])))) __k_fi_10))))) : KayoBody Unit Unit Empty (List CnState)).run (fun _ => .timeout)
def __kayo_fn_cn_split_visit (th : Theory) (s : KoreSort) (t : KorePattern) (ps : (List KorePattern)) (ns : (List KorePattern)) (vs : (List (Rule × CnVerdict))) : Outcome CnVisit :=
  ((do let __k_if_6 ← (do let __k_fl_0 ← (pure vs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let r := __k_p1_4; (let v := __k_p2_5; (if acc then pure true else (if (v != CnVerdict.Cut) then (pure (!(__kayo_fn_cn_is_known (__kayo_fn_rule_prio r)))) else pure false)))))))) __k_fi_1); if __k_if_6 then (pure CnVisit.Stop) else (do let __k_lv_18 ← (do let __k_fl_7 ← (pure vs); let __k_fi_8 ← (pure (Option.some (([] : List (Int × (List KorePattern))), ([] : List (Int × CnOpen))))); __k_fl_7.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_10 ← (pure __fold_elem); (let __k_p1_16 := (__k_lv_10).1; let __k_p2_17 := (__k_lv_10).2; (let r := __k_p1_16; (let v := __k_p2_17; (match acc with | Option.none => (pure acc) | (Option.some (hs, os)) => (do let __k_lv_11 ← (KayoLift.kLift (__kayo_checked_prio_value (__kayo_fn_rule_prio r))); (let n := __k_lv_11; (match v with | (CnVerdict.Fires ) => (do let __k_scrut_12 ← (KayoBody.lift (__kayo_fn_cn_one_rule th r t)); (match __k_scrut_12 with | (Option.some []) => (pure acc) | (Option.some xs) => (pure (Option.some ((hs ++ [(n, xs)]), os))) | Option.none => (do let __k_scrut_13 ← (KayoBody.lift (__kayo_fn_cn_req_open th ps s t r)); (match __k_scrut_13 with | (Option.some q) => (pure (Option.some (hs, (os ++ [(n, (CnOpen.Req q))])))) | Option.none => (pure Option.none))))) | (CnVerdict.Taken ) => (do let __k_scrut_14 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL (__kayo_fn_cn_rule_rhs r))); (match __k_scrut_14 with | ((Ev.Val x), _) => (pure (Option.some ((hs ++ [(n, [x])]), os))) | ((Ev.Stop _), _) => (pure Option.none))) | (CnVerdict.Held y) => (do let __k_scrut_15 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL y)); (match __k_scrut_15 with | ((Ev.Val x), _) => (pure (Option.some ((hs ++ [(n, [x])]), os))) | ((Ev.Stop _), _) => (pure Option.none))) | (CnVerdict.Unknown ) => (pure (Option.some (hs, (os ++ [(n, (CnOpen.Side (__kayo_fn_cn_rule_lhs r)))])))) | _ => (pure acc))))))))))) __k_fi_8); (let scan := __k_lv_18; (match scan with | Option.none => (pure CnVisit.Stop) | (Option.some (hits, opens)) => (do let __k_lv_26 ← (do let __k_fl_19 ← (pure hits); let __k_fi_20 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); __k_fl_19.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_22 ← (pure __fold_elem); (let __k_p1_24 := (__k_lv_22).1; let __k_p2_25 := (__k_lv_22).2; (let n := __k_p1_24; (do let __k_if_23 ← (if (decide (acc < (0 : Int))) then pure true else (pure (decide (n < acc)))); if __k_if_23 then (pure n) else (pure acc))))))) __k_fi_20); (let low := __k_lv_26; (do let __k_lv_33 ← (do let __k_fl_27 ← (pure opens); let __k_fi_28 ← (pure ([] : List (Int × CnOpen))); __k_fl_27.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_29 ← (pure __fold_el_1); (let __k_p1_31 := (__k_lv_29).1; let __k_p2_32 := (__k_lv_29).2; (let n := __k_p1_31; (do let __k_if_30 ← (if (decide (low < (0 : Int))) then pure true else (pure (decide (n <= low)))); if __k_if_30 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))))) __k_fi_28); (let pending := __k_lv_33; (do let __k_lv_40 ← (do let __k_fl_34 ← (pure pending); let __k_fi_35 ← (pure ([] : List KorePattern)); __k_fl_34.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_36 ← (pure __fold_el_3); (let __k_p1_38 := (__k_lv_36).1; let __k_p2_39 := (__k_lv_36).2; (let o := __k_p2_39; (do let __k_scrut_37 ← (match o with | (CnOpen.Req q) => (pure (Option.some q)) | (CnOpen.Side _) => (pure Option.none)); (match __k_scrut_37 with | (Option.some __fm_val_4) => (pure (__fold_acc_2 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_2))))))) __k_fi_35); (let reqs := __k_lv_40; (do let __k_lv_50 ← (do let __k_fl_41 ← (pure pending); let __k_fi_42 ← (pure ([] : List (Int × (KorePattern × KorePattern)))); __k_fl_41.foldlM (fun __fold_acc_5 __fold_el_6 => (do let __k_lv_43 ← (pure __fold_el_6); (let __k_p1_48 := (__k_lv_43).1; let __k_p2_49 := (__k_lv_43).2; (let n := __k_p1_48; (let o := __k_p2_49; (do let __k_scrut_47 ← (match o with | (CnOpen.Side l) => (do let __k_arg_46 ← (do let __k_t2_45 ← (do let __k_t1_44 ← (KayoBody.lift (__kayo_fn_cn_bound s l)); pure (__k_t1_44, l)); pure (n, __k_t2_45)); pure (Option.some __k_arg_46)) | (CnOpen.Req _) => (pure Option.none)); (match __k_scrut_47 with | (Option.some __fm_val_7) => (pure (__fold_acc_5 ++ [__fm_val_7])) | Option.none => (pure __fold_acc_5)))))))) __k_fi_42); (let sides := __k_lv_50; (let __k_scrut_51 := (reqs, sides); (match __k_scrut_51 with | ([], []) => (if (decide (low < (0 : Int))) then (do let __k_ca_63 ← (do let __k_arg_52 ← (KayoBody.lift (__kayo_fn_respell_floats th t)); let __k_arg_57 ← (do let __k_fl_53 ← (pure ps); let __k_fi_54 ← (pure ([] : List KorePattern)); __k_fl_53.foldlM (fun __fold_acc_8 __fold_el_9 => (let p := __fold_el_9; (do let __k_e_56 ← (KayoBody.lift (__kayo_fn_respell_floats th p)); pure (__fold_acc_8 ++ [__k_e_56])))) __k_fi_54); let __k_arg_62 ← (do let __k_fl_58 ← (pure ns); let __k_fi_59 ← (pure ([] : List KorePattern)); __k_fl_58.foldlM (fun __fold_acc_10 __fold_el_11 => (let l := __fold_el_11; (do let __k_e_61 ← (KayoBody.lift (__kayo_fn_respell_floats th l)); pure (__fold_acc_10 ++ [__k_e_61])))) __k_fi_59); KayoBody.lift (__kayo_fn_cn_final_of s __k_arg_52 __k_arg_57 __k_arg_62)); pure (CnVisit.Final __k_ca_63)) else (do let __k_ca_73 ← (do let __k_arg_72 ← (do let __k_fl_64 ← (pure hits); let __k_fi_65 ← (pure ([] : List KorePattern)); __k_fl_64.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_67 ← (pure __fold_elem); (let __k_p1_70 := (__k_lv_67).1; let __k_p2_71 := (__k_lv_67).2; (let n := __k_p1_70; (let xs := __k_p2_71; (if (n == low) then (do let __k_fl_68 ← (pure xs); let __k_fi_69 ← (pure acc); __k_fl_68.foldlM (fun a x => (if (__kayo_fn_has_pat a x) then (pure a) else (pure (a ++ [x])))) __k_fi_69) else (pure acc)))))))) __k_fi_65); KayoBody.lift (__kayo_fn_cn_successors th __k_arg_72 ps ns s t)); pure (CnVisit.Next __k_ca_73 false))) | ([q], []) => (do let __k_ca_78 ← (do let __k_el_75 ← (do let __k_ca_74 ← (KayoBody.lift (__kayo_fn_cn_add_pred (KorePattern.Not s q) ps)); pure (CnState.At t __k_ca_74 ns)); let __k_el_77 ← (do let __k_ca_76 ← (KayoBody.lift (__kayo_fn_cn_add_pred q ps)); pure (CnState.At t __k_ca_76 ns)); pure [__k_el_75, __k_el_77]); pure (CnVisit.Next __k_ca_78 true)) | ([], (first :: more)) => (do let __k_lv_93 ← (do let __k_fl_79 ← (pure more); let __k_fi_80 ← (pure first); __k_fl_79.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_81 ← (pure __fold_acc); (let __k_p1_89 := (__k_lv_81).1; let __k_p2_90 := (__k_lv_81).2; (let n := __k_p1_89; (let __k_p1_91 := (__k_p2_90).1; let __k_p2_92 := (__k_p2_90).2; (let b := __k_p1_91; (let x := __k_p2_92; (do let __k_lv_82 ← (pure __fold_elem); (let __k_p1_85 := (__k_lv_82).1; let __k_p2_86 := (__k_lv_82).2; (let m := __k_p1_85; (let __k_p1_87 := (__k_p2_86).1; let __k_p2_88 := (__k_p2_86).2; (let c := __k_p1_87; (let y := __k_p2_88; (do let __k_if_84 ← (if (decide (m < n)) then pure true else (if (m == n) then (do let __k_cmp_83 ← (KayoBody.lift (__kayo_fn_pat_cmp c b)); pure (decide (__k_cmp_83 < (0 : Int)))) else pure false)); if __k_if_84 then (pure (m, (c, y))) else (pure (n, (b, x))))))))))))))))) __k_fi_80); (let __k_p1_98 := (__k_lv_93).1; let __k_p2_99 := (__k_lv_93).2; (let __k_p1_100 := (__k_p2_99).1; let __k_p2_101 := (__k_p2_99).2; (let l := __k_p2_101; (do let __k_ca_97 ← (do let __k_el_96 ← (do let __k_ca_95 ← (do let __k_arg_94 ← (KayoBody.lift (__kayo_fn_cn_meet s l t)); KayoBody.lift (__kayo_fn_cn_add_pred __k_arg_94 ps)); pure (CnState.At t __k_ca_95 ns)); pure [(CnState.At t ps (ns ++ [l])), __k_el_96]); pure (CnVisit.Next __k_ca_97 true)))))) | _ => (pure CnVisit.Stop))))))))))))))) : KayoBody Unit Unit Empty CnVisit).run (fun _ => .timeout)
def __kayo_fn_cn_state_sort (th : Theory) (t : KorePattern) : Outcome (Option KoreSort) :=
  ((KayoBody.lift (__kayo_fn_result_in (th).syms t)) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
def __kayo_fn_cn_fold_apart (xs : (List (Option Bool))) : (Option Bool) :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (Option.some false)); __k_fl_0.foldlM (fun acc x => (let __k_scrut_2 := (acc, x); (match __k_scrut_2 with | ((Option.some true), _) => (pure acc) | (_, (Option.some true)) => (pure (Option.some true)) | (Option.none, _) => (pure Option.none) | (_, Option.none) => (pure Option.none) | _ => (pure acc)))) __k_fi_1) : Id (Option Bool))
def __kayo_fn_cn_coll_head (th : Theory) (f : String) : Bool :=
  Id.run ((if ((__kayo_fn_coll_of th f) != Option.none) then pure true else (pure (KayoMap.contains (th).coll_syms f))) : Id Bool)
@[expose] section
inductive kayo_cn_args_apartIn where
  | call_cn_args_apart (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern))
  | call_cn_lhs_apart (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern)
inductive kayo_cn_args_apartOut where
  | ret_cn_args_apart : (Option Bool) → kayo_cn_args_apartOut
  | ret_cn_lhs_apart : (Option Bool) → kayo_cn_args_apartOut
abbrev __kayo_req_cn_args_apart {ε : Type} (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) : KayoBody kayo_cn_args_apartIn kayo_cn_args_apartOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_cn_args_apart th tight ls ts)) fun
    | .ret_cn_args_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_cn_lhs_apart {ε : Type} (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) : KayoBody kayo_cn_args_apartIn kayo_cn_args_apartOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_cn_lhs_apart th tight l t)) fun
    | .ret_cn_lhs_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cn_args_apart (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) : KayoBody kayo_cn_args_apartIn kayo_cn_args_apartOut Empty (Option Bool) :=
  (let __k_scrut_0 := (ls, ts); (match __k_scrut_0 with | ((x :: xr), (y :: yr)) => (do let __k_arg_3 ← (do let __k_el_1 ← ((__kayo_req_cn_lhs_apart th tight x y)); let __k_el_2 ← ((__kayo_req_cn_args_apart th tight xr yr)); pure [__k_el_1, __k_el_2]); pure (__kayo_fn_cn_fold_apart __k_arg_3)) | _ => (pure (Option.some false))))
def __kayo_body_cn_lhs_apart (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) : KayoBody kayo_cn_args_apartIn kayo_cn_args_apartOut Empty (Option Bool) :=
  (let __k_scrut_0 := (l, t); (match __k_scrut_0 with | ((KorePattern.ElemVar _), _) => (pure (Option.some false)) | ((KorePattern.Top _), _) => (pure (Option.some false)) | ((KorePattern.And _ xs), _) => (do let __k_arg_5 ← (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure ([] : List (Option Bool))); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_4 ← ((__kayo_req_cn_lhs_apart th tight x t)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_2); pure (__kayo_fn_cn_fold_apart __k_arg_5)) | ((KorePattern.App (KoreApp.App f fs ls)), (KorePattern.App (KoreApp.App g gs ts))) => (do let __k_if_9 ← (do let __k_sc_8 ← (do let __k_sc_6 ← (if (f != g) then pure true else (pure (__kayo_fn_cn_built_coll th f))); if __k_sc_6 then (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_has_vars l)); pure (!__k_nb_7)) else pure false); if __k_sc_8 then (KayoBody.lift (__kayo_fn_ranged th l t)) else pure false); if __k_if_9 then (do let __k_arg_11 ← (do let __k_cmp_10 ← (KayoBody.lift (__kayo_fn_range_equal th l t)); pure (__k_cmp_10 == (Option.some false))); pure (Option.some __k_arg_11)) else (do let __k_if_12 ← (if (__kayo_fn_cn_coll_head th f) then pure true else (pure (__kayo_fn_cn_coll_head th g))); if __k_if_12 then (pure Option.none) else (if (f == g) then (do let __k_if_13 ← (if (fs != gs) then pure true else (pure ((UInt64.ofNat (ls).length) != (UInt64.ofNat (ts).length)))); if __k_if_13 then (pure Option.none) else (do let __k_if_16 ← (do let __k_sc_14 ← (if (!(KayoSet.contains ((th).ovl).lawful f)) then (KayoBody.lift (__kayo_fn_injective_head th f fs)) else pure false); if __k_sc_14 then pure true else (do let __k_sc_15 ← (if tight then (pure (KayoSet.contains (th).funcs f)) else pure false); if __k_sc_15 then (pure (!(KayoMap.contains (th).hooks f))) else pure false)); if __k_if_16 then ((__kayo_req_cn_args_apart th tight ls ts)) else (pure (Option.some false)))) else (do let __k_if_17 ← (KayoBody.lift (__kayo_fn_apart th l t)); if __k_if_17 then (pure (Option.some true)) else (do let __k_if_18 ← (if (__kayo_fn_touches (th).ovl f) then pure true else (pure (__kayo_fn_touches (th).ovl g))); if __k_if_18 then (if (__kayo_fn_linked (th).ovl f g) then (do let __k_arg_21 ← (do let __k_ca_20 ← (do let __k_ca_19 ← (KayoBody.lift (__kayo_fn_raised (__kayo_fn_sorts_of (th).syms g) (__kayo_fn_sorts_of (th).syms f) ts)); pure (KoreApp.App f ([] : List KoreSort) __k_ca_19)); pure (KorePattern.App __k_ca_20)); (__kayo_req_cn_lhs_apart th tight l __k_arg_21)) else (pure (Option.some false))) else (do let __k_if_22 ← (if tight then (if (f == "inj") then pure true else (pure (g == "inj"))) else pure false); if __k_if_22 then (pure (Option.some true)) else (do let __k_if_28 ← (do let __k_sc_24 ← (if tight then (do let __k_nb_23 ← (KayoBody.lift (__kayo_fn_has_vars l)); pure (!__k_nb_23)) else pure false); if __k_sc_24 then (do let __k_sc_26 ← (do let __k_sc_25 ← (KayoBody.lift (__kayo_fn_strictly_inside l t)); if __k_sc_25 then (pure (!(KayoSet.contains (th).funcs g))) else pure false); if __k_sc_26 then pure true else (do let __k_sc_27 ← (KayoBody.lift (__kayo_fn_strictly_inside t l)); if __k_sc_27 then (pure (!(KayoSet.contains (th).funcs f))) else pure false)) else pure false); if __k_if_28 then (pure (Option.some true)) else (pure (Option.some false))))))))) | ((KorePattern.Dv _ _), (KorePattern.Dv _ _)) => (do let __k_if_29 ← (KayoBody.lift (__kayo_fn_apart th l t)); if __k_if_29 then (pure (Option.some true)) else (pure Option.none)) | (_, (KorePattern.ElemVar (KoreElemVar.ElemVar n _))) => (if (__kayo_fn_marked_name n) then (do let __k_arg_30 ← (KayoBody.lift (__kayo_fn_apart th l t)); pure (Option.some __k_arg_30)) else (pure Option.none)) | ((KorePattern.App (KoreApp.App f _ _)), (KorePattern.Dv _ _)) => (do let __k_arg_31 ← (if tight then (if (KayoSet.contains (th).ctors f) then pure true else (pure (f == "inj"))) else pure false); pure (Option.some __k_arg_31)) | ((KorePattern.Dv _ _), (KorePattern.App (KoreApp.App g _ _))) => (do let __k_arg_32 ← (if tight then (if (KayoSet.contains (th).ctors g) then pure true else (pure (g == "inj"))) else pure false); pure (Option.some __k_arg_32)) | _ => (pure Option.none)))
def kayo_cn_args_apart_body : kayo_cn_args_apartIn → KayoBody kayo_cn_args_apartIn kayo_cn_args_apartOut Empty kayo_cn_args_apartOut
  | .call_cn_args_apart th tight ls ts => do let v ← __kayo_body_cn_args_apart th tight ls ts; pure (.ret_cn_args_apart v)
  | .call_cn_lhs_apart th tight l t => do let v ← __kayo_body_cn_lhs_apart th tight l t; pure (.ret_cn_lhs_apart v)
def kayo_cn_args_apart_step (r : kayo_cn_args_apartIn → Outcome kayo_cn_args_apartOut) (s : kayo_cn_args_apartIn) := (kayo_cn_args_apart_body s).run r
theorem kayo_cn_args_apart_fuel_mono : FuelMono (runFuel kayo_cn_args_apart_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cn_args_apart_body)
theorem kayo_cn_args_apart_step_eq (__r : kayo_cn_args_apartIn → Outcome kayo_cn_args_apartOut) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    kayo_cn_args_apart_step __r (.call_cn_args_apart th tight ls ts) =
      KayoProg.run (do let v ← __kayo_body_cn_args_apart th tight ls ts; pure (.ret_cn_args_apart v)) __r := rfl
abbrev kayo_cn_lhs_apartIn := kayo_cn_args_apartIn
abbrev kayo_cn_lhs_apartOut := kayo_cn_args_apartOut
abbrev kayo_cn_lhs_apart_step := kayo_cn_args_apart_step
theorem kayo_cn_lhs_apart_fuel_mono : FuelMono (runFuel kayo_cn_lhs_apart_step) := kayo_cn_args_apart_fuel_mono
theorem kayo_cn_lhs_apart_step_eq (__r : kayo_cn_args_apartIn → Outcome kayo_cn_args_apartOut) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) :
    kayo_cn_lhs_apart_step __r (.call_cn_lhs_apart th tight l t) =
      KayoProg.run (do let v ← __kayo_body_cn_lhs_apart th tight l t; pure (.ret_cn_lhs_apart v)) __r := rfl
def __kayo_fn_cn_args_apart_fuel (fuel : Nat) (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) : Outcome (Option Bool) := do
  match ← runFuel kayo_cn_args_apart_step fuel (.call_cn_args_apart th tight ls ts) with
  | .ret_cn_args_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_args_apart := @__kayo_fn_cn_args_apart_fuel
def __kayo_fn_cn_args_apart (th : Theory) (tight : Bool) (ls : (List KorePattern)) (ts : (List KorePattern)) : Outcome (Option Bool) := __kayo_fn_cn_args_apart_fuel defaultFuel th tight ls ts
def __kayo_fn_cn_lhs_apart_fuel (fuel : Nat) (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) : Outcome (Option Bool) := do
  match ← runFuel kayo_cn_args_apart_step fuel (.call_cn_lhs_apart th tight l t) with
  | .ret_cn_lhs_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_lhs_apart := @__kayo_fn_cn_lhs_apart_fuel
def __kayo_fn_cn_lhs_apart (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) : Outcome (Option Bool) := __kayo_fn_cn_lhs_apart_fuel defaultFuel th tight l t
end
@[expose] section
inductive kayo_cn_bindingsIn where
  | call_cn_bindings (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern)))
  | call_cn_bindings_all (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern)))
inductive kayo_cn_bindingsOut where
  | ret_cn_bindings : (List (KoreElemVar × KorePattern)) → kayo_cn_bindingsOut
  | ret_cn_bindings_all : (List (KoreElemVar × KorePattern)) → kayo_cn_bindingsOut
abbrev __kayo_req_cn_bindings {ε : Type} (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) : KayoBody kayo_cn_bindingsIn kayo_cn_bindingsOut ε (List (KoreElemVar × KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_cn_bindings th l t acc)) fun
    | .ret_cn_bindings v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_cn_bindings_all {ε : Type} (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) : KayoBody kayo_cn_bindingsIn kayo_cn_bindingsOut ε (List (KoreElemVar × KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_cn_bindings_all th ls ts acc)) fun
    | .ret_cn_bindings_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cn_bindings (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) : KayoBody kayo_cn_bindingsIn kayo_cn_bindingsOut Empty (List (KoreElemVar × KorePattern)) :=
  (let __k_scrut_0 := (l, t); (match __k_scrut_0 with | ((KorePattern.ElemVar v), _) => (pure (acc ++ [(v, t)])) | ((KorePattern.App (KoreApp.App f fs ls)), (KorePattern.App (KoreApp.App g gs ts))) => (do let __k_if_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_1 then (pure ((UInt64.ofNat (ls).length) == (UInt64.ofNat (ts).length))) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_injective_head th f fs)) else pure false); if __k_if_3 then ((__kayo_req_cn_bindings_all th ls ts acc)) else (pure acc)) | _ => (pure acc)))
def __kayo_body_cn_bindings_all (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) : KayoBody kayo_cn_bindingsIn kayo_cn_bindingsOut Empty (List (KoreElemVar × KorePattern)) :=
  (let __k_scrut_0 := (ls, ts); (match __k_scrut_0 with | ((x :: xr), (y :: yr)) => (do let __k_arg_1 ← ((__kayo_req_cn_bindings th x y acc)); (__kayo_req_cn_bindings_all th xr yr __k_arg_1)) | _ => (pure acc)))
def kayo_cn_bindings_body : kayo_cn_bindingsIn → KayoBody kayo_cn_bindingsIn kayo_cn_bindingsOut Empty kayo_cn_bindingsOut
  | .call_cn_bindings th l t acc => do let v ← __kayo_body_cn_bindings th l t acc; pure (.ret_cn_bindings v)
  | .call_cn_bindings_all th ls ts acc => do let v ← __kayo_body_cn_bindings_all th ls ts acc; pure (.ret_cn_bindings_all v)
def kayo_cn_bindings_step (r : kayo_cn_bindingsIn → Outcome kayo_cn_bindingsOut) (s : kayo_cn_bindingsIn) := (kayo_cn_bindings_body s).run r
theorem kayo_cn_bindings_fuel_mono : FuelMono (runFuel kayo_cn_bindings_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cn_bindings_body)
theorem kayo_cn_bindings_step_eq (__r : kayo_cn_bindingsIn → Outcome kayo_cn_bindingsOut) (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) :
    kayo_cn_bindings_step __r (.call_cn_bindings th l t acc) =
      KayoProg.run (do let v ← __kayo_body_cn_bindings th l t acc; pure (.ret_cn_bindings v)) __r := rfl
abbrev kayo_cn_bindings_allIn := kayo_cn_bindingsIn
abbrev kayo_cn_bindings_allOut := kayo_cn_bindingsOut
abbrev kayo_cn_bindings_all_step := kayo_cn_bindings_step
theorem kayo_cn_bindings_all_fuel_mono : FuelMono (runFuel kayo_cn_bindings_all_step) := kayo_cn_bindings_fuel_mono
theorem kayo_cn_bindings_all_step_eq (__r : kayo_cn_bindingsIn → Outcome kayo_cn_bindingsOut) (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) :
    kayo_cn_bindings_all_step __r (.call_cn_bindings_all th ls ts acc) =
      KayoProg.run (do let v ← __kayo_body_cn_bindings_all th ls ts acc; pure (.ret_cn_bindings_all v)) __r := rfl
def __kayo_fn_cn_bindings_fuel (fuel : Nat) (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) : Outcome (List (KoreElemVar × KorePattern)) := do
  match ← runFuel kayo_cn_bindings_step fuel (.call_cn_bindings th l t acc) with
  | .ret_cn_bindings v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_bindings := @__kayo_fn_cn_bindings_fuel
def __kayo_fn_cn_bindings (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) : Outcome (List (KoreElemVar × KorePattern)) := __kayo_fn_cn_bindings_fuel defaultFuel th l t acc
def __kayo_fn_cn_bindings_all_fuel (fuel : Nat) (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) : Outcome (List (KoreElemVar × KorePattern)) := do
  match ← runFuel kayo_cn_bindings_step fuel (.call_cn_bindings_all th ls ts acc) with
  | .ret_cn_bindings_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_bindings_all := @__kayo_fn_cn_bindings_all_fuel
def __kayo_fn_cn_bindings_all (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) : Outcome (List (KoreElemVar × KorePattern)) := __kayo_fn_cn_bindings_all_fuel defaultFuel th ls ts acc
end
def __kayo_fn_cn_repeat_apart (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) : Outcome (Option Bool) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_cn_bindings th l t ([] : List (KoreElemVar × KorePattern)))); (let bs := __k_lv_0; (do let __k_arg_16 ← (do let __k_fl_1 ← (pure bs); let __k_fi_2 ← (pure ([] : List (Option Bool))); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (let __k_p1_14 := (__k_lv_3).1; let __k_p2_15 := (__k_lv_3).2; (let v := __k_p1_14; (let x := __k_p2_15; (do let __k_e_13 ← (do let __k_arg_12 ← (do let __k_fl_4 ← (pure bs); let __k_fi_5 ← (pure ([] : List (Option Bool))); __k_fl_4.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_6 ← (pure __fold_el_3); (let __k_p1_10 := (__k_lv_6).1; let __k_p2_11 := (__k_lv_6).2; (let w := __k_p1_10; (let y := __k_p2_11; (do let __k_scrut_9 ← (do let __k_if_7 ← (if (w == v) then (pure (x != y)) else pure false); if __k_if_7 then (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_cn_lhs_apart th tight x y)); pure (Option.some __k_arg_8)) else (pure Option.none)); (match __k_scrut_9 with | (Option.some __fm_val_4) => (pure (__fold_acc_2 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_2)))))))) __k_fi_5); pure (__kayo_fn_cn_fold_apart __k_arg_12)); pure (__fold_acc_0 ++ [__k_e_13]))))))) __k_fi_2); pure (__kayo_fn_cn_fold_apart __k_arg_16)))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
def __kayo_fn_cn_left_apart (th : Theory) (tight : Bool) (l : KorePattern) (t : KorePattern) : Outcome (Option Bool) :=
  ((do let __k_arg_2 ← (do let __k_el_0 ← (KayoBody.lift (__kayo_fn_cn_lhs_apart th tight l t)); let __k_el_1 ← (KayoBody.lift (__kayo_fn_cn_repeat_apart th tight l t)); pure [__k_el_0, __k_el_1]); pure (__kayo_fn_cn_fold_apart __k_arg_2)) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
def __kayo_fn_cn_plain_rule (r : Rule) : Bool :=
  (match r with | (Rule.Rule _ _ [] _ [] _) => true | _ => false)
@[expose] section
inductive kayo_cn_coll_inIn where
  | call_cn_coll_in (th : Theory) (p : KorePattern)
inductive kayo_cn_coll_inOut where
  | ret_cn_coll_in : Bool → kayo_cn_coll_inOut
abbrev __kayo_req_cn_coll_in {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_cn_coll_inIn kayo_cn_coll_inOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_cn_coll_in th p)) fun
    | .ret_cn_coll_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cn_coll_in (th : Theory) (p : KorePattern) : KayoBody kayo_cn_coll_inIn kayo_cn_coll_inOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (if (!(kayoStrStartsWith (KayoMap.getOr (th).hooks f "") "RANGEMAP.")) then (if (__kayo_fn_cn_built_coll th f) then pure true else (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_cn_coll_in th x)))) __k_fi_1)) else pure false) | _ => (pure false))
def kayo_cn_coll_in_body : kayo_cn_coll_inIn → KayoBody kayo_cn_coll_inIn kayo_cn_coll_inOut Empty kayo_cn_coll_inOut
  | .call_cn_coll_in th p => do let v ← __kayo_body_cn_coll_in th p; pure (.ret_cn_coll_in v)
def kayo_cn_coll_in_step (r : kayo_cn_coll_inIn → Outcome kayo_cn_coll_inOut) (s : kayo_cn_coll_inIn) := (kayo_cn_coll_in_body s).run r
theorem kayo_cn_coll_in_fuel_mono : FuelMono (runFuel kayo_cn_coll_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cn_coll_in_body)
def __kayo_fn_cn_coll_in_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_cn_coll_in_step fuel (.call_cn_coll_in th p) with
  | .ret_cn_coll_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_coll_in := @__kayo_fn_cn_coll_in_fuel
def __kayo_fn_cn_coll_in (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_cn_coll_in_fuel defaultFuel th p
end
@[expose] section
inductive kayo_cn_hooked_inIn where
  | call_cn_hooked_in (th : Theory) (p : KorePattern)
inductive kayo_cn_hooked_inOut where
  | ret_cn_hooked_in : Bool → kayo_cn_hooked_inOut
abbrev __kayo_req_cn_hooked_in {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_cn_hooked_inIn kayo_cn_hooked_inOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_cn_hooked_in th p)) fun
    | .ret_cn_hooked_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cn_hooked_in (th : Theory) (p : KorePattern) : KayoBody kayo_cn_hooked_inIn kayo_cn_hooked_inOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (if (KayoMap.contains (th).hooks f) then pure true else (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_cn_hooked_in th x)))) __k_fi_1)) | _ => (pure false))
def kayo_cn_hooked_in_body : kayo_cn_hooked_inIn → KayoBody kayo_cn_hooked_inIn kayo_cn_hooked_inOut Empty kayo_cn_hooked_inOut
  | .call_cn_hooked_in th p => do let v ← __kayo_body_cn_hooked_in th p; pure (.ret_cn_hooked_in v)
def kayo_cn_hooked_in_step (r : kayo_cn_hooked_inIn → Outcome kayo_cn_hooked_inOut) (s : kayo_cn_hooked_inIn) := (kayo_cn_hooked_in_body s).run r
theorem kayo_cn_hooked_in_fuel_mono : FuelMono (runFuel kayo_cn_hooked_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cn_hooked_in_body)
def __kayo_fn_cn_hooked_in_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_cn_hooked_in_step fuel (.call_cn_hooked_in th p) with
  | .ret_cn_hooked_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_hooked_in := @__kayo_fn_cn_hooked_in_fuel
def __kayo_fn_cn_hooked_in (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_cn_hooked_in_fuel defaultFuel th p
end
@[expose] section
inductive kayo_cn_one_valueIn where
  | call_cn_one_value (th : Theory) (t : KorePattern)
inductive kayo_cn_one_valueOut where
  | ret_cn_one_value : Bool → kayo_cn_one_valueOut
abbrev __kayo_req_cn_one_value {ε : Type} (th : Theory) (t : KorePattern) : KayoBody kayo_cn_one_valueIn kayo_cn_one_valueOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_cn_one_value th t)) fun
    | .ret_cn_one_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cn_one_value (th : Theory) (t : KorePattern) : KayoBody kayo_cn_one_valueIn kayo_cn_one_valueOut Empty Bool :=
  (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_one_value th t)); if __k_sc_0 then pure true else (KayoBody.lift (__kayo_fn_has_choice th t))); if __k_sc_1 then pure true else (match t with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_one_value th (KorePattern.App (KoreApp.App f fs ([] : List KorePattern))))); if __k_sc_2 then (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun acc x => (if acc then ((__kayo_req_cn_one_value th x)) else pure false)) __k_fi_4) else pure false) | _ => (pure false)))
def kayo_cn_one_value_body : kayo_cn_one_valueIn → KayoBody kayo_cn_one_valueIn kayo_cn_one_valueOut Empty kayo_cn_one_valueOut
  | .call_cn_one_value th t => do let v ← __kayo_body_cn_one_value th t; pure (.ret_cn_one_value v)
def kayo_cn_one_value_step (r : kayo_cn_one_valueIn → Outcome kayo_cn_one_valueOut) (s : kayo_cn_one_valueIn) := (kayo_cn_one_value_body s).run r
theorem kayo_cn_one_value_fuel_mono : FuelMono (runFuel kayo_cn_one_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cn_one_value_body)
def __kayo_fn_cn_one_value_fuel (fuel : Nat) (th : Theory) (t : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_cn_one_value_step fuel (.call_cn_one_value th t) with
  | .ret_cn_one_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_one_value := @__kayo_fn_cn_one_value_fuel
def __kayo_fn_cn_one_value (th : Theory) (t : KorePattern) : Outcome Bool := __kayo_fn_cn_one_value_fuel defaultFuel th t
end
@[expose] section
inductive kayo_unnamed_callsIn where
  | call_unnamed_calls (th : Theory) (p : KorePattern) (acc : (List KorePattern))
inductive kayo_unnamed_callsOut where
  | ret_unnamed_calls : (List KorePattern) → kayo_unnamed_callsOut
abbrev __kayo_req_unnamed_calls {ε : Type} (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_unnamed_callsIn kayo_unnamed_callsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_unnamed_calls th p acc)) fun
    | .ret_unnamed_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unnamed_calls (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_unnamed_callsIn kayo_unnamed_callsOut Empty (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (if (KayoSet.contains (th).funcs f) then (pure (acc ++ [p])) else (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun a x => ((__kayo_req_unnamed_calls th x a))) __k_fi_1)) | _ => (pure acc))
def kayo_unnamed_calls_body : kayo_unnamed_callsIn → KayoBody kayo_unnamed_callsIn kayo_unnamed_callsOut Empty kayo_unnamed_callsOut
  | .call_unnamed_calls th p acc => do let v ← __kayo_body_unnamed_calls th p acc; pure (.ret_unnamed_calls v)
def kayo_unnamed_calls_step (r : kayo_unnamed_callsIn → Outcome kayo_unnamed_callsOut) (s : kayo_unnamed_callsIn) := (kayo_unnamed_calls_body s).run r
theorem kayo_unnamed_calls_fuel_mono : FuelMono (runFuel kayo_unnamed_calls_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unnamed_calls_body)
def __kayo_fn_unnamed_calls_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_unnamed_calls_step fuel (.call_unnamed_calls th p acc) with
  | .ret_unnamed_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unnamed_calls := @__kayo_fn_unnamed_calls_fuel
def __kayo_fn_unnamed_calls (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_unnamed_calls_fuel defaultFuel th p acc
end
def __kayo_fn_twice_unnamed (th : Theory) (t : KorePattern) : Outcome Bool :=
  ((do let __k_sc_6 ← (do let __k_fl_0 ← (pure ((th).syms).entries); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let f := __k_p1_4; (if acc then pure true else (pure (KayoSet.contains ((th).ovl).fn_heads f)))))))) __k_fi_1); if __k_sc_6 then (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_unnamed_calls th t ([] : List KorePattern))); (let xs := __k_lv_7; (do let __k_fl_8 ← (pure xs); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun acc x => (if acc then pure true else (do let __k_cmp_14 ← (do let __k_l_13 ← (do let __k_fl_10 ← (pure xs); let __k_fi_11 ← (pure ([] : List KorePattern)); __k_fl_10.foldlM (fun __fold_acc_0 __fold_el_1 => (let y := __fold_el_1; (if (y == x) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_11); pure (UInt64.ofNat (__k_l_13).length)); pure (decide (__k_cmp_14 > (1 : UInt64)))))) __k_fi_9))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cn_splittable (th : Theory) (r : Rule) (t : KorePattern) : Outcome Bool :=
  ((let l := (__kayo_fn_cn_rule_lhs r); (do let __k_sc_13 ← (do let __k_sc_11 ← (do let __k_sc_10 ← (do let __k_sc_6 ← (do let __k_sc_4 ← (do let __k_sc_2 ← (if (__kayo_fn_cn_plain_rule r) then (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_has_fresh t)); pure (!__k_nb_1)) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_split_unread th l t)); pure (!__k_nb_3)) else pure false); if __k_sc_4 then (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_twice_unnamed th t)); pure (!__k_nb_5)) else pure false); if __k_sc_6 then (do let __k_sc_8 ← (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_has_vars l)); pure (!__k_nb_7)); if __k_sc_8 then pure true else (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_has_vars (__kayo_fn_cn_rule_rhs r))); pure (!__k_nb_9))) else pure false); if __k_sc_10 then (KayoBody.lift (__kayo_fn_cn_one_value th t)) else pure false); if __k_sc_11 then (do let __k_nb_12 ← (KayoBody.lift (__kayo_fn_cn_hooked_in th l)); pure (!__k_nb_12)) else pure false); if __k_sc_13 then (do let __k_nb_14 ← (KayoBody.lift (__kayo_fn_cn_coll_in th t)); pure (!__k_nb_14)) else pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cn_verdict (th : Theory) (wide : Theory) (s : KoreSort) (t : KorePattern) (ps : (List KorePattern)) (ns : (List KorePattern)) (r : Rule) : Outcome CnVerdict :=
  ((let l := (__kayo_fn_cn_rule_lhs r); (do let __k_if_2 ← (if (__kayo_fn_cn_plain_rule r) then (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_cn_meet s l t)); pure (__kayo_fn_has_pat ps __k_arg_1)) else pure false); if __k_if_2 then (pure CnVerdict.Taken) else (do let __k_if_10 ← (if (__kayo_fn_cn_plain_rule r) then (do let __k_sc_7 ← (do let __k_fl_3 ← (pure ns); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc n => (if acc then pure true else (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_cn_bound s n)); let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_cn_bound s l)); pure (__k_cmp_5 == __k_cmp_6)))) __k_fi_4); if __k_sc_7 then pure true else (do let __k_arg_9 ← (do let __k_ca_8 ← (KayoBody.lift (__kayo_fn_cn_meet s l t)); pure (KorePattern.Not s __k_ca_8)); pure (__kayo_fn_has_pat ps __k_arg_9))) else pure false); if __k_if_10 then (pure CnVerdict.Cut) else (do let __k_if_11 ← (if (th).jw_on then (KayoBody.lift (__kayo_fn_meets_standing th l t)) else pure false); if __k_if_11 then (pure CnVerdict.Bail) else (do let __k_scrut_12 ← (KayoBody.lift (__kayo_fn_match_all th (__kayo_fn_empty_env ) l t)); (match __k_scrut_12 with | (Matches.Unsure ) => (pure CnVerdict.Bail) | (Matches.Envs []) => (pure CnVerdict.Cut) | (Matches.Maybe ) => (do let __k_scrut_15 ← (do let __k_t1_13 ← (KayoBody.lift (__kayo_fn_cn_left_apart th false l t)); let __k_t2_14 ← (KayoBody.lift (__kayo_fn_cn_left_apart wide true l t)); pure (__k_t1_13, __k_t2_14)); (match __k_scrut_15 with | ((Option.some true), _) => (pure CnVerdict.Cut) | ((Option.some false), (Option.some false)) => (do let __k_if_16 ← (KayoBody.lift (__kayo_fn_cn_splittable th r t)); if __k_if_16 then (do let __k_scrut_18 ← (do let __k_arg_17 ← (KayoBody.lift (__kayo_fn_cn_meet s l t)); KayoBody.lift (__kayo_fn_entailed th __k_arg_17)); (match __k_scrut_18 with | (Option.some true) => (pure CnVerdict.Taken) | (Option.some false) => (pure CnVerdict.Cut) | Option.none => (pure CnVerdict.Unknown))) else (pure CnVerdict.Bail)) | _ => (pure CnVerdict.Bail))) | (Matches.Envs [env]) => (if (ps == ([] : List KorePattern)) then (pure CnVerdict.Fires) else (do let __k_scrut_19 ← (KayoBody.lift (__kayo_fn_cn_req_pred r env)); (match __k_scrut_19 with | (Option.some raw) => (do let __k_lv_20 ← (KayoBody.lift (__kayo_fn_cn_canon_pred th raw)); (let q := __k_lv_20; (if (__kayo_fn_has_pat ps q) then (do let __k_ca_21 ← (KayoBody.lift (__kayo_fn_instantiate env (__kayo_fn_cn_rule_rhs r))); pure (CnVerdict.Held __k_ca_21)) else (if (__kayo_fn_has_pat ps (KorePattern.Not s q)) then (pure CnVerdict.Cut) else (pure CnVerdict.Fires))))) | Option.none => (pure CnVerdict.Fires)))) | (Matches.Envs _) => (pure CnVerdict.Fires))))))) : KayoBody Unit Unit Empty CnVerdict).run (fun _ => .timeout)
def __kayo_fn_cn_visit (th : Theory) (thin : Theory) (wide : Theory) (c : CnState) : Outcome CnVisit :=
  ((match c with | (CnState.At t ps ns) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_cn_state_sort th t)); (match __k_scrut_0 with | Option.none => (KayoBody.lift (__kayo_fn_cn_plain_visit th t ps ns)) | (Option.some s) => (do let __k_lv_6 ← (do let __k_fl_1 ← (pure (th).rules); let __k_fi_2 ← (pure ([] : List (Rule × CnVerdict))); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let r := __fold_el_1; (do let __k_e_5 ← (do let __k_t2_4 ← (KayoBody.lift (__kayo_fn_cn_verdict thin wide s t ps ns r)); pure (r, __k_t2_4)); pure (__fold_acc_0 ++ [__k_e_5])))) __k_fi_2); (let vs := __k_lv_6; (do let __k_if_13 ← (do let __k_fl_7 ← (pure vs); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_10 ← (pure __fold_elem); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let v := __k_p2_12; (if acc then pure true else (pure (v == CnVerdict.Bail)))))))) __k_fi_8); if __k_if_13 then (pure CnVisit.Stop) else (do let __k_if_20 ← (do let __k_fl_14 ← (pure vs); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_17 ← (pure __fold_elem); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let v := __k_p2_19; (if acc then pure true else (pure (__kayo_fn_cn_detailed v)))))))) __k_fi_15); if __k_if_20 then (KayoBody.lift (__kayo_fn_cn_split_visit th s t ps ns vs)) else (do let __k_lv_27 ← (do let __k_fl_21 ← (pure vs); let __k_fi_22 ← (pure ([] : List Rule)); __k_fl_21.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_23 ← (pure __fold_el_3); (let __k_p1_25 := (__k_lv_23).1; let __k_p2_26 := (__k_lv_23).2; (let r := __k_p1_25; (let v := __k_p2_26; (do let __k_scrut_24 ← (if (v == CnVerdict.Fires) then (pure (Option.some r)) else (pure Option.none)); (match __k_scrut_24 with | (Option.some __fm_val_4) => (pure (__fold_acc_2 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_2)))))))) __k_fi_22); (let live := __k_lv_27; (do let __k_lv_43 ← (do let __k_if_28 ← (if (ps == ([] : List KorePattern)) then (pure (ns == ([] : List KorePattern))) else pure false); if __k_if_28 then (KayoBody.lift (__kayo_fn_cn_plain_visit th t ps ns)) else (do let __k_scrut_29 ← (KayoBody.lift (__kayo_fn_step ({ th with rules := live } : Theory) MAX_FUEL t)); (match __k_scrut_29 with | ((StepOut.Halt _), _) => (pure CnVisit.Stop) | ((StepOut.Final ), _) => (do let __k_ca_41 ← (do let __k_arg_30 ← (KayoBody.lift (__kayo_fn_respell_floats th t)); let __k_arg_35 ← (do let __k_fl_31 ← (pure ps); let __k_fi_32 ← (pure ([] : List KorePattern)); __k_fl_31.foldlM (fun __fold_acc_5 __fold_el_6 => (let p := __fold_el_6; (do let __k_e_34 ← (KayoBody.lift (__kayo_fn_respell_floats th p)); pure (__fold_acc_5 ++ [__k_e_34])))) __k_fi_32); let __k_arg_40 ← (do let __k_fl_36 ← (pure ns); let __k_fi_37 ← (pure ([] : List KorePattern)); __k_fl_36.foldlM (fun __fold_acc_7 __fold_el_8 => (let l := __fold_el_8; (do let __k_e_39 ← (KayoBody.lift (__kayo_fn_respell_floats th l)); pure (__fold_acc_7 ++ [__k_e_39])))) __k_fi_37); KayoBody.lift (__kayo_fn_cn_final_of s __k_arg_30 __k_arg_35 __k_arg_40)); pure (CnVisit.Final __k_ca_41)) | ((StepOut.Succ xs), _) => (do let __k_ca_42 ← (KayoBody.lift (__kayo_fn_cn_successors th xs ps ns s t)); pure (CnVisit.Next __k_ca_42 false))))); (let quick := __k_lv_43; (match quick with | (CnVisit.Stop ) => (KayoBody.lift (__kayo_fn_cn_split_visit th s t ps ns vs)) | other => (pure other))))))))))))) : KayoBody Unit Unit Empty CnVisit).run (fun _ => .timeout)
@[expose] section
inductive kayo_cn_walkIn where
  | call_cn_walk (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int)
inductive kayo_cn_walkOut where
  | ret_cn_walk : CnWalk → kayo_cn_walkOut
abbrev __kayo_req_cn_walk {ε : Type} (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int) : KayoBody kayo_cn_walkIn kayo_cn_walkOut ε CnWalk :=
  KayoBody.bind (KayoBody.request (.call_cn_walk th thin wide queue seen terms finals split budget)) fun
    | .ret_cn_walk v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cn_walk (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int) : KayoBody kayo_cn_walkIn kayo_cn_walkOut Empty CnWalk :=
  (match queue with | [] => (pure (CnWalk.Walked terms finals split)) | (c :: rest) => (if (decide (budget <= (0 : Int))) then (pure CnWalk.Halted) else (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_cn_visit th thin wide c)); (match __k_scrut_0 with | (CnVisit.Stop ) => (pure CnWalk.Halted) | (CnVisit.Final p) => (match c with | (CnState.At t _ _) => (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_holds_unwritten th t)); if __k_if_1 then (pure CnWalk.Halted) else (do let __k_arg_5 ← (do let __k_if_4 ← (do let __k_fl_2 ← (pure finals); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc q => (if acc then pure true else (pure (q == p)))) __k_fi_3); if __k_if_4 then (pure finals) else (pure (finals ++ [p]))); let __k_arg_6 ← (KayoLift.kLift (KayoInt.kSub budget (1 : Int))); (__kayo_req_cn_walk th thin wide rest seen (terms ++ [t]) __k_arg_5 split __k_arg_6)))) | (CnVisit.Next xs here) => (do let __k_if_9 ← (do let __k_fl_7 ← (pure xs); let __k_fi_8 ← (KayoBody.lift (__kayo_fn_cn_held_state th c)); __k_fl_7.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_cn_held_state th x)))) __k_fi_8); if __k_if_9 then (pure CnWalk.Halted) else (do let __k_lv_17 ← (do let __k_fl_10 ← (pure xs); let __k_fi_11 ← (pure (([] : List CnState), seen)); __k_fl_10.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_12 ← (pure __fold_acc); (let __k_p1_15 := (__k_lv_12).1; let __k_p2_16 := (__k_lv_12).2; (let acc := __k_p1_15; (let sn := __k_p2_16; (let x := __fold_elem; (do let __k_lv_14 ← (KayoBody.lift (__kayo_fn_cn_state_key x)); (let key := __k_lv_14; (if (KayoSet.contains sn key) then (pure (acc, sn)) else (pure ((acc ++ [x]), (KayoSet.insert sn key)))))))))))) __k_fi_11); (let __k_p1_20 := (__k_lv_17).1; let __k_p2_21 := (__k_lv_17).2; (let fresh := __k_p1_20; (let seen2 := __k_p2_21; (do let __k_arg_18 ← (if split then pure true else (pure here)); let __k_arg_19 ← (KayoLift.kLift (KayoInt.kSub budget (1 : Int))); (__kayo_req_cn_walk th thin wide (rest ++ fresh) seen2 terms finals __k_arg_18 __k_arg_19)))))))))))
def kayo_cn_walk_body : kayo_cn_walkIn → KayoBody kayo_cn_walkIn kayo_cn_walkOut Empty kayo_cn_walkOut
  | .call_cn_walk th thin wide queue seen terms finals split budget => do let v ← __kayo_body_cn_walk th thin wide queue seen terms finals split budget; pure (.ret_cn_walk v)
def kayo_cn_walk_step (r : kayo_cn_walkIn → Outcome kayo_cn_walkOut) (s : kayo_cn_walkIn) := (kayo_cn_walk_body s).run r
theorem kayo_cn_walk_fuel_mono : FuelMono (runFuel kayo_cn_walk_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cn_walk_body)
def __kayo_fn_cn_walk_fuel (fuel : Nat) (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int) : Outcome CnWalk := do
  match ← runFuel kayo_cn_walk_step fuel (.call_cn_walk th thin wide queue seen terms finals split budget) with
  | .ret_cn_walk v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cn_walk := @__kayo_fn_cn_walk_fuel
def __kayo_fn_cn_walk (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int) : Outcome CnWalk := __kayo_fn_cn_walk_fuel defaultFuel th thin wide queue seen terms finals split budget
end
def __kayo_fn_cn_conditioned (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL start)); (match __k_scrut_0 with | ((Ev.Stop _), _) => (pure e) | ((Ev.Val s0), _) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_cn_walk th (__kayo_fn_cn_thin th) (__kayo_fn_cn_tight (__kayo_fn_cn_thin th)) [(CnState.At s0 ([] : List KorePattern) ([] : List KorePattern))] (KayoSet.empty : KayoSet String) ([] : List KorePattern) ([] : List KorePattern) false MAX_STATES)); (match __k_scrut_1 with | (CnWalk.Halted ) => (pure e) | (CnWalk.Walked terms finals _) => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_finals_end th terms)); (match __k_scrut_2 with | (KoreEnd.Finals _) => (do let __k_if_5 ← (do let __k_fl_3 ← (pure finals); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc f => (if acc then pure true else (KayoBody.lift (__kayo_fn_has_fresh f)))) __k_fi_4); if __k_if_5 then (pure e) else (do let __k_ca_10 ← (do let __k_fl_6 ← (pure finals); let __k_fi_7 ← (pure ([] : List KorePattern)); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_9 ← (KayoBody.lift (__kayo_fn_canon th f)); pure (__fold_acc_0 ++ [__k_e_9])))) __k_fi_7); pure (KoreEnd.Finals __k_ca_10))) | other => (pure other))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_cn_unit_unread (th : Theory) (s : KoreSentence) : Bool :=
  Id.run ((match s with | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (do let __k_sc_0 ← (if (KayoSet.contains (th).law_heads f) then (pure (__kayo_fn_has_unit attrs)) else pure false); if __k_sc_0 then (pure (!(KayoMap.contains (th).units f))) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_bound_by_law (th : Theory) : Bool :=
  Id.run ((do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_0 ← (if (th).explicit then (pure (th).law_bound) else pure false); if __k_sc_0 then pure true else (do let __k_fl_1 ← (pure (th).sentences); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc s => (if acc then pure true else (pure (__kayo_fn_cn_unit_unread th s)))) __k_fi_2)); if __k_sc_3 then pure true else (pure (th).shape_clash)); if __k_sc_4 then pure true else (do let __k_fl_5 ← (pure ((th).eqns).entries); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_8 ← (pure __fold_elem); (let __k_p1_10 := (__k_lv_8).1; let __k_p2_11 := (__k_lv_8).2; (let f := __k_p1_10; (if acc then pure true else (do let __k_nb_9 ← (if (KayoSet.contains (th).funcs f) then pure true else (pure (KayoSet.contains ((th).ovl).fn_heads f))); pure (!__k_nb_9)))))))) __k_fi_6)) : Id Bool)
def __kayo_fn_cn_weighs (th : Theory) (ticket : String) : Outcome Bool :=
  ((do let __k_sc_0 ← (if (ticket == "undecided-condition") then pure true else (if (ticket == UNDECIDED_MATCH) then (if (th).weighed then pure true else (pure (!(__kayo_fn_bound_by_law th)))) else pure false)); if __k_sc_0 then pure true else (do let __k_sc_1 ← (if (ticket == EQUATED_CTOR) then (pure ((th).stop == Option.none)) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_cn_facts_reach th)) else pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cn_refined (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((match e with | (KoreEnd.Unsupported ticket) => (do let __k_if_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_cn_weighs th ticket)); if __k_sc_0 then (KayoBody.lift (__kayo_fn_cn_walkable th start)) else pure false); if __k_if_1 then (KayoBody.lift (__kayo_fn_cn_conditioned th start e)) else (pure e)) | _ => (pure e)) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_cd_value (th : Theory) (start : KorePattern) : Outcome KoreEnd :=
  ((do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_evaluate th start)); KayoBody.lift (__kayo_fn_cn_refined th start __k_arg_0)) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_cd_bears_beside (th : Theory) (start : KorePattern) (needed : (List (String × (String × String)))) (p : (String × (String × String))) : Outcome Bool :=
  ((do let __k_lv_0 ← (pure p); (let __k_p1_38 := (__k_lv_0).1; let __k_p2_39 := (__k_lv_0).2; (let k := __k_p1_38; (let __k_p1_40 := (__k_p2_39).1; let __k_p2_41 := (__k_p2_39).2; (do let __k_sc_11 ← (do let __k_sc_1 ← (if (k == "injective-attribute-meaning") then (pure ((th).inj_marks != ([] : List String))) else pure false); if __k_sc_1 then (do let __k_nb_10 ← (do let __k_fl_2 ← (pure needed); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let q := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (if acc then pure true else (pure (q == k))))))))) __k_fi_3); pure (!__k_nb_10)) else pure false); if __k_sc_11 then (do let __k_fl_12 ← (pure needed); let __k_fi_13 ← (pure false); __k_fl_12.foldlM (fun acc q => (if acc then pure true else (do let __k_lv_14 ← (pure q); (let __k_p1_34 := (__k_lv_14).1; let __k_p2_35 := (__k_lv_14).2; (let name := __k_p1_34; (let __k_p1_36 := (__k_p2_35).1; let __k_p2_37 := (__k_p2_35).2; (do let __k_lv_22 ← (do let __k_fl_15 ← (pure needed); let __k_fi_16 ← (pure ([] : List (String × (String × String)))); __k_fl_15.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_17 ← (pure __fold_el_1); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let n := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (if (n != name) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0))))))) __k_fi_16); (let others := __k_lv_22; (do let __k_fl_23 ← (KayoLift.kLift (__kayo_fn_cd_choices q)); let __k_fi_24 ← (pure false); __k_fl_23.foldlM (fun found choice => (if found then pure true else (do let __k_lv_29 ← (do let __k_fl_25 ← (KayoLift.kLift (__kayo_fn_cd_choices p)); let __k_fi_26 ← (pure ([] : List KoreEnd)); __k_fl_25.foldlM (fun __fold_acc_2 __fold_el_3 => (let r := __fold_el_3; (do let __k_e_28 ← (KayoBody.lift (__kayo_fn_cd_value (__kayo_fn_cd_marked_with th (others ++ [choice, r])) start)); pure (__fold_acc_2 ++ [__k_e_28])))) __k_fi_26); (let ends := __k_lv_29; (do let __k_fl_30 ← (pure ends); let __k_fi_31 ← (pure false); __k_fl_30.foldlM (fun b x => (if b then pure true else (if (__kayo_fn_cd_settled x) then (do let __k_fl_32 ← (pure ends); let __k_fi_33 ← (pure false); __k_fl_32.foldlM (fun m y => (if m then pure true else (if (__kayo_fn_cd_settled y) then (pure (x != y)) else pure false))) __k_fi_33) else pure false))) __k_fi_31))))) __k_fi_24))))))))) __k_fi_13) else pure false))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_reaches (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (ps : (List (String × (String × String)))) : Outcome Bool :=
  ((do let __k_lv_0 ← (pure target); (let __k_p1_3 := (__k_lv_0).1; let __k_p2_4 := (__k_lv_0).2; (let plain := __k_p1_3; (let «end» := __k_p2_4; (let run := (__kayo_fn_cd_with th ps); (do let __k_cmp_2 ← (if plain then (KayoBody.lift (__kayo_fn_evaluate run start)) else (KayoBody.lift (__kayo_fn_cd_value run start))); pure («end» == __k_cmp_2))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_cd_narrowedIn where
  | call_cd_narrowed (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String))))
inductive kayo_cd_narrowedOut where
  | ret_cd_narrowed : (List (String × (String × String))) → kayo_cd_narrowedOut
abbrev __kayo_req_cd_narrowed {ε : Type} (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String)))) : KayoBody kayo_cd_narrowedIn kayo_cd_narrowedOut ε (List (String × (String × String))) :=
  KayoBody.bind (KayoBody.request (.call_cd_narrowed th start target base cands)) fun
    | .ret_cd_narrowed v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cd_narrowed (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String)))) : KayoBody kayo_cd_narrowedIn kayo_cd_narrowedOut Empty (List (String × (String × String))) :=
  (let n := (Int.ofNat (UInt64.ofNat (cands).length).toNat); (if (decide (n <= (1 : Int))) then (pure cands) else (do let __k_lv_3 ← (do let __k_n_2 ← (do let __k_iv_1 ← (KayoLift.kLift (KayoInt.kDiv n (2 : Int))); pure (UInt64.ofInt __k_iv_1)); pure (kayoListTake cands __k_n_2)); (let lo := __k_lv_3; (do let __k_lv_6 ← (do let __k_n_5 ← (do let __k_iv_4 ← (KayoLift.kLift (KayoInt.kDiv n (2 : Int))); pure (UInt64.ofInt __k_iv_4)); pure (kayoListDrop cands __k_n_5)); (let hi := __k_lv_6; (do let __k_if_7 ← (KayoBody.lift (__kayo_fn_cd_reaches th start target (base ++ lo))); if __k_if_7 then ((__kayo_req_cd_narrowed th start target base lo)) else (do let __k_if_8 ← (KayoBody.lift (__kayo_fn_cd_reaches th start target (base ++ hi))); if __k_if_8 then ((__kayo_req_cd_narrowed th start target base hi)) else (do let __k_lv_9 ← ((__kayo_req_cd_narrowed th start target (base ++ hi) lo)); (let from_left := __k_lv_9; (do let __k_b_10 ← ((__kayo_req_cd_narrowed th start target (base ++ from_left) hi)); pure (from_left ++ __k_b_10))))))))))))
def kayo_cd_narrowed_body : kayo_cd_narrowedIn → KayoBody kayo_cd_narrowedIn kayo_cd_narrowedOut Empty kayo_cd_narrowedOut
  | .call_cd_narrowed th start target base cands => do let v ← __kayo_body_cd_narrowed th start target base cands; pure (.ret_cd_narrowed v)
def kayo_cd_narrowed_step (r : kayo_cd_narrowedIn → Outcome kayo_cd_narrowedOut) (s : kayo_cd_narrowedIn) := (kayo_cd_narrowed_body s).run r
theorem kayo_cd_narrowed_fuel_mono : FuelMono (runFuel kayo_cd_narrowed_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cd_narrowed_body)
def __kayo_fn_cd_narrowed_fuel (fuel : Nat) (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String)))) : Outcome (List (String × (String × String))) := do
  match ← runFuel kayo_cd_narrowed_step fuel (.call_cd_narrowed th start target base cands) with
  | .ret_cd_narrowed v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cd_narrowed := @__kayo_fn_cd_narrowed_fuel
def __kayo_fn_cd_narrowed (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (base : (List (String × (String × String)))) (cands : (List (String × (String × String)))) : Outcome (List (String × (String × String))) := __kayo_fn_cd_narrowed_fuel defaultFuel th start target base cands
end
def __kayo_fn_cd_needed (th : Theory) (start : KorePattern) (target : (Bool × KoreEnd)) (cands : (List (String × (String × String)))) : Outcome (List (String × (String × String))) :=
  ((do let __k_if_0 ← (KayoBody.lift (__kayo_fn_cd_reaches th start target ([] : List (String × (String × String))))); if __k_if_0 then (pure ([] : List (String × (String × String)))) else (KayoBody.lift (__kayo_fn_cd_narrowed th start target ([] : List (String × (String × String))) cands))) : KayoBody Unit Unit Empty (List (String × (String × String)))).run (fun _ => .timeout)
def __kayo_fn_cd_open_ticket (t : String) : Bool :=
  Id.run ((do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (kayoStrStartsWith t "hook:") then pure true else (pure (kayoStrStartsWith t "reading:"))); if __k_sc_0 then pure true else (pure (t == "hook-claimed-value"))); if __k_sc_1 then pure true else (pure (t == "equation-overlap"))); if __k_sc_2 then pure true else (pure (t == "range-match"))); if __k_sc_3 then pure true else (pure (t == "coll-match"))); if __k_sc_4 then pure true else (pure (t == "float-match"))); if __k_sc_5 then pure true else (pure (t == "overload-uncovered"))); if __k_sc_6 then pure true else (pure (t == "coll-key"))); if __k_sc_7 then pure true else (pure (t == UNDECIDED_MATCH))); if __k_sc_8 then pure true else (pure (t == EQUATED_CTOR))); if __k_sc_9 then pure true else (pure (t == "undecided-condition"))) : Id Bool)
def __kayo_fn_cd_open_candidate (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome Bool :=
  ((do let __k_sc_4 ← (do let __k_sc_0 ← (if (th).explicit then (pure ((th).stop == Option.none)) else pure false); if __k_sc_0 then (do let __k_sc_2 ← (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_has_vars start)); pure (!__k_nb_1)); if __k_sc_2 then pure true else (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_open_start th start)); if __k_sc_3 then (KayoBody.lift (__kayo_fn_cn_unbounded th start)) else pure false)) else pure false); if __k_sc_4 then (match e with | (KoreEnd.Unsupported t) => (if (__kayo_fn_cd_open_ticket t) then (do let __k_nb_5 ← (if (kayoStrStartsWith t "hook:FLOAT.") then (pure (__kayo_fn_reading_is th "rule-blocks-with-undefined-result" "undefined-rhs-does-not-block")) else pure false); pure (!__k_nb_5)) else pure false) | _ => (pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_witness (th : Theory) (start : KorePattern) (target : KoreEnd) (ps : (List (String × (String × String)))) : Outcome Bool :=
  ((let alt := (__kayo_fn_cd_with th ps); (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_cd_value alt start)); (match __k_scrut_1 with | (KoreEnd.NoModel xs) => (pure ((KoreEnd.NoModel xs) != target)) | (KoreEnd.Finals fs) => (if ((KoreEnd.Finals fs) != target) then (do let __k_nb_4 ← (do let __k_fl_2 ← (pure fs); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc f => (if acc then pure true else (KayoBody.lift (__kayo_fn_stuck_function alt f)))) __k_fi_3); pure (!__k_nb_4)) else pure false) | _ => (pure false)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_parts (th : Theory) (start : KorePattern) (target : KoreEnd) (needed : (List (String × (String × String)))) (p : (String × (String × String))) : Outcome Bool :=
  ((do let __k_lv_0 ← (pure p); (let __k_p1_12 := (__k_lv_0).1; let __k_p2_13 := (__k_lv_0).2; (let k := __k_p1_12; (let __k_p1_14 := (__k_p2_13).1; let __k_p2_15 := (__k_p2_13).2; (let id := __k_p1_14; (let d := __k_p2_15; (do let __k_lv_8 ← (do let __k_fl_1 ← (pure needed); let __k_fi_2 ← (pure ([] : List (String × (String × String)))); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let q := __k_p1_4; (let __k_p1_6 := (__k_p2_5).1; let __k_p2_7 := (__k_p2_5).2; (if (q != k) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0))))))) __k_fi_2); (let others := __k_lv_8; (let __k_scrut_9 := (__kayo_fn_find_param k); (match __k_scrut_9 with | (Option.some (KoreParam.Param _ _ _ vals _)) => (do let __k_fl_10 ← (pure vals); let __k_fi_11 ← (pure false); __k_fl_10.foldlM (fun acc v => (if acc then pure true else (if (v != d) then (KayoBody.lift (__kayo_fn_cd_witness th start target (others ++ [(k, (id, v))]))) else pure false))) __k_fi_11) | Option.none => (pure false))))))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_open_points (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_if_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_cd_open_candidate th start e)); pure (!__k_nb_0)); if __k_if_1 then (pure e) else (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_cd_unread th)); (let unread := __k_lv_2; (if (unread == ([] : List (String × (String × String)))) then (pure e) else (let run := (__kayo_fn_cd_with th unread); (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_evaluate run start)); (let plain := __k_lv_4; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_cn_refined run start plain)); (let target := __k_lv_5; (do let __k_if_6 ← (if (!(__kayo_fn_cd_settled target)) then pure true else (pure (target == e))); if __k_if_6 then (pure e) else (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_cd_needed th start ((plain == target), target) unread)); (let needed := __k_lv_7; (do let __k_if_10 ← (do let __k_fl_8 ← (pure needed); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_cd_parts th start target needed p)))) __k_fi_9); if __k_if_10 then (do let __k_ca_24 ← (do let __k_fl_11 ← (do let __k_b_17 ← (do let __k_fl_13 ← (pure unread); let __k_fi_14 ← (pure ([] : List (String × (String × String)))); __k_fl_13.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_if_16 ← (KayoBody.lift (__kayo_fn_cd_bears_beside th start needed p)); if __k_if_16 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_14); pure (needed ++ __k_b_17)); let __k_fi_12 ← (pure ([] : List String)); __k_fl_11.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_19 ← (pure __fold_elem); (let __k_p1_20 := (__k_lv_19).1; let __k_p2_21 := (__k_lv_19).2; (let __k_p1_22 := (__k_p2_21).1; let __k_p2_23 := (__k_p2_21).2; (let id := __k_p1_22; (KayoBody.lift (__kayo_fn_insert_sorted_uniq id acc)))))))) __k_fi_12); pure (KoreEnd.Open __k_ca_24)) else (pure e)))))))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_cd_bounds_steps (th : Theory) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Not _ (KorePattern.Next _ _)) _) => (pure true) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_cd_confined (th : Theory) (start : KorePattern) : Outcome Bool :=
  ((do let __k_lv_8 ← (do let __k_fl_0 ← (pure ((th).syms).entries); let __k_fi_1 ← (pure ([] : List (List KoreSort))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_2 ← (pure __fold_el_1); (let __k_p1_6 := (__k_lv_2).1; let __k_p2_7 := (__k_lv_2).2; (let f := __k_p1_6; (let info := __k_p2_7; (do let __k_scrut_5 ← (match info with | (SymInfo.Sym _ args r) => (do let __k_if_4 ← (if (KayoSet.contains (th).ctors f) then (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_result_in (th).syms start)); pure ((Option.some r) == __k_cmp_3)) else pure false); if __k_if_4 then (pure (Option.some args)) else (pure Option.none))); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0)))))))) __k_fi_1); (let gens := __k_lv_8; (do let __k_sc_9 ← (if (__kayo_fn_reading_is th "constructor-attribute-meaning" "constructors-unless-equated") then (pure (gens != ([] : List (List KoreSort)))) else pure false); if __k_sc_9 then (do let __k_fl_10 ← (pure gens); let __k_fi_11 ← (pure true); __k_fl_10.foldlM (fun acc args => (if acc then (pure (args == ([] : List KoreSort))) else pure false)) __k_fi_11) else pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_no_ensures (r : Rule) : Bool :=
  (match r with | (Rule.Rule _ _ _ _ [] _) => true | _ => false)
def __kayo_fn_cd_unbounded (th : Theory) (p : KorePattern) : Bool :=
  Id.run ((match p with | (KorePattern.App (KoreApp.App f [] ps)) => (if ((KayoMap.get (th).uncounted f) != Option.none) then (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_sc_5 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (n == f) then (pure (!(__kayo_fn_bare attrs "functional"))) else pure false); if __k_sc_2 then (pure (!(__kayo_fn_bare attrs "total"))) else pure false); if __k_sc_3 then (do let __k_sc_4 ← (if (__kayo_fn_bare attrs "anywhere") then pure true else (pure (__kayo_fn_bare attrs "alias'Kywd'"))); if __k_sc_4 then pure true else (pure (__kayo_fn_bare attrs "macro"))) else pure false); if __k_sc_5 then (if ((__kayo_fn_reading th "injective-attribute-meaning") != Option.none) then pure true else (pure (!(__kayo_fn_bare attrs "injective")))) else pure false) | _ => (pure false)))) __k_fi_1) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_cd_int (raw : String) : Outcome (Option Int) :=
  ((do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_int_literal __k_arg_0)) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_cd_sort_hook (th : Theory) (s : KoreSort) : (Option String) :=
  Id.run ((match s with | (KoreSort.App n _) => (if (KayoSet.contains ((th).words).families n) then (pure (Option.some "MINT.MInt")) else (pure (KayoMap.get (th).sort_hooks n))) | _ => (pure Option.none)) : Id (Option String))
def __kayo_fn_cd_held_literal (th : Theory) (s : KoreSort) (t : String) : Outcome Bool :=
  ((let __k_scrut_0 := (__kayo_fn_cd_sort_hook th s); (match __k_scrut_0 with | (Option.some h) => (if (h == "INT.Int") then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_cd_int t)); pure (__k_cmp_1 == Option.none)) else (if (h == "BOOL.Bool") then (do let __k_cmp_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_lit_body t)); pure (__kayo_fn_bool_literal __k_arg_2)); pure (__k_cmp_3 == Option.none)) else (if (h == "FLOAT.Float") then (do let __k_nb_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_lit_body t)); KayoBody.lift (__kayo_fn_float_literal __k_arg_4)); pure (!__k_nb_5)) else (pure (h == "MINT.MInt"))))) | Option.none => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_cd_undecidedIn where
  | call_cd_undecided (th : Theory) (p : KorePattern)
inductive kayo_cd_undecidedOut where
  | ret_cd_undecided : Bool → kayo_cd_undecidedOut
abbrev __kayo_req_cd_undecided {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_cd_undecidedIn kayo_cd_undecidedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_cd_undecided th p)) fun
    | .ret_cd_undecided v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cd_undecided (th : Theory) (p : KorePattern) : KayoBody kayo_cd_undecidedIn kayo_cd_undecidedOut Empty Bool :=
  (do let __k_lv_3 ← (match p with | (KorePattern.Dv s t) => (KayoBody.lift (__kayo_fn_cd_held_literal th s t)) | (KorePattern.App (KoreApp.App f fs _)) => (do let __k_sc_1 ← (if (f == "inj") then (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); pure (!__k_nb_0)) else pure false); if __k_sc_1 then pure true else (let __k_scrut_2 := (KayoMap.get (th).hooks f); (match __k_scrut_2 with | (Option.some h) => (pure (!(__kayo_fn_is_coll_ctor h))) | Option.none => (pure false)))) | _ => (pure false)); (let here := __k_lv_3; (if here then pure true else (do let __k_fl_4 ← (pure (__kayo_fn_direct_children p)); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_cd_undecided th x)))) __k_fi_5))))
def kayo_cd_undecided_body : kayo_cd_undecidedIn → KayoBody kayo_cd_undecidedIn kayo_cd_undecidedOut Empty kayo_cd_undecidedOut
  | .call_cd_undecided th p => do let v ← __kayo_body_cd_undecided th p; pure (.ret_cd_undecided v)
def kayo_cd_undecided_step (r : kayo_cd_undecidedIn → Outcome kayo_cd_undecidedOut) (s : kayo_cd_undecidedIn) := (kayo_cd_undecided_body s).run r
theorem kayo_cd_undecided_fuel_mono : FuelMono (runFuel kayo_cd_undecided_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cd_undecided_body)
def __kayo_fn_cd_undecided_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_cd_undecided_step fuel (.call_cd_undecided th p) with
  | .ret_cd_undecided v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cd_undecided := @__kayo_fn_cd_undecided_fuel
def __kayo_fn_cd_undecided (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_cd_undecided_fuel defaultFuel th p
end
def __kayo_fn_cd_branch_sorts (th : Theory) (input : KoreSort) (flag : Bool) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ((th).sort_hooks).entries); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let n := __k_p1_7; (let h := __k_p2_8; (if acc then (do let __k_sc_6 ← (do let __k_sc_4 ← (if (h == "INT.Int") then (pure ((KoreSort.App n ([] : List KoreSort)) != input)) else pure false); if __k_sc_4 then pure true else (do let __k_sc_5 ← (if (h == "BOOL.Bool") then (pure flag) else pure false); if __k_sc_5 then (pure ((KoreSort.App n ([] : List KoreSort)) == input)) else pure false)); if __k_sc_6 then pure true else (if (h == "MINT.MInt") then (pure (!flag)) else pure false)) else pure false))))))) __k_fi_1) : Id Bool)
def __kayo_fn_cd_const (p : KorePattern) : (Option String) :=
  (match p with | (KorePattern.App (KoreApp.App n [] [])) => (Option.some n) | _ => Option.none)
def __kayo_fn_cd_constructed (th : Theory) : Bool :=
  Id.run ((if (__kayo_fn_reading_is th "constructor-attribute-meaning" "constructors-unless-equated") then (pure (__kayo_fn_reading_is th "dv-outside-domain" "no-sentence")) else pure false) : Id Bool)
@[expose] section
inductive kayo_cd_below_pow2In where
  | call_cd_below_pow2 (n : Int) (w : Int)
inductive kayo_cd_below_pow2Out where
  | ret_cd_below_pow2 : Bool → kayo_cd_below_pow2Out
abbrev __kayo_req_cd_below_pow2 {ε : Type} (n : Int) (w : Int) : KayoBody kayo_cd_below_pow2In kayo_cd_below_pow2Out ε Bool :=
  KayoBody.bind (KayoBody.request (.call_cd_below_pow2 n w)) fun
    | .ret_cd_below_pow2 v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cd_below_pow2 (n : Int) (w : Int) : KayoBody kayo_cd_below_pow2In kayo_cd_below_pow2Out Empty Bool :=
  (if (decide (w <= (0 : Int))) then (pure (decide (n < (1 : Int)))) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv n (2 : Int))); let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub w (1 : Int))); (__kayo_req_cd_below_pow2 __k_arg_0 __k_arg_1)))
def kayo_cd_below_pow2_body : kayo_cd_below_pow2In → KayoBody kayo_cd_below_pow2In kayo_cd_below_pow2Out Empty kayo_cd_below_pow2Out
  | .call_cd_below_pow2 n w => do let v ← __kayo_body_cd_below_pow2 n w; pure (.ret_cd_below_pow2 v)
def kayo_cd_below_pow2_step (r : kayo_cd_below_pow2In → Outcome kayo_cd_below_pow2Out) (s : kayo_cd_below_pow2In) := (kayo_cd_below_pow2_body s).run r
theorem kayo_cd_below_pow2_fuel_mono : FuelMono (runFuel kayo_cd_below_pow2_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cd_below_pow2_body)
def __kayo_fn_cd_below_pow2_fuel (fuel : Nat) (n : Int) (w : Int) : Outcome Bool := do
  match ← runFuel kayo_cd_below_pow2_step fuel (.call_cd_below_pow2 n w) with
  | .ret_cd_below_pow2 v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cd_below_pow2 := @__kayo_fn_cd_below_pow2_fuel
def __kayo_fn_cd_below_pow2 (n : Int) (w : Int) : Outcome Bool := __kayo_fn_cd_below_pow2_fuel defaultFuel n w
end
def __kayo_fn_cd_zero_word (t : String) (w : Int) : Outcome Bool :=
  ((do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body t)); KayoBody.lift (__kayo_fn_word_parts __k_arg_0)); pure (__k_cmp_1 == (Option.some ((0 : Int), w)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_image (th : Theory) (s : KoreSort) (a : String) (b : String) (d : String) : Outcome Bool :=
  ((do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body d)); KayoBody.lift (__kayo_fn_word_parts __k_arg_0)); (match __k_scrut_1 with | (Option.some (n, w)) => (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (decide (n > (0 : Int))) then (pure (decide (w > (0 : Int)))) else pure false); if __k_sc_2 then (pure (decide (w <= (64 : Int)))) else pure false); if __k_sc_3 then (KayoBody.lift (__kayo_fn_cd_zero_word a w)) else pure false); if __k_sc_4 then (KayoBody.lift (__kayo_fn_cd_zero_word b w)) else pure false); if __k_sc_5 then (KayoBody.lift (__kayo_fn_cd_below_pow2 n w)) else pure false); if __k_sc_6 then (do let __k_scrut_7 ← (KayoBody.lift (__kayo_fn_width_of (th).words s)); (match __k_scrut_7 with | Option.none => (pure true) | (Option.some v) => (pure (v == w)))) else pure false) | Option.none => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_mismatch (th : Theory) (s : KoreSort) (t : String) : Outcome Bool :=
  ((do let __k_scrut_3 ← (do let __k_t1_0 ← (KayoBody.lift (__kayo_fn_width_of (th).words s)); let __k_t2_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_lit_body t)); KayoBody.lift (__kayo_fn_word_parts __k_arg_1)); pure (__k_t1_0, __k_t2_2)); (match __k_scrut_3 with | ((Option.some w), (Option.some (_, v))) => (pure (v != w)) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_branch (th : Theory) (start : KorePattern) (l : KorePattern) (x : KorePattern) : Outcome Bool :=
  ((do let __k_sc_0 ← (if (__kayo_fn_cd_constructed th) then (pure (__kayo_fn_reading_is th "mint-kore-width" "by-name")) else pure false); if __k_sc_0 then (match x with | (KorePattern.App (KoreApp.App w ws [arg])) => (let __k_scrut_1 := ((__kayo_fn_cd_const l), arg); (match __k_scrut_1 with | ((Option.some g), (KorePattern.Dv s t)) => (do let __k_sc_7 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (start == l) then (pure (ws == ([] : List KoreSort))) else pure false); if __k_sc_2 then (pure (g != w)) else pure false); if __k_sc_3 then (pure ((__kayo_fn_cd_sort_hook th s) == (Option.some "BOOL.Bool"))) else pure false); if __k_sc_4 then (do let __k_cmp_6 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_lit_body t)); pure (__kayo_fn_bool_literal __k_arg_5)); pure (__k_cmp_6 == Option.none)) else pure false); if __k_sc_7 then (pure (__kayo_fn_cd_branch_sorts th s true)) else pure false) | ((Option.some g), (KorePattern.App (KoreApp.App f _ [(KorePattern.Dv s t)]))) => (do let __k_sc_11 ← (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (if (start == l) then (pure (ws == ([] : List KoreSort))) else pure false); if __k_sc_8 then (pure (g != w)) else pure false); if __k_sc_9 then (pure ((KayoMap.get (th).hooks f) == (Option.some "MINT.uvalue"))) else pure false); if __k_sc_10 then (KayoBody.lift (__kayo_fn_cd_mismatch th s t)) else pure false); if __k_sc_11 then (pure (__kayo_fn_cd_branch_sorts th s false)) else pure false) | ((Option.some g), (KorePattern.App (KoreApp.App f _ ((KorePattern.Dv s a) :: [(KorePattern.Dv _ b)])))) => (do let __k_sc_16 ← (do let __k_sc_15 ← (do let __k_sc_14 ← (do let __k_sc_13 ← (do let __k_sc_12 ← (if (start == l) then (pure (ws == ([] : List KoreSort))) else pure false); if __k_sc_12 then (pure (g != w)) else pure false); if __k_sc_13 then (pure ((KayoMap.get (th).hooks f) == (Option.some "MINT.and"))) else pure false); if __k_sc_14 then (KayoBody.lift (__kayo_fn_cd_mismatch th s a)) else pure false); if __k_sc_15 then (KayoBody.lift (__kayo_fn_cd_mismatch th s b)) else pure false); if __k_sc_16 then (pure (__kayo_fn_cd_branch_sorts th s false)) else pure false) | (Option.none, (KorePattern.Dv s d)) => (if ((__kayo_fn_cd_sort_hook th s) == (Option.some "MINT.MInt")) then (let __k_scrut_17 := (start, l); (match __k_scrut_17 with | ((KorePattern.App (KoreApp.App w1 ws1 [(KorePattern.Dv s1 a)])), (KorePattern.App (KoreApp.App w2 ws2 [(KorePattern.Dv s2 b)]))) => (do let __k_sc_22 ← (do let __k_sc_21 ← (do let __k_sc_20 ← (do let __k_sc_19 ← (do let __k_sc_18 ← (if (w1 == w) then (pure (w2 == w)) else pure false); if __k_sc_18 then (pure (ws1 == ws)) else pure false); if __k_sc_19 then (pure (ws2 == ws)) else pure false); if __k_sc_20 then (pure (s1 == s)) else pure false); if __k_sc_21 then (pure (s2 == s)) else pure false); if __k_sc_22 then (KayoBody.lift (__kayo_fn_cd_image th s a b d)) else pure false) | _ => (pure false))) else pure false) | _ => (pure false))) | _ => (pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_held (th : Theory) (start : KorePattern) (l : KorePattern) (x : KorePattern) : Outcome Bool :=
  ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if ((__kayo_fn_cd_const l) != Option.none) then (pure (start == l)) else pure false); if __k_sc_0 then (pure (__kayo_fn_cd_constructed th)) else pure false); if __k_sc_1 then (pure (__kayo_fn_reading_is th "list-off-range" "no-value")) else pure false); if __k_sc_2 then (match x with | (KorePattern.App (KoreApp.App _ [] ((KorePattern.App (KoreApp.App m [] ((KorePattern.Dv _ n) :: [(KorePattern.App (KoreApp.App k [] [(KorePattern.Dv _ v)]))]))) :: [(KorePattern.Dv s t)]))) => (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_5 ← (do let __k_sc_3 ← (if ((KayoMap.get (th).hooks m) == (Option.some "LIST.make")) then (pure ((KayoMap.get (th).hooks k) == (Option.some "LIST.element"))) else pure false); if __k_sc_3 then (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_cd_int n)); pure (__k_cmp_4 == (Option.some (0 : Int)))) else pure false); if __k_sc_5 then (do let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_cd_int v)); pure (__k_cmp_6 != Option.none)) else pure false); if __k_sc_7 then (pure ((__kayo_fn_cd_sort_hook th s) == (Option.some "INT.Int"))) else pure false); if __k_sc_8 then (do let __k_cmp_9 ← (KayoBody.lift (__kayo_fn_cd_int t)); pure (__k_cmp_9 == Option.none)) else pure false) | _ => (pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_widthless (th : Theory) (c : String) (cs : (List KoreSort)) : Outcome Bool :=
  ((let __k_scrut_0 := (KayoMap.get (th).syms c); (match __k_scrut_0 with | (Option.some (SymInfo.Sym _ _ (KoreSort.App fam _))) => (if (cs != ([] : List KoreSort)) then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_width_of (th).words (KoreSort.App fam cs))); pure (__k_cmp_1 == Option.none)) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_loose_op (th : Theory) (h : String) (c : String) (cs : (List KoreSort)) (s : KoreSort) (t : String) (rest : (List KorePattern)) : Outcome Bool :=
  ((let dom := (__kayo_fn_cd_sort_hook th s); (if (h == "FLOAT.abs") then (do let __k_sc_1 ← (if (rest == ([] : List KorePattern)) then (pure (dom == (Option.some "FLOAT.Float"))) else pure false); if __k_sc_1 then (do let __k_nb_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_lit_body t)); KayoBody.lift (__kayo_fn_float_literal __k_arg_2)); pure (!__k_nb_3)) else pure false) else (if (h == "MINT.integer") then (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_4 ← (if (rest == ([] : List KorePattern)) then (pure (dom == (Option.some "INT.Int"))) else pure false); if __k_sc_4 then (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_cd_int t)); pure (__k_cmp_5 != Option.none)) else pure false); if __k_sc_6 then (pure (!(KayoSet.contains (th).funcs c))) else pure false); if __k_sc_7 then (KayoBody.lift (__kayo_fn_cd_widthless th c cs)) else pure false) else (if (h == "INT.add") then (match rest with | [(KorePattern.Dv u v)] => (if ((__kayo_fn_cd_sort_hook th u) == (Option.some "INT.Int")) then (if (dom == Option.none) then pure true else (if (dom == (Option.some "INT.Int")) then (do let __k_sc_9 ← (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_cd_int t)); pure (__k_cmp_8 == Option.none)); if __k_sc_9 then pure true else (do let __k_cmp_10 ← (KayoBody.lift (__kayo_fn_cd_int v)); pure (__k_cmp_10 == Option.none))) else pure false)) else pure false) | _ => (pure false)) else (do let __k_if_11 ← (if (h == "INT.tdiv") then pure true else (pure (h == "INT.bitRange"))); if __k_if_11 then (do let __k_sc_14 ← (do let __k_sc_13 ← (if (dom == (Option.some "INT.Int")) then (do let __k_cmp_12 ← (KayoBody.lift (__kayo_fn_cd_int t)); pure (__k_cmp_12 == Option.none)) else pure false); if __k_sc_13 then (pure (!(KayoSet.contains (th).total c))) else pure false); if __k_sc_14 then (let __k_scrut_15 := (rest).reverse; (match __k_scrut_15 with | ((KorePattern.Dv u v) :: _) => (if ((__kayo_fn_cd_sort_hook th u) == (Option.some "INT.Int")) then (do let __k_scrut_16 ← (KayoBody.lift (__kayo_fn_cd_int v)); (match __k_scrut_16 with | (Option.some n) => (pure (n != (0 : Int))) | Option.none => (pure false))) else pure false) | _ => (pure false))) else pure false) else (pure false)))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_cd_names_literalIn where
  | call_cd_names_literal (codes : (List Int)) (p : KorePattern)
inductive kayo_cd_names_literalOut where
  | ret_cd_names_literal : Bool → kayo_cd_names_literalOut
abbrev __kayo_req_cd_names_literal {ε : Type} (codes : (List Int)) (p : KorePattern) : KayoBody kayo_cd_names_literalIn kayo_cd_names_literalOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_cd_names_literal codes p)) fun
    | .ret_cd_names_literal v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cd_names_literal (codes : (List Int)) (p : KorePattern) : KayoBody kayo_cd_names_literalIn kayo_cd_names_literalOut Empty Bool :=
  (match p with | (KorePattern.Dv _ raw) => (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); pure (__k_cmp_0 == codes)) | (KorePattern.Rewrites _ _ _) => (pure false) | _ => (do let __k_fl_1 ← (pure (__kayo_fn_direct_children p)); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_cd_names_literal codes x)))) __k_fi_2))
def kayo_cd_names_literal_body : kayo_cd_names_literalIn → KayoBody kayo_cd_names_literalIn kayo_cd_names_literalOut Empty kayo_cd_names_literalOut
  | .call_cd_names_literal codes p => do let v ← __kayo_body_cd_names_literal codes p; pure (.ret_cd_names_literal v)
def kayo_cd_names_literal_step (r : kayo_cd_names_literalIn → Outcome kayo_cd_names_literalOut) (s : kayo_cd_names_literalIn) := (kayo_cd_names_literal_body s).run r
theorem kayo_cd_names_literal_fuel_mono : FuelMono (runFuel kayo_cd_names_literal_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cd_names_literal_body)
def __kayo_fn_cd_names_literal_fuel (fuel : Nat) (codes : (List Int)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_cd_names_literal_step fuel (.call_cd_names_literal codes p) with
  | .ret_cd_names_literal v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cd_names_literal := @__kayo_fn_cd_names_literal_fuel
def __kayo_fn_cd_names_literal (codes : (List Int)) (p : KorePattern) : Outcome Bool := __kayo_fn_cd_names_literal_fuel defaultFuel codes p
end
def __kayo_fn_cd_pinned (th : Theory) (q : KorePattern) : Outcome Bool :=
  ((do let __k_sc_9 ← (do let __k_fl_0 ← (pure ((th).eqns).entries); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let es := __k_p2_8; (if acc then pure true else (do let __k_fl_4 ← (pure es); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b e => (if b then pure true else (match e with | (Eqn.Eqn _ l _ r _) => (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_occurs q l)); if __k_sc_6 then pure true else (KayoBody.lift (__kayo_fn_occurs q r)))))) __k_fi_5))))))) __k_fi_1); if __k_sc_9 then pure true else (match q with | (KorePattern.Dv _ raw) => (do let __k_fl_10 ← (pure (th).sentences); let __k_fi_11 ← (pure false); __k_fl_10.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ body attrs) => (do let __k_sc_13 ← (do let __k_nb_12 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_12)); if __k_sc_13 then (do let __k_arg_14 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); KayoBody.lift (__kayo_fn_cd_names_literal __k_arg_14 body)) else pure false) | _ => (pure false)))) __k_fi_11) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_total_value (th : Theory) (q : KorePattern) : Outcome Bool :=
  ((match q with | (KorePattern.Dv s raw) => (do let __k_fl_0 ← (pure ((th).eqns).entries); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_9 := (__k_lv_3).1; let __k_p2_10 := (__k_lv_3).2; (let es := __k_p2_10; (if acc then pure true else (do let __k_fl_4 ← (pure es); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b e => (if b then pure true else (match e with | (Eqn.Eqn _ (KorePattern.App (KoreApp.App g _ [])) [] (KorePattern.Dv t other) []) => (do let __k_sc_6 ← (if (s == t) then (pure (KayoSet.contains (th).total g)) else pure false); if __k_sc_6 then (do let __k_cmp_7 ← (KayoBody.lift (__kayo_fn_lit_codes other)); let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); pure (__k_cmp_7 == __k_cmp_8)) else pure false) | _ => (pure false)))) __k_fi_5))))))) __k_fi_1) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_loose (th : Theory) (start : KorePattern) (l : KorePattern) (x : KorePattern) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_sc_0 ← (if ((__kayo_fn_cd_const l) != Option.none) then (pure (start == l)) else pure false); if __k_sc_0 then (pure (__kayo_fn_cd_constructed th)) else pure false); if __k_sc_1 then (match x with | (KorePattern.App (KoreApp.App b [] [(KorePattern.App (KoreApp.App c cs ((KorePattern.Dv s t) :: rest)))])) => (let __k_scrut_2 := (KayoMap.get (th).hooks c); (match __k_scrut_2 with | (Option.some h) => (do let __k_sc_9 ← (do let __k_sc_5 ← (do let __k_sc_3 ← (if ((__kayo_fn_cd_const l) != (Option.some b)) then (pure (c != b)) else pure false); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_cd_pinned th (KorePattern.Dv s t))); pure (!__k_nb_4)) else pure false); if __k_sc_5 then (do let __k_nb_8 ← (do let __k_fl_6 ← (pure rest); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc q => (if acc then pure true else (KayoBody.lift (__kayo_fn_cd_total_value th q)))) __k_fi_7); pure (!__k_nb_8)) else pure false); if __k_sc_9 then (KayoBody.lift (__kayo_fn_cd_loose_op th h c cs s t rest)) else pure false) | Option.none => (pure false))) | _ => (pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cd_free_head (th : Theory) (f : String) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (!(KayoSet.contains (th).ctors f)) then (pure (!(KayoSet.contains (th).funcs f))) else pure false); if __k_sc_0 then (pure (!(KayoSet.contains (th).total f))) else pure false); if __k_sc_1 then (pure (!(KayoMap.contains (th).eqns f))) else pure false) : Id Bool)
def __kayo_fn_cd_plain (th : Theory) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (((th).sort_hooks).entries == ([] : List (String × String))) then (pure (((th).hooks).entries == ([] : List (String × String)))) else pure false); if __k_sc_0 then (pure ((th).facts == ([] : List KorePattern))) else pure false) : Id Bool)
def __kayo_fn_cd_split (th : Theory) (lenient : Bool) (start : KorePattern) (l : KorePattern) (x : KorePattern) : Bool :=
  Id.run ((if (__kayo_fn_cd_plain th) then (let __k_scrut_0 := (start, (l, x)); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App a0 [] [(KorePattern.App (KoreApp.App z [] []))])), ((KorePattern.App (KoreApp.App a [] [(KorePattern.SetVar v)])), (KorePattern.App (KoreApp.App b [] [(KorePattern.SetVar w)])))) => (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (a0 == a) then (pure (v == w)) else pure false); if __k_sc_1 then (pure (a != b)) else pure false); if __k_sc_2 then (pure (z != b)) else pure false); if __k_sc_3 then (pure (z != a)) else pure false); if __k_sc_4 then (pure (__kayo_fn_reading_is th "rewrite-free-set-variable" "model-condition")) else pure false) | ((KorePattern.App (KoreApp.App a0 [] [])), ((KorePattern.App (KoreApp.App a [] [])), (KorePattern.App (KoreApp.App b [] [])))) => (do let __k_sc_6 ← (do let __k_sc_5 ← (if lenient then (pure (a0 == a)) else pure false); if __k_sc_5 then (pure (a != b)) else pure false); if __k_sc_6 then (pure (__kayo_fn_cd_free_head th b)) else pure false) | _ => (pure false))) else pure false) : Id Bool)
def __kayo_fn_cd_unbounded_step (th : Theory) (start : KorePattern) (l : KorePattern) (x : KorePattern) : Bool :=
  Id.run ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_cd_plain th) then (pure ((__kayo_fn_cd_const l) != Option.none)) else pure false); if __k_sc_0 then (pure (start == l)) else pure false); if __k_sc_1 then (pure (__kayo_fn_cd_unbounded th x)) else pure false); if __k_sc_2 then (match x with | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun acc q => (do let __k_sc_5 ← (if acc then (pure ((__kayo_fn_cd_const q) != Option.none)) else pure false); if __k_sc_5 then (pure (q != l)) else pure false)) __k_fi_4) | _ => (pure false)) else pure false) : Id Bool)
def __kayo_fn_cd_unfixed (th : Theory) (lenient : Bool) (start : KorePattern) (l : KorePattern) (x : KorePattern) : Bool :=
  Id.run ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_cd_plain th) then (pure ((th).ctors == (KayoSet.empty : KayoSet String))) else pure false); if __k_sc_0 then (pure (start == l)) else pure false); if __k_sc_1 then (pure (__kayo_fn_reading_is th "injective-attribute-meaning" "injectivity-unless-equated")) else pure false); if __k_sc_2 then (match x with | (KorePattern.App (KoreApp.App h hs [(KorePattern.App (KoreApp.App b [] []))])) => (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (if lenient then pure true else (pure (h == "inj"))); if __k_sc_3 then (pure (h != b)) else pure false); if __k_sc_4 then (pure (b != "inj")) else pure false); if __k_sc_5 then (pure (!(KayoSet.contains (th).funcs h))) else pure false); if __k_sc_6 then (pure (!(KayoSet.contains (th).total h))) else pure false); if __k_sc_7 then (pure (!(KayoMap.contains (th).eqns h))) else pure false); if __k_sc_8 then (match l with | (KorePattern.App (KoreApp.App a [] [])) => (do let __k_sc_9 ← (if (a != b) then (pure (a != h)) else pure false); if __k_sc_9 then (pure (a != "inj")) else pure false) | (KorePattern.App (KoreApp.App h2 hs2 [(KorePattern.App (KoreApp.App a [] []))])) => (do let __k_sc_12 ← (do let __k_sc_11 ← (do let __k_sc_10 ← (if (h2 == h) then (pure (hs2 == hs)) else pure false); if __k_sc_10 then (pure (a != b)) else pure false); if __k_sc_11 then (pure (a != h)) else pure false); if __k_sc_12 then (pure (a != "inj")) else pure false) | _ => (pure false)) else pure false) | _ => (pure false)) else pure false) : Id Bool)
def __kayo_fn_cd_witnessed (th : Theory) (lenient : Bool) (start : KorePattern) (l : KorePattern) (x : KorePattern) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_cd_loose th start l x)); if __k_sc_0 then pure true else (pure (__kayo_fn_cd_unbounded_step th start l x))); if __k_sc_1 then pure true else (if (((th).eqns).entries == ([] : List (String × (List Eqn)))) then (do let __k_sc_3 ← (do let __k_sc_2 ← (if (__kayo_fn_cd_split th lenient start l x) then pure true else (KayoBody.lift (__kayo_fn_cd_branch th start l x))); if __k_sc_2 then pure true else (pure (__kayo_fn_cd_unfixed th lenient start l x))); if __k_sc_3 then pure true else (KayoBody.lift (__kayo_fn_cd_held th start l x))) else pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_leaves_ticket (e : KoreEnd) : Bool :=
  (match e with | (KoreEnd.Unsupported _) => true | _ => false)
def __kayo_fn_cd_unstated (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_3 ← (match e with | (KoreEnd.Unsupported _) => (pure true) | (KoreEnd.Finals fs) => (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc f => (do let __k_sc_2 ← (if acc then pure true else (KayoBody.lift (__kayo_fn_cd_undecided th f))); if __k_sc_2 then pure true else (pure (__kayo_fn_cd_unbounded th f)))) __k_fi_1) | _ => (pure false)); (let eligible := __k_lv_3; (do let __k_if_5 ← (do let __k_sc_4 ← (if (!eligible) then pure true else (pure ((th).stop != Option.none))); if __k_sc_4 then pure true else (pure (__kayo_fn_cd_bounds_steps th))); if __k_if_5 then (pure e) else (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_cd_confined th start)); if __k_if_6 then (pure e) else (let __k_scrut_7 := (th).rules; (match __k_scrut_7 with | [r] => (do let __k_if_9 ← (do let __k_sc_8 ← (if ((__kayo_fn_cn_conds r) == ([] : List KorePattern)) then (pure (__kayo_fn_cd_no_ensures r)) else pure false); if __k_sc_8 then (KayoBody.lift (__kayo_fn_cd_witnessed th (__kayo_fn_leaves_ticket e) start (__kayo_fn_cn_rule_lhs r) (__kayo_fn_cn_rule_rhs r))) else pure false); if __k_if_9 then (pure (KoreEnd.Undetermined T423_SPLIT)) else (pure e)) | _ => (pure e))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_cd_void_reading (th : Theory) : Outcome Bool :=
  ((do let __k_sc_0 ← (if (!(KayoMap.contains (th).readings "injective-attribute-meaning")) then (pure ((th).inj_marks != ([] : List String))) else pure false); if __k_sc_0 then (do let __k_arg_6 ← (do let __k_sb_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_cd_unread th)); pure (__kayo_fn_cd_with th __k_arg_1)); let __k_sf_5 ← (do let __k_fl_3 ← (pure (__kayo_fn_cd_marked th)); let __k_fi_4 ← (pure (th).injective); __k_fl_3.foldlM (fun acc f => (pure (KayoSet.insert acc f))) __k_fi_4); pure ({ __k_sb_2 with injective := __k_sf_5 } : Theory)); KayoBody.lift (__kayo_fn_void_facts __k_arg_6)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_settle_end (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_3 ← (do let __k_if_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_has_marked start)); if __k_sc_0 then pure true else (pure (th).weighed)); if __k_sc_1 then pure true else (pure (e == (KoreEnd.Unsupported EQUATED_CTOR)))); if __k_if_2 then (KayoBody.lift (__kayo_fn_cd_open_points th start e)) else (pure e)); (let told := __k_lv_3; (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_cn_refined th start told)); (let refined := __k_lv_4; (do let __k_if_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (if (th).explicit then (pure (refined != e)) else pure false); if __k_sc_5 then (pure (__kayo_fn_leaves_ticket e)) else pure false); if __k_sc_6 then (KayoBody.lift (__kayo_fn_cd_void_reading th)) else pure false); if __k_if_7 then (pure e) else (do let __k_scrut_8 ← (KayoBody.lift (__kayo_fn_cd_unstated th start refined)); (match __k_scrut_8 with | (KoreEnd.Undetermined id) => (pure (KoreEnd.Undetermined id)) | other => (KayoBody.lift (__kayo_fn_cd_open_points th start other))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_weighed_end (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((let run := ({ th with stop := Option.none } : Theory); (do let __k_if_6 ← (do let __k_sc_4 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (!(th).weighed) then pure true else (pure ((th).stop == Option.none))); if __k_sc_1 then pure true else (pure (e != (KoreEnd.Unsupported EQUATED_CTOR)))); if __k_sc_2 then pure true else (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_cn_walkable run start)); pure (!__k_nb_3))); if __k_sc_4 then pure true else (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_cn_facts_reach run)); pure (!__k_nb_5))); if __k_if_6 then (KayoBody.lift (__kayo_fn_settle_end th start e)) else (do let __k_scrut_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_evaluate run start)); KayoBody.lift (__kayo_fn_settle_end run start __k_arg_7)); (match __k_scrut_8 with | (KoreEnd.Unsupported _) => (pure e) | out => (pure out))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] def __kayo_fn_refine_end (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_weighed_end th start e)); (let out := __k_lv_0; (if (th).explicit then (KayoBody.lift (__kayo_fn_counted_end th start out)) else (pure out)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)

end KayoSpec
