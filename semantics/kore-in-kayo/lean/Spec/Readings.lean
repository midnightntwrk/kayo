module
public import Spec.ReadingsData
public import Spec.Signature

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_find_param (key : String) : (Option KoreParam) :=
  Id.run ((do let __k_fl_0 ← (pure (__kayo_fn_registry )); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc p => (let __k_scrut_2 := (acc, p); (match __k_scrut_2 with | (Option.none, (KoreParam.Param k _ _ _ _)) => (if (k == key) then (pure (Option.some p)) else (pure Option.none)) | _ => (pure acc)))) __k_fi_1) : Id (Option KoreParam))
@[expose] def __kayo_fn_param_policy (p : KoreParam) : (Option String) :=
  (match p with | (KoreParam.Param _ _ _ _ (KoreDecision.Policy n _)) => (if (__kayo_fn_has (__kayo_fn_executable_policies ) n) then (Option.some n) else Option.none) | _ => Option.none)
@[expose] def __kayo_fn_param_default (p : KoreParam) : KayoRes (Option String) :=
  (match p with | (KoreParam.Param _ _ _ _ (KoreDecision.Fixed v)) => (pure (Option.some v)) | (KoreParam.Param _ _ _ _ (KoreDecision.Policy _ _)) => (pure (__kayo_fn_param_policy p)))
@[expose] def __kayo_fn_param_alternatives (p : KoreParam) : (List String) :=
  (match p with | (KoreParam.Param _ _ _ alts _) => alts)
@[expose] def __kayo_fn_value_allowed (in_alternatives : Bool) (has_policy : Bool) (names_policy : Bool) : Bool :=
  Id.run ((if in_alternatives then pure true else (if has_policy then (pure names_policy) else pure false)) : Id Bool)
@[expose] def __kayo_fn_allows (key : String) (v : String) : Bool :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_find_param key); (match __k_scrut_0 with | Option.none => (pure false) | (Option.some p) => (do let __k_lv_2 ← (let __k_scrut_1 := (__kayo_fn_param_policy p); (match __k_scrut_1 with | (Option.some n) => (pure (true, (n == v))) | Option.none => (pure (false, false)))); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let has_policy := __k_p1_3; (let names_policy := __k_p2_4; (pure (__kayo_fn_value_allowed (__kayo_fn_has (__kayo_fn_param_alternatives p) v) has_policy names_policy)))))))) : Id Bool)
@[expose] def __kayo_fn_reading_key (r : KoreReading) : String :=
  (match r with | (KoreReading.Reading k _) => k)
@[expose] def __kayo_fn_keys_unique (rs : (List KoreReading)) : Bool :=
  Id.run ((do let __k_lv_6 ← (do let __k_fl_0 ← (pure rs); let __k_fi_1 ← (pure ((KayoSet.empty : KayoSet String), true)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_4 := (__k_lv_2).1; let __k_p2_5 := (__k_lv_2).2; (let seen := __k_p1_4; (let ok := __k_p2_5; (let r := __fold_elem; (if (KayoSet.contains seen (__kayo_fn_reading_key r)) then (pure (seen, false)) else (pure ((KayoSet.insert seen (__kayo_fn_reading_key r)), ok))))))))) __k_fi_1); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let ok := __k_p2_8; (pure ok)))) : Id Bool)
@[expose] def __kayo_fn_reading_value (r : KoreReading) : String :=
  (match r with | (KoreReading.Reading _ v) => v)
@[expose] def __kayo_fn_accepts_readings (rs : (List KoreReading)) : Bool :=
  Id.run ((if (__kayo_fn_keys_unique rs) then (do let __k_fl_0 ← (pure rs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc r => (if acc then (pure (__kayo_fn_allows (__kayo_fn_reading_key r) (__kayo_fn_reading_value r))) else pure false)) __k_fi_1) else pure false) : Id Bool)
@[expose] def __kayo_fn_params_for_hooks (hooks : (List String)) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure (__kayo_fn_hook_param_table )); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_9 := (__k_lv_3).1; let __k_p2_10 := (__k_lv_3).2; (let pat := __k_p1_9; (let ps := __k_p2_10; (do let __k_if_6 ← (if (__kayo_fn_has hooks pat) then pure true else (if (kayoStrEndsWith pat ".") then (do let __k_fl_4 ← (pure hooks); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun hit h => (if hit then pure true else (pure (kayoStrStartsWith h pat)))) __k_fi_5) else pure false)); if __k_if_6 then (do let __k_fl_7 ← (pure ps); let __k_fi_8 ← (pure acc); __k_fl_7.foldlM (fun a k => (if (__kayo_fn_has a k) then (pure a) else (pure (a ++ [k])))) __k_fi_8) else (pure acc)))))))) __k_fi_1) : Id (List String))
@[expose] def __kayo_fn_explicit_reading (rs : (List KoreReading)) (key : String) : (Option String) :=
  Id.run ((do let __k_fl_0 ← (pure rs); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc r => (match acc with | (Option.some _) => (pure acc) | Option.none => (if ((__kayo_fn_reading_key r) == key) then (pure (Option.some (__kayo_fn_reading_value r))) else (pure Option.none)))) __k_fi_1) : Id (Option String))
@[expose] def __kayo_fn_is_default_mode (mode : KoreMode) : Bool :=
  (match mode with | (KoreMode.Default ) => true | (KoreMode.Explicit ) => false)
@[expose] def __kayo_fn_reading_source (default_mode : Bool) (is_given : Bool) (has_default : Bool) : Int :=
  Id.run ((if is_given then (pure SOURCE_GIVEN) else (do let __k_if_0 ← (if default_mode then (pure has_default) else pure false); if __k_if_0 then (pure SOURCE_DEFAULT) else (pure SOURCE_ABSENT))) : Id Int)
@[expose] def __kayo_fn_lookup_reading (mode : KoreMode) (rs : (List KoreReading)) (key : String) : KayoRes (Option String) :=
  (let «given» := (__kayo_fn_explicit_reading rs key); (do let __k_lv_2 ← (if (__kayo_fn_is_default_mode mode) then (let __k_scrut_1 := (__kayo_fn_find_param key); (match __k_scrut_1 with | (Option.some p) => (KayoLift.kLift (__kayo_fn_param_default p)) | Option.none => (pure Option.none))) else (pure Option.none)); (let fallback := __k_lv_2; (let source := (__kayo_fn_reading_source (__kayo_fn_is_default_mode mode) («given» != Option.none) (fallback != Option.none)); (if (source == SOURCE_GIVEN) then (pure «given») else (if (source == SOURCE_DEFAULT) then (pure fallback) else (pure Option.none)))))))
@[expose] def __kayo_fn_param_key (p : KoreParam) : String :=
  (match p with | (KoreParam.Param k _ _ _ _) => k)
@[expose] def __kayo_fn_execution_defaults : KayoRes (KayoMap String String) :=
  (do let __k_fl_0 ← (pure (__kayo_fn_registry )); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String String)); __k_fl_0.foldlM (fun m p => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_param_default p)); (match __k_scrut_2 with | (Option.some v) => (pure (KayoMap.insert m (__kayo_fn_param_key p) v)) | Option.none => (pure m)))) __k_fi_1)
@[expose] def __kayo_fn_resolve_readings (mode : KoreMode) (rs : (List KoreReading)) : KayoRes (Except String (KayoMap String String)) :=
  (if (!(__kayo_fn_accepts_readings rs)) then (pure (Except.error READINGS_INADMISSIBLE)) else (do let __k_lv_0 ← (if (__kayo_fn_is_default_mode mode) then (KayoLift.kLift (__kayo_fn_execution_defaults )) else (pure (KayoMap.empty : KayoMap String String))); (let base := __k_lv_0; (do let __k_arg_3 ← (do let __k_fl_1 ← (pure rs); let __k_fi_2 ← (pure base); __k_fl_1.foldlM (fun m r => (pure (KayoMap.insert m (__kayo_fn_reading_key r) (__kayo_fn_reading_value r)))) __k_fi_2); pure (Except.ok __k_arg_3)))))
@[expose] def __kayo_fn_is_spelling_sensitive (key : String) : Bool :=
  (__kayo_fn_has (__kayo_fn_spelling_sensitive_params ) key)
@[expose] def __kayo_fn_is_naming_alt (key : String) (v : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (__kayo_fn_naming_alt_table )); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let k := __k_p1_4; (let vs := __k_p2_5; (if acc then pure true else (if (k == key) then (pure (__kayo_fn_has vs v)) else pure false)))))))) __k_fi_1) : Id Bool)
@[expose] def __kayo_fn_param_entry (p : KoreParam) : String :=
  (match p with | (KoreParam.Param _ e _ _ _) => e)
@[expose] def __kayo_fn_weak_reading (key : String) : (Option String) :=
  Id.run ((do let __k_fl_0 ← (pure (__kayo_fn_weak_reading_table )); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let k := __k_p1_4; (let v := __k_p2_5; (match acc with | (Option.some _) => (pure acc) | Option.none => (if (k == key) then (pure (Option.some v)) else (pure Option.none))))))))) __k_fi_1) : Id (Option String))
@[expose] def __kayo_fn_reading_of (rs : (KayoMap String String)) (key : String) : (Option String) :=
  Id.run ((pure (KayoMap.get rs key)) : Id (Option String))
def __kayo_law_value_allowed_is_exact (__kayo_hooks : __KayoHooks) (a : Bool) (p : Bool) (n : Bool) : Outcome Bool :=
  (do let __k_cmp_0 ← (if a then pure true else (if p then (pure n) else pure false)); pure ((__kayo_fn_value_allowed a p n) == __k_cmp_0))

def law_value_allowed_is_exact : Prop :=
  ∀ (a : Bool) (p : Bool) (n : Bool), __kayo_law_value_allowed_is_exact __KayoHooks.empty a p n = Outcome.ok true

def __kayo_law_explicit_reading_wins (__kayo_hooks : __KayoHooks) (m : Bool) (h : Bool) : Outcome Bool :=
  (pure ((__kayo_fn_reading_source m true h) == SOURCE_GIVEN))

def law_explicit_reading_wins : Prop :=
  ∀ (m : Bool) (h : Bool), __kayo_law_explicit_reading_wins __KayoHooks.empty m h = Outcome.ok true

def __kayo_law_explicit_mode_takes_no_default (__kayo_hooks : __KayoHooks) (g : Bool) (h : Bool) : Outcome Bool :=
  (pure ((__kayo_fn_reading_source false g h) != SOURCE_DEFAULT))

def law_explicit_mode_takes_no_default : Prop :=
  ∀ (g : Bool) (h : Bool), __kayo_law_explicit_mode_takes_no_default __KayoHooks.empty g h = Outcome.ok true

def __kayo_law_default_mode_fills_absent_reading (__kayo_hooks : __KayoHooks) (h : Bool) : Outcome Bool :=
  (do let __k_cmp_0 ← (if h then (pure SOURCE_DEFAULT) else (pure SOURCE_ABSENT)); pure ((__kayo_fn_reading_source true false h) == __k_cmp_0))

def law_default_mode_fills_absent_reading : Prop :=
  ∀ (h : Bool), __kayo_law_default_mode_fills_absent_reading __KayoHooks.empty h = Outcome.ok true

def __kayo_law_default_mode_differs_only_where_a_default_fills (__kayo_hooks : __KayoHooks) (g : Bool) (h : Bool) : Outcome Bool :=
  (do let __k_cmp_0 ← (if g then pure true else (pure (!h))); pure (((__kayo_fn_reading_source true g h) == (__kayo_fn_reading_source false g h)) == __k_cmp_0))

def law_default_mode_differs_only_where_a_default_fills : Prop :=
  ∀ (g : Bool) (h : Bool), __kayo_law_default_mode_differs_only_where_a_default_fills __KayoHooks.empty g h = Outcome.ok true


end KayoSpec
