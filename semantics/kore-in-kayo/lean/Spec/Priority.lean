module
public import Spec.Types
public import Spec.Ast
public import Spec.Signature
public import Spec.BuiltinsInt

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_mark_text (a : KoreApp) : KayoRes (Option String) :=
  (match a with | (KoreApp.App n [] [(KorePattern.StrLit t)]) => (if (n == "priority") then (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body t)); pure (Option.some __k_arg_0)) else (pure Option.none)) | _ => (pure Option.none))
@[expose] def __kayo_fn_mark_digits (a : KoreApp) : Outcome (Option Int) :=
  ((do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_mark_text a)); (match __k_scrut_0 with | (Option.some t) => (KayoBody.lift (__kayo_fn_unsigned_literal t)) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_parse_int (s : String) : Outcome (Option Int) :=
  ((let __k_scrut_0 := (kayoStrStripPrefix s "-"); (match __k_scrut_0 with | (Option.some t) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_unsigned_literal t)); (match __k_scrut_1 with | (Option.some n) => (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) n)); pure (Option.some __k_arg_2)) | Option.none => (pure Option.none))) | Option.none => (KayoBody.lift (__kayo_fn_unsigned_literal s)))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_parse_signed (s : String) : Outcome (Option Int) :=
  ((let __k_scrut_0 := (kayoStrStripPrefix s "+"); (match __k_scrut_0 with | (Option.some t) => (KayoBody.lift (__kayo_fn_unsigned_literal t)) | Option.none => (KayoBody.lift (__kayo_fn_parse_int s)))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_mark_signed (a : KoreApp) : Outcome (Option Int) :=
  ((do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_mark_text a)); (match __k_scrut_0 with | (Option.some t) => (KayoBody.lift (__kayo_fn_parse_signed t)) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_all_marks (ps : (List KoreApp)) (signed : Bool) : Outcome (Option (List Int)) :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (Option.some ([] : List Int))); __k_fl_0.foldlM (fun acc p => (match acc with | Option.none => (pure Option.none) | (Option.some ns) => (do let __k_lv_2 ← (if signed then (KayoBody.lift (__kayo_fn_mark_signed p)) else (KayoBody.lift (__kayo_fn_mark_digits p))); (let mark := __k_lv_2; (match mark with | Option.none => (pure Option.none) | (Option.some n) => (pure (Option.some (ns ++ [n])))))))) __k_fi_1) : KayoBody Unit Unit Empty (Option (List Int))).run (fun _ => .timeout)
def __kayo_fn_any_negative (ns : (List Int)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ns); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc n => (if acc then pure true else (pure (decide (n < (0 : Int)))))) __k_fi_1) : Id Bool)
@[expose] def __kayo_fn_default_priority (owise : Bool) : Int :=
  (if owise then OWISE_PRIORITY else DEFAULT_PRIORITY)
@[expose] def __kayo_fn_least_candidate (n : Int) : Int :=
  (if (decide (n ≤ OWISE_PRIORITY)) then n else OWISE_PRIORITY)
def __kayo_fn_max_of (x : Int) (ns : (List Int)) : Int :=
  Id.run ((do let __k_fl_0 ← (pure ns); let __k_fi_1 ← (pure x); __k_fl_0.foldlM (fun acc n => (if (decide (n > acc)) then (pure n) else (pure acc))) __k_fi_1) : Id Int)
def __kayo_fn_min_of (x : Int) (ns : (List Int)) : Int :=
  Id.run ((do let __k_fl_0 ← (pure ns); let __k_fi_1 ← (pure x); __k_fl_0.foldlM (fun acc n => (if (decide (n < acc)) then (pure n) else (pure acc))) __k_fi_1) : Id Int)
@[expose] def __kayo_fn_choose (multiple : (Option String)) (owise_reading : (Option String)) (owise : Bool) (ns : (List Int)) : KayoRes (Option Int) :=
  (match ns with | [] => (pure (Option.some (__kayo_fn_default_priority owise))) | [n] => (do let __k_if_0 ← (if owise then (pure (n != OWISE_PRIORITY)) else pure false); if __k_if_0 then (match owise_reading with | (Option.some v) => (if (v == "least-candidate") then (pure (Option.some (__kayo_fn_least_candidate n))) else (if (v == "priority-attribute") then (pure (Option.some n)) else (if (v == "priority-owise") then (pure (Option.some OWISE_PRIORITY)) else (pure Option.none)))) | Option.none => (pure Option.none)) else (pure (Option.some n))) | (n :: rest) => (if (__kayo_fn_any_negative ns) then (pure Option.none) else (do let __k_lv_1 ← (if owise then (pure ([OWISE_PRIORITY] ++ ns)) else (pure ns)); (let candidates := __k_lv_1; (match multiple with | (Option.some v) => (if (v == "priority-smaller") then (pure (Option.some (__kayo_fn_min_of n candidates))) else (if (v == "priority-larger") then (pure (Option.some (__kayo_fn_max_of n candidates))) else (pure Option.none))) | Option.none => (pure Option.none))))))
def __kayo_fn_has_int (ns : (List Int)) (n : Int) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ns); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc m => (if acc then pure true else (pure (m == n)))) __k_fi_1) : Id Bool)
@[expose] def __kayo_fn_erase_dups (ns : (List Int)) : (List Int) :=
  Id.run ((do let __k_fl_0 ← (pure ns); let __k_fi_1 ← (pure ([] : List Int)); __k_fl_0.foldlM (fun acc n => (if (__kayo_fn_has_int acc n) then (pure acc) else (pure (acc ++ [n])))) __k_fi_1) : Id (List Int))
@[expose] def __kayo_fn_marks (attrs : (List KoreApp)) : (List KoreApp) :=
  Id.run ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure ([] : List KoreApp)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_if_3 ← (match a with | (KoreApp.App n _ _) => (pure (n == "priority"))); if __k_if_3 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1) : Id (List KoreApp))
@[expose] def __kayo_fn_resolve_priority (numeral : (Option String)) (multiple : (Option String)) (owise_reading : (Option String)) (attrs : (List KoreApp)) : Outcome (Option Int) :=
  ((let ps := (__kayo_fn_marks attrs); (let ow := (__kayo_fn_has_attr attrs "owise"); (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_all_marks ps false)); (match __k_scrut_2 with | (Option.some ns) => (KayoLift.kLift (__kayo_fn_choose multiple owise_reading ow (__kayo_fn_erase_dups ns))) | Option.none => (match numeral with | Option.none => (pure Option.none) | (Option.some v) => (if (v == "unread-is-50") then (do let __k_lv_12 ← (if ow then (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure ([] : List Int)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_mark_digits p)); (match __k_scrut_6 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_4) else (do let __k_fl_7 ← (pure ps); let __k_fi_8 ← (pure ([] : List Int)); __k_fl_7.foldlM (fun __fold_acc_3 __fold_el_4 => (let p := __fold_el_4; (do let __k_e_11 ← (do let __k_scrut_10 ← (KayoBody.lift (__kayo_fn_mark_digits p)); (match __k_scrut_10 with | (Option.some n) => (pure n) | Option.none => (pure DEFAULT_PRIORITY))); pure (__fold_acc_3 ++ [__k_e_11])))) __k_fi_8)); (let ns := __k_lv_12; (KayoLift.kLift (__kayo_fn_choose multiple owise_reading ow (__kayo_fn_erase_dups ns))))) else (if (v == "nonnegative-numeral-else-unstated") then (do let __k_scrut_13 ← (KayoBody.lift (__kayo_fn_all_marks ps true)); (match __k_scrut_13 with | (Option.some ns) => (if (__kayo_fn_any_negative ns) then (pure Option.none) else (KayoLift.kLift (__kayo_fn_choose multiple owise_reading ow (__kayo_fn_erase_dups ns)))) | Option.none => (pure Option.none))) else (if (v == "as-integer") then (do let __k_scrut_14 ← (KayoBody.lift (__kayo_fn_all_marks ps true)); (match __k_scrut_14 with | (Option.some ns) => (KayoLift.kLift (__kayo_fn_choose multiple owise_reading ow (__kayo_fn_erase_dups ns))) | Option.none => (pure Option.none))) else (pure Option.none))))))))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_unstated (attrs : (List KoreApp)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (__kayo_fn_marks attrs)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_mark_signed p)); (match __k_scrut_2 with | (Option.some n) => (pure (decide (n < (0 : Int)))) | Option.none => (pure true))))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_law_default_priority_is_a_candidate_of_itself (__kayo_hooks : __KayoHooks) (ow : Bool) (n : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if ((__kayo_fn_least_candidate (__kayo_fn_default_priority ow)) == (__kayo_fn_default_priority ow)) then (pure (decide ((__kayo_fn_least_candidate n) <= (__kayo_fn_default_priority true)))) else pure false); if __k_sc_0 then (if (decide (n < (__kayo_fn_default_priority ow))) then (pure ((__kayo_fn_least_candidate n) == n)) else pure true) else pure false)

def law_default_priority_is_a_candidate_of_itself : Prop :=
  ∀ (ow : Bool) (n : Int), __kayo_law_default_priority_is_a_candidate_of_itself __KayoHooks.empty ow n = Outcome.ok true


end KayoSpec
