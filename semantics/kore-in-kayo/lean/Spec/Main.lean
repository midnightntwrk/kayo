module
public import Spec.Types
public import Spec.Syntax
public import Spec.Ast
public import Spec.Pretty
public import Spec.Faults
public import Spec.Validate
public import Spec.Normalize
public import Spec.Endform
public import Spec.Signature
public import Spec.Rulings
public import Spec.Probe
public import Spec.Priority
public import Spec.Domain
public import Spec.Readings
public import Spec.Helpers
public import Spec.Values
public import Spec.BuiltinsInt
public import Spec.BuiltinsFloat
public import Spec.BuiltinsMint
public import Spec.BuiltinsJson
public import Spec.BuiltinsRangemap

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_canon_end_source (src : String) : Outcome String :=
  ((let __k_scrut_0 := (__kayo_fn_Kore_parse_str src); (match __k_scrut_0 with | Option.none => (pure "parse-error") | (Option.some (KoreDoc.Def _ mods)) => (do let __k_arg_8 ← (do let __k_ca_7 ← (do let __k_arg_6 ← (do let __k_fl_1 ← (pure mods); let __k_fi_2 ← (pure ([] : List KorePattern)); __k_fl_1.foldlM (fun acc m => (match m with | (KoreModule.Module _ ss _) => (do let __k_fl_3 ← (pure ss); let __k_fi_4 ← (pure acc); __k_fl_3.foldlM (fun a s => (match s with | (KoreSentence.Axiom _ p _) => (do let __k_e_5 ← (KayoBody.lift (__kayo_fn_norm_pat p)); pure (a ++ [__k_e_5])) | _ => (pure a))) __k_fi_4))) __k_fi_2); KayoBody.lift (__kayo_fn_end_list __k_arg_6)); pure (KoreEnd.Finals __k_ca_7)); KayoBody.lift (__kayo_fn_print_end __k_arg_8)) | (Option.some _) => (pure "not-a-definition"))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_kore_source (src : String) : Outcome (Except String String) :=
  ((let __k_scrut_0 := (__kayo_fn_Kore_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some doc) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_check_doc doc)); (match __k_scrut_1 with | (P1Outcome.Accept _) => (pure (Except.ok "ok")) | (P1Outcome.Refuse code) => (pure (Except.error code)) | (P1Outcome.Unsupported ticket) => (pure (Except.ok ticket)))))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_fn_def_with (body : String) : String :=
  Id.run ((pure (KayoConcat.kConcat (KayoConcat.kConcat BASE body) " endmodule []\n")) : Id String)
def __kayo_fn_p1_result (o : P1Outcome) : (Except String String) :=
  (match o with | (P1Outcome.Accept summary) => (Except.ok summary) | (P1Outcome.Refuse code) => (Except.error code) | (P1Outcome.Unsupported ticket) => (Except.ok ticket))
def __kayo_fn_unhooked_constructor (s : KoreSentence) : KoreSentence :=
  Id.run ((match s with | (KoreSentence.HookedSymbolDecl h args r attrs) => (do let __k_if_1 ← (do let __k_sc_0 ← (if (!(__kayo_fn_has_attr attrs "hook")) then (pure (__kayo_fn_bare attrs "constructor")) else pure false); if __k_sc_0 then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_if_1 then (pure (KoreSentence.SymbolDecl h args r attrs)) else (pure s)) | _ => (pure s)) : Id KoreSentence)
def __kayo_fn_unhooked_constructors (m : KoreModule) : KoreModule :=
  Id.run ((match m with | (KoreModule.Module n ss attrs) => (do let __k_ca_3 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KoreSentence)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (pure (__fold_acc_0 ++ [(__kayo_fn_unhooked_constructor s)])))) __k_fi_1); pure (KoreModule.Module n __k_ca_3 attrs))) : Id KoreModule)
@[expose] def __kayo_fn_run_request («given» : (List KoreModule)) (root : String) (mode : KoreMode) (rs : (List KoreReading)) (start : KorePattern) : Outcome KoreEnd :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure «given»); let __k_fi_1 ← (pure ([] : List KoreModule)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let m := __fold_el_1; (pure (__fold_acc_0 ++ [(__kayo_fn_unhooked_constructors m)])))) __k_fi_1); (let nmods := __k_lv_3; (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_end_at nmods root mode rs start)); (let e := __k_lv_4; (if (__kayo_fn_is_default_mode mode) then (pure e) else (KayoBody.lift (__kayo_fn_probed nmods root rs start e))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_kore_source (src : String) : Outcome (Except String String) :=
  ((let __k_scrut_0 := (__kayo_fn_Kore_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some doc) => (match doc with | (KoreDoc.Def _ _) => (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_check_doc doc)); pure (__kayo_fn_p1_result __k_arg_1)) | (KoreDoc.Request root mode raw start attrs mods) => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_admit_request root mode raw start attrs mods)); (match __k_scrut_2 with | (Except.error stop) => (pure (__kayo_fn_p1_result stop)) | (Except.ok (Admitted.Admitted nmods nstart rs)) => (do let __k_arg_4 ← (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_priority_off_form mods root)); if __k_if_3 then (pure (KoreEnd.Unsupported "priority-off-form")) else (KayoBody.lift (__kayo_fn_run_request nmods root mode rs nstart))); KayoBody.lift (__kayo_fn_end_result __k_arg_4))))))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_fn_is_err (r : (Except String String)) (want : String) : Bool :=
  (match r with | (Except.ok _) => false | (Except.error s) => (s == want))
def __kayo_fn_is_ok (r : (Except String String)) (want : String) : Bool :=
  (match r with | (Except.ok s) => (s == want) | (Except.error _) => false)
@[expose] def __kayo_fn_parse_kore_ok (src : String) : Bool :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_Kore_parse_str src); (match __k_scrut_0 with | (Option.some _) => (pure true) | Option.none => (pure false))) : Id Bool)
@[expose] def __kayo_fn_parse_kore_result (src : String) : (Except String String) :=
  (if (__kayo_fn_parse_kore_ok src) then (Except.ok "parsed") else (Except.error "parse-error"))
def __kayo_fn_run_in (body : String) (mode : String) (start : String) : String :=
  Id.run ((pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "#run M " mode) " () { ") start) " }\n[] module M sort S{} [] ") body) " endmodule []\n")) : Id String)
def __kayo_fn_run_with (head : String) (body : String) : String :=
  Id.run ((pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "#run M " head) "\n") (__kayo_fn_def_with body))) : Id String)
def __kayo_law_fault_worst_is_an_upper_bound (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide ((__kayo_fn_int_max a b) >= a)) then (pure (decide ((__kayo_fn_int_max a b) >= b))) else pure false); if __k_sc_0 then (if ((__kayo_fn_int_max a b) == a) then pure true else (pure ((__kayo_fn_int_max a b) == b))) else pure false)

def law_fault_worst_is_an_upper_bound : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_fault_worst_is_an_upper_bound __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_fault_worst_commutes (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (pure ((__kayo_fn_int_max a b) == (__kayo_fn_int_max b a)))

def law_fault_worst_commutes : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_fault_worst_commutes __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_non_ascii_outranks_control (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (a >= FAULT_NONE)) then (pure (decide (a <= FAULT_NON_ASCII))) else pure false); if __k_sc_0 then (pure (decide (b >= FAULT_NONE))) else pure false); if __k_sc_1 then (pure (decide (b <= FAULT_NON_ASCII))) else pure false); if __k_sc_2 then (if (a == FAULT_NON_ASCII) then pure true else (pure (b == FAULT_NON_ASCII))) else pure false); if __k_sc_3 then (pure ((__kayo_fn_int_max a b) == FAULT_NON_ASCII)) else pure true)

def law_non_ascii_outranks_control : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_non_ascii_outranks_control __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_control_without_non_ascii_is_control (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (a >= FAULT_NONE)) then (pure (decide (a <= FAULT_CONTROL))) else pure false); if __k_sc_0 then (pure (decide (b >= FAULT_NONE))) else pure false); if __k_sc_1 then (pure (decide (b <= FAULT_CONTROL))) else pure false); if __k_sc_2 then (if (a == FAULT_CONTROL) then pure true else (pure (b == FAULT_CONTROL))) else pure false); if __k_sc_3 then (pure ((__kayo_fn_int_max a b) == FAULT_CONTROL)) else pure true)

def law_control_without_non_ascii_is_control : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_control_without_non_ascii_is_control __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_hex_value_is_a_digit (__kayo_hooks : __KayoHooks) (b : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_hex_value b)); pure (decide (__k_cmp_0 >= (0 : Int)))); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_hex_value b)); pure (decide (__k_cmp_2 <= (15 : Int)))) else pure false)

def law_hex_value_is_a_digit : Prop :=
  ∀ (b : Int), __kayo_law_hex_value_is_a_digit __KayoHooks.empty b = Outcome.ok true

def __kayo_law_utf8_width_advances (__kayo_hooks : __KayoHooks) (b : Int) : Outcome Bool :=
  (if (decide ((__kayo_fn_utf8_width b) >= (1 : UInt64))) then (pure (decide ((__kayo_fn_utf8_width b) <= (4 : UInt64)))) else pure false)

def law_utf8_width_advances : Prop :=
  ∀ (b : Int), __kayo_law_utf8_width_advances __KayoHooks.empty b = Outcome.ok true

def __kayo_law_escape_width_advances (__kayo_hooks : __KayoHooks) (k : Int) : Outcome Bool :=
  (if (decide ((__kayo_fn_escape_width k) >= (2 : UInt64))) then (pure (decide ((__kayo_fn_escape_width k) <= (10 : UInt64)))) else pure false)

def law_escape_width_advances : Prop :=
  ∀ (k : Int), __kayo_law_escape_width_advances __KayoHooks.empty k = Outcome.ok true

def __kayo_law_priority_default_is_fifty_or_owise (__kayo_hooks : __KayoHooks) (ow : Bool) : Outcome Bool :=
  (do let __k_sc_0 ← (if ow then (pure ((__kayo_fn_default_priority ow) == (200 : Int))) else pure true); if __k_sc_0 then (if (!ow) then (pure ((__kayo_fn_default_priority ow) == (50 : Int))) else pure true) else pure false)

def law_priority_default_is_fifty_or_owise : Prop :=
  ∀ (ow : Bool), __kayo_law_priority_default_is_fifty_or_owise __KayoHooks.empty ow = Outcome.ok true

def __kayo_law_least_candidate_is_a_lower_bound (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide ((__kayo_fn_least_candidate n) <= (200 : Int))) then (pure (decide ((__kayo_fn_least_candidate n) <= n))) else pure false); if __k_sc_0 then (if ((__kayo_fn_least_candidate n) == n) then pure true else (pure ((__kayo_fn_least_candidate n) == (200 : Int)))) else pure false)

def law_least_candidate_is_a_lower_bound : Prop :=
  ∀ (n : Int), __kayo_law_least_candidate_is_a_lower_bound __KayoHooks.empty n = Outcome.ok true

def __kayo_law_int_cmp_is_antisymmetric (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_int_cmp a b)); let __k_cmp_2 ← (do let __k_b_1 ← (KayoLift.kLift (__kayo_checked_int_cmp b a)); KayoLift.kLift (KayoInt.kSub (0 : Int) __k_b_1)); pure (__k_cmp_0 == __k_cmp_2))

def law_int_cmp_is_antisymmetric : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_int_cmp_is_antisymmetric __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_int_cmp_is_zero_exactly_at_equal (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_int_cmp a b)); pure (__k_cmp_0 == (0 : Int))); pure (__k_cmp_1 == (a == b)))

def law_int_cmp_is_zero_exactly_at_equal : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_int_cmp_is_zero_exactly_at_equal __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_int_cmp_is_negative_exactly_below (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_int_cmp a b)); pure (decide (__k_cmp_0 < (0 : Int)))); pure (__k_cmp_1 == (decide (a < b))))

def law_int_cmp_is_negative_exactly_below : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_int_cmp_is_negative_exactly_below __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_then_defers_only_on_a_tie (__kayo_hooks : __KayoHooks) (c : Int) (n : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (c == (0 : Int)) then (pure ((__kayo_fn_then c n) == n)) else pure true); if __k_sc_0 then (if (c != (0 : Int)) then (pure ((__kayo_fn_then c n) == c)) else pure true) else pure false)

def law_then_defers_only_on_a_tie : Prop :=
  ∀ (c : Int) (n : Int), __kayo_law_then_defers_only_on_a_tie __KayoHooks.empty c n = Outcome.ok true

def __kayo_law_int_not_is_an_involution_that_flips_sign (__kayo_hooks : __KayoHooks) (a : Int) : Outcome Bool :=
  (do let __k_sc_2 ← (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_int_not a)); KayoLift.kLift (__kayo_checked_int_not __k_arg_0)); pure (__k_cmp_1 == a)); if __k_sc_2 then (do let __k_cmp_4 ← (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_int_not a)); pure (decide (__k_cmp_3 < (0 : Int)))); pure (__k_cmp_4 == (decide (a >= (0 : Int))))) else pure false)

def law_int_not_is_an_involution_that_flips_sign : Prop :=
  ∀ (a : Int), __kayo_law_int_not_is_an_involution_that_flips_sign __KayoHooks.empty a = Outcome.ok true

def __kayo_law_int_min_and_max_partition_their_operands (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_2 ← (if (decide ((__kayo_fn_int_min a b) <= (__kayo_fn_int_max a b))) then (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kAdd (__kayo_fn_int_min a b) (__kayo_fn_int_max a b))); let __k_cmp_1 ← (KayoLift.kLift (KayoInt.kAdd a b)); pure (__k_cmp_0 == __k_cmp_1)) else pure false); if __k_sc_2 then (if ((__kayo_fn_int_min a b) == a) then pure true else (pure ((__kayo_fn_int_min a b) == b))) else pure false)

def law_int_min_and_max_partition_their_operands : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_int_min_and_max_partition_their_operands __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_int_abs_is_a_nonnegative_magnitude (__kayo_hooks : __KayoHooks) (a : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_int_abs a)); pure (decide (__k_cmp_0 >= (0 : Int)))); if __k_sc_1 then (do let __k_sc_3 ← (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_int_abs a)); pure (__k_cmp_2 == a)); if __k_sc_3 then pure true else (do let __k_cmp_4 ← (KayoLift.kLift (__kayo_checked_int_abs a)); let __k_cmp_5 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) a)); pure (__k_cmp_4 == __k_cmp_5))) else pure false)

def law_int_abs_is_a_nonnegative_magnitude : Prop :=
  ∀ (a : Int), __kayo_law_int_abs_is_a_nonnegative_magnitude __KayoHooks.empty a = Outcome.ok true

def __kayo_law_euclidean_division_has_a_nonnegative_remainder (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (if (b != (0 : Int)) then (do let __k_sc_6 ← (do let __k_sc_4 ← (do let __k_cmp_3 ← (do let __k_a_1 ← (do let __k_a_0 ← (KayoLift.kLift (__kayo_checked_int_ediv a b)); KayoLift.kLift (KayoInt.kMul __k_a_0 b)); let __k_b_2 ← (KayoLift.kLift (__kayo_checked_int_emod a b)); KayoLift.kLift (KayoInt.kAdd __k_a_1 __k_b_2)); pure (__k_cmp_3 == a)); if __k_sc_4 then (do let __k_cmp_5 ← (KayoLift.kLift (__kayo_checked_int_emod a b)); pure (decide (__k_cmp_5 >= (0 : Int)))) else pure false); if __k_sc_6 then (do let __k_cmp_7 ← (KayoLift.kLift (__kayo_checked_int_emod a b)); let __k_cmp_8 ← (KayoLift.kLift (__kayo_checked_int_abs b)); pure (decide (__k_cmp_7 < __k_cmp_8))) else pure false) else pure true)

def law_euclidean_division_has_a_nonnegative_remainder : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_euclidean_division_has_a_nonnegative_remainder __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_truncated_division_remainder_follows_the_dividend (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (if (b != (0 : Int)) then (do let __k_sc_8 ← (do let __k_sc_4 ← (do let __k_cmp_3 ← (do let __k_a_1 ← (do let __k_a_0 ← (KayoLift.kLift (__kayo_checked_int_tdiv a b)); KayoLift.kLift (KayoInt.kMul __k_a_0 b)); let __k_b_2 ← (KayoLift.kLift (__kayo_checked_int_tmod a b)); KayoLift.kLift (KayoInt.kAdd __k_a_1 __k_b_2)); pure (__k_cmp_3 == a)); if __k_sc_4 then (do let __k_cmp_6 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_checked_int_tmod a b)); KayoLift.kLift (__kayo_checked_int_abs __k_arg_5)); let __k_cmp_7 ← (KayoLift.kLift (__kayo_checked_int_abs b)); pure (decide (__k_cmp_6 < __k_cmp_7))) else pure false); if __k_sc_8 then (do let __k_sc_10 ← (do let __k_cmp_9 ← (KayoLift.kLift (__kayo_checked_int_tmod a b)); pure (__k_cmp_9 == (0 : Int))); if __k_sc_10 then pure true else (do let __k_cmp_12 ← (do let __k_cmp_11 ← (KayoLift.kLift (__kayo_checked_int_tmod a b)); pure (decide (__k_cmp_11 > (0 : Int)))); pure (__k_cmp_12 == (decide (a > (0 : Int)))))) else pure false) else pure true)

def law_truncated_division_remainder_follows_the_dividend : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_truncated_division_remainder_follows_the_dividend __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_fdiv_is_the_floor_quotient (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (if (decide (b > (0 : Int))) then (do let __k_sc_2 ← (do let __k_cmp_1 ← (do let __k_a_0 ← (KayoLift.kLift (__kayo_checked_fdiv a b)); KayoLift.kLift (KayoInt.kMul __k_a_0 b)); pure (decide (__k_cmp_1 <= a))); if __k_sc_2 then (do let __k_cmp_5 ← (do let __k_b_4 ← (do let __k_a_3 ← (KayoLift.kLift (__kayo_checked_fdiv a b)); KayoLift.kLift (KayoInt.kMul __k_a_3 b)); KayoLift.kLift (KayoInt.kSub a __k_b_4)); pure (decide (__k_cmp_5 < b))) else pure false) else pure true)

def law_fdiv_is_the_floor_quotient : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_fdiv_is_the_floor_quotient __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_to_nat_clamps_at_zero (__kayo_hooks : __KayoHooks) (a : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide ((__kayo_fn_to_nat a) >= (0 : Int))) then (pure (decide ((__kayo_fn_to_nat a) >= a))) else pure false); if __k_sc_0 then (if ((__kayo_fn_to_nat a) == (0 : Int)) then pure true else (pure ((__kayo_fn_to_nat a) == a))) else pure false)

def law_to_nat_clamps_at_zero : Prop :=
  ∀ (a : Int), __kayo_law_to_nat_clamps_at_zero __KayoHooks.empty a = Outcome.ok true

def __kayo_law_mint_signed_reading_is_negative_exactly_above_half (__kayo_hooks : __KayoHooks) (x : Int) (h : Int) : Outcome Bool :=
  (do let __k_sc_2 ← (do let __k_sc_0 ← (if (decide (h > (0 : Int))) then (pure (decide (x >= (0 : Int)))) else pure false); if __k_sc_0 then (do let __k_cmp_1 ← (KayoLift.kLift (KayoInt.kMul (2 : Int) h)); pure (decide (x < __k_cmp_1))) else pure false); if __k_sc_2 then (do let __k_sc_5 ← (do let __k_cmp_4 ← (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_mint_signed_of x h)); pure (decide (__k_cmp_3 < (0 : Int)))); pure (__k_cmp_4 == (decide (x >= h)))); if __k_sc_5 then (do let __k_sc_7 ← (do let __k_cmp_6 ← (KayoLift.kLift (__kayo_checked_mint_signed_of x h)); pure (__k_cmp_6 == x)); if __k_sc_7 then pure true else (do let __k_cmp_8 ← (KayoLift.kLift (__kayo_checked_mint_signed_of x h)); let __k_cmp_10 ← (do let __k_b_9 ← (KayoLift.kLift (KayoInt.kMul (2 : Int) h)); KayoLift.kLift (KayoInt.kSub x __k_b_9)); pure (__k_cmp_8 == __k_cmp_10))) else pure false) else pure true)

def law_mint_signed_reading_is_negative_exactly_above_half : Prop :=
  ∀ (x : Int) (h : Int), __kayo_law_mint_signed_reading_is_negative_exactly_above_half __KayoHooks.empty x h = Outcome.ok true

def __kayo_law_json_digit_is_decimal_ascii (__kayo_hooks : __KayoHooks) (c : Int) : Outcome Bool :=
  (do let __k_cmp_0 ← (if (decide (c >= (48 : Int))) then (pure (decide (c <= (57 : Int)))) else pure false); pure ((__kayo_fn_digit c) == __k_cmp_0))

def law_json_digit_is_decimal_ascii : Prop :=
  ∀ (c : Int), __kayo_law_json_digit_is_decimal_ascii __KayoHooks.empty c = Outcome.ok true

def __kayo_law_rangemap_cut_never_widens (__kayo_hooks : __KayoHooks) (lo : Int) (hi : Int) (i : Int) (j : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide ((__kayo_fn_int_min hi i) <= hi)) then (pure (decide ((__kayo_fn_int_min hi i) <= i))) else pure false); if __k_sc_0 then (pure (decide ((__kayo_fn_int_max lo j) >= lo))) else pure false); if __k_sc_1 then (pure (decide ((__kayo_fn_int_max lo j) >= j))) else pure false)

def law_rangemap_cut_never_widens : Prop :=
  ∀ (lo : Int) (hi : Int) (i : Int) (j : Int), __kayo_law_rangemap_cut_never_widens __KayoHooks.empty lo hi i j = Outcome.ok true

def __kayo_law_rangemap_nested_span_meets (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) (c : Int) (d : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (a <= c)) then (pure (decide (d <= b))) else pure false); if __k_sc_0 then (pure (decide (c < d))) else pure false); if __k_sc_1 then (pure (!(__kayo_fn_span_apart a b c d))) else pure true)

def law_rangemap_nested_span_meets : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (d : Int), __kayo_law_rangemap_nested_span_meets __KayoHooks.empty a b c d = Outcome.ok true

def __kayo_law_division_reconstructs_at_every_divisor (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_4 ← (do let __k_cmp_3 ← (do let __k_a_1 ← (do let __k_a_0 ← (KayoLift.kLift (__kayo_checked_int_ediv a b)); KayoLift.kLift (KayoInt.kMul __k_a_0 b)); let __k_b_2 ← (KayoLift.kLift (__kayo_checked_int_emod a b)); KayoLift.kLift (KayoInt.kAdd __k_a_1 __k_b_2)); pure (__k_cmp_3 == a)); if __k_sc_4 then (do let __k_cmp_8 ← (do let __k_a_6 ← (do let __k_a_5 ← (KayoLift.kLift (__kayo_checked_int_tdiv a b)); KayoLift.kLift (KayoInt.kMul __k_a_5 b)); let __k_b_7 ← (KayoLift.kLift (__kayo_checked_int_tmod a b)); KayoLift.kLift (KayoInt.kAdd __k_a_6 __k_b_7)); pure (__k_cmp_8 == a)) else pure false)

def law_division_reconstructs_at_every_divisor : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_division_reconstructs_at_every_divisor __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_division_by_zero_is_total (__kayo_hooks : __KayoHooks) (a : Int) : Outcome Bool :=
  (do let __k_sc_5 ← (do let __k_sc_3 ← (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_int_ediv a (0 : Int))); pure (__k_cmp_0 == (0 : Int))); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_int_tdiv a (0 : Int))); pure (__k_cmp_2 == (0 : Int))) else pure false); if __k_sc_3 then (do let __k_cmp_4 ← (KayoLift.kLift (__kayo_checked_int_emod a (0 : Int))); pure (__k_cmp_4 == a)) else pure false); if __k_sc_5 then (do let __k_cmp_6 ← (KayoLift.kLift (__kayo_checked_int_tmod a (0 : Int))); pure (__k_cmp_6 == a)) else pure false)

def law_division_by_zero_is_total : Prop :=
  ∀ (a : Int), __kayo_law_division_by_zero_is_total __KayoHooks.empty a = Outcome.ok true

def __kayo_law_truncated_division_negates_with_the_dividend (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_4 ← (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) a)); KayoLift.kLift (__kayo_checked_int_tdiv __k_arg_0 b)); let __k_cmp_3 ← (do let __k_b_2 ← (KayoLift.kLift (__kayo_checked_int_tdiv a b)); KayoLift.kLift (KayoInt.kSub (0 : Int) __k_b_2)); pure (__k_cmp_1 == __k_cmp_3)); if __k_sc_4 then (do let __k_cmp_6 ← (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) a)); KayoLift.kLift (__kayo_checked_int_tmod __k_arg_5 b)); let __k_cmp_8 ← (do let __k_b_7 ← (KayoLift.kLift (__kayo_checked_int_tmod a b)); KayoLift.kLift (KayoInt.kSub (0 : Int) __k_b_7)); pure (__k_cmp_6 == __k_cmp_8)) else pure false)

def law_truncated_division_negates_with_the_dividend : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_truncated_division_negates_with_the_dividend __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_euclidean_remainder_ignores_the_divisor_sign (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) b)); KayoLift.kLift (__kayo_checked_int_emod a __k_arg_0)); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_int_emod a b)); pure (__k_cmp_1 == __k_cmp_2))

def law_euclidean_remainder_ignores_the_divisor_sign : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_euclidean_remainder_ignores_the_divisor_sign __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_divisions_agree_on_nonnegative_dividends (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (a >= (0 : Int))) then (pure (b != (0 : Int))) else pure false); if __k_sc_0 then (do let __k_sc_3 ← (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_checked_int_ediv a b)); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_int_tdiv a b)); pure (__k_cmp_1 == __k_cmp_2)); if __k_sc_3 then (do let __k_cmp_4 ← (KayoLift.kLift (__kayo_checked_int_emod a b)); let __k_cmp_5 ← (KayoLift.kLift (__kayo_checked_int_tmod a b)); pure (__k_cmp_4 == __k_cmp_5)) else pure false) else pure true)

def law_divisions_agree_on_nonnegative_dividends : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_divisions_agree_on_nonnegative_dividends __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_int_not_reverses_order (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_cmp_2 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_int_not a)); let __k_cmp_1 ← (KayoLift.kLift (__kayo_checked_int_not b)); pure (decide (__k_cmp_0 < __k_cmp_1))); pure (__k_cmp_2 == (decide (b < a))))

def law_int_not_reverses_order : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_int_not_reverses_order __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_int_min_is_dual_to_max (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_int_not (__kayo_fn_int_min a b))); let __k_cmp_3 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_checked_int_not a)); let __k_arg_2 ← (KayoLift.kLift (__kayo_checked_int_not b)); pure (__kayo_fn_int_max __k_arg_1 __k_arg_2)); pure (__k_cmp_0 == __k_cmp_3)); if __k_sc_4 then (pure ((__kayo_fn_int_min a b) == (__kayo_fn_int_min b a))) else pure false); if __k_sc_5 then (pure ((__kayo_fn_int_max a b) == (__kayo_fn_int_max b a))) else pure false)

def law_int_min_is_dual_to_max : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_int_min_is_dual_to_max __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_priority_candidate_is_monotone (__kayo_hooks : __KayoHooks) (m : Int) (n : Int) : Outcome Bool :=
  (if (decide (m <= n)) then (if (decide ((__kayo_fn_least_candidate m) <= (__kayo_fn_least_candidate n))) then (pure ((__kayo_fn_least_candidate (__kayo_fn_least_candidate n)) == (__kayo_fn_least_candidate n))) else pure false) else pure true)

def law_priority_candidate_is_monotone : Prop :=
  ∀ (m : Int) (n : Int), __kayo_law_priority_candidate_is_monotone __KayoHooks.empty m n = Outcome.ok true

def __kayo_law_reading_source_is_exact (__kayo_hooks : __KayoHooks) (m : Bool) (g : Bool) (h : Bool) : Outcome Bool :=
  (do let __k_sc_2 ← (do let __k_cmp_1 ← (if (!g) then (do let __k_nb_0 ← (if m then (pure h) else pure false); pure (!__k_nb_0)) else pure false); pure (((__kayo_fn_reading_source m g h) == SOURCE_ABSENT) == __k_cmp_1)); if __k_sc_2 then (pure (((__kayo_fn_reading_source m g h) == SOURCE_GIVEN) == g)) else pure false)

def law_reading_source_is_exact : Prop :=
  ∀ (m : Bool) (g : Bool) (h : Bool), __kayo_law_reading_source_is_exact __KayoHooks.empty m g h = Outcome.ok true

def __kayo_law_fault_worst_is_the_least_upper_bound (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) (c : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (a <= c)) then (pure (decide (b <= c))) else pure false); if __k_sc_0 then (pure (decide ((__kayo_fn_int_max a b) <= c))) else pure true)

def law_fault_worst_is_the_least_upper_bound : Prop :=
  ∀ (a : Int) (b : Int) (c : Int), __kayo_law_fault_worst_is_the_least_upper_bound __KayoHooks.empty a b c = Outcome.ok true

def __kayo_law_lexicographic_order_is_exact (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) (c : Int) (d : Int) : Outcome Bool :=
  (do let __k_cmp_3 ← (do let __k_cmp_2 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_int_cmp a c)); let __k_arg_1 ← (KayoLift.kLift (__kayo_checked_int_cmp b d)); pure (__kayo_fn_then __k_arg_0 __k_arg_1)); pure (decide (__k_cmp_2 < (0 : Int)))); let __k_cmp_4 ← (if (decide (a < c)) then pure true else (if (a == c) then (pure (decide (b < d))) else pure false)); pure (__k_cmp_3 == __k_cmp_4))

def law_lexicographic_order_is_exact : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (d : Int), __kayo_law_lexicographic_order_is_exact __KayoHooks.empty a b c d = Outcome.ok true

def __kayo_law_utf8_width_thresholds (__kayo_hooks : __KayoHooks) (b : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if ((decide ((__kayo_fn_utf8_width b) >= (2 : UInt64))) == (decide (b >= (192 : Int)))) then (pure ((decide ((__kayo_fn_utf8_width b) >= (3 : UInt64))) == (decide (b >= (224 : Int))))) else pure false); if __k_sc_0 then (pure (((__kayo_fn_utf8_width b) == (4 : UInt64)) == (decide (b >= (240 : Int))))) else pure false)

def law_utf8_width_thresholds : Prop :=
  ∀ (b : Int), __kayo_law_utf8_width_thresholds __KayoHooks.empty b = Outcome.ok true

def __kayo_law_escape_width_is_exact (__kayo_hooks : __KayoHooks) (k : Int) : Outcome Bool :=
  (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_cmp_2 ← (do let __k_nb_1 ← (do let __k_sc_0 ← (if (k == (120 : Int)) then pure true else (pure (k == (117 : Int)))); if __k_sc_0 then pure true else (pure (k == (85 : Int)))); pure (!__k_nb_1)); pure (((__kayo_fn_escape_width k) == (2 : UInt64)) == __k_cmp_2)); if __k_sc_3 then (pure ((__kayo_fn_escape_width (120 : Int)) == (4 : UInt64))) else pure false); if __k_sc_4 then (pure ((__kayo_fn_escape_width (117 : Int)) == (6 : UInt64))) else pure false); if __k_sc_5 then (pure ((__kayo_fn_escape_width (85 : Int)) == (10 : UInt64))) else pure false)

def law_escape_width_is_exact : Prop :=
  ∀ (k : Int), __kayo_law_escape_width_is_exact __KayoHooks.empty k = Outcome.ok true

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_as_0 ← (do let __k_arg_1 ← (__kayo_fn_eval_kore_source (__kayo_fn_def_with "")); pure (__kayo_fn_is_ok __k_arg_1 "valid-def")); if __k_as_0 then (do let __k_as_2 ← (do let __k_arg_3 ← (__kayo_fn_check_kore_source (__kayo_fn_def_with "")); pure (__kayo_fn_is_ok __k_arg_3 "ok")); if __k_as_2 then (pure true) else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed")
  kayoFormatOutcome res


end KayoSpec
