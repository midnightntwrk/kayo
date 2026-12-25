module
public import RegexSpec.Types
public import RegexSpec.Ast
public import RegexSpec.Syntax
public import RegexSpec.Regex

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.RegexSpec
def __kayo_fn_eval_stmts (ss : (List RegexStmt)) (acc : String) : Outcome (Except String String) :=
  (KayoBody.finish ((match ss with | [] => (pure (Except.ok acc)) | ((RegexStmt.Check pat_lit tok_lit) :: rest) => (let pat := (kayoStrUnescapeLit pat_lit); (let tok := (kayoStrUnescapeLit tok_lit); (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_re_parse_and_match pat tok)); KayoBody.err __k_tr_2); (let hit := __k_lv_3; (do let __k_lv_4 ← (if hit then (pure "T") else (pure "F")); (let ch := __k_lv_4; (KayoBody.lift (__kayo_fn_eval_stmts rest (KayoConcat.kConcat acc ch))))))))) | ((RegexStmt.Prefix pat_lit src_lit) :: rest) => (let pat := (kayoStrUnescapeLit pat_lit); (let src := (kayoStrUnescapeLit src_lit); (do let __k_lv_8 ← (do let __k_tr_7 ← (KayoBody.lift (__kayo_fn_re_longest_prefix pat src)); KayoBody.err __k_tr_7); (let n := __k_lv_8; (KayoBody.lift (__kayo_fn_eval_stmts rest (KayoConcat.kConcat (KayoConcat.kConcat acc (toString (n : UInt64))) ";"))))))) | ((RegexStmt.Valid pat_lit) :: rest) => (let pat := (kayoStrUnescapeLit pat_lit); (do let __k_lv_11 ← (do let __k_if_10 ← (KayoBody.lift (__kayo_fn_re_is_valid_token_regex pat)); if __k_if_10 then (pure "T") else (pure "F")); (let ch := __k_lv_11; (KayoBody.lift (__kayo_fn_eval_stmts rest (KayoConcat.kConcat acc ch)))))) | ((RegexStmt.Exact pat_lit tok_lit) :: rest) => (let pat := (kayoStrUnescapeLit pat_lit); (let tok := (kayoStrUnescapeLit tok_lit); (do let __k_lv_15 ← (do let __k_if_14 ← (KayoBody.lift (__kayo_fn_re_matches_exact pat tok)); if __k_if_14 then (pure "T") else (pure "F")); (let ch := __k_lv_15; (KayoBody.lift (__kayo_fn_eval_stmts rest (KayoConcat.kConcat acc ch)))))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_regex_case (src : String) : Outcome (Except String String) :=
  ((let __k_scrut_0 := (__kayo_fn_RegexCase_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some (RegexDoc.Doc ss)) => (KayoBody.lift (__kayo_fn_eval_stmts ss "")))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_law_word_byte_is_ascii (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (if (__kayo_fn_re_is_word_byte b) then (pure (decide (b < (128 : UInt8)))) else pure true)

def law_word_byte_is_ascii : Prop :=
  ∀ (b : UInt8), __kayo_law_word_byte_is_ascii __KayoHooks.empty b = Outcome.ok true

def __kayo_law_escapeable_excludes_alnum (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (if (__kayo_fn_re_is_escapeable_ascii b) then (do let __k_nb_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_sc_0 then pure true else (if (decide (b >= (65 : UInt8))) then (pure (decide (b <= (90 : UInt8)))) else pure false)); if __k_sc_1 then pure true else (if (decide (b >= (97 : UInt8))) then (pure (decide (b <= (122 : UInt8)))) else pure false)); pure (!__k_nb_2)) else pure true)

def law_escapeable_excludes_alnum : Prop :=
  ∀ (b : UInt8), __kayo_law_escapeable_excludes_alnum __KayoHooks.empty b = Outcome.ok true

def __kayo_law_hex_nibble_in_range (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_re_hex_nibble b)); (match __k_scrut_0 with | (Option.some n) => (pure (decide (n < (16 : UInt8)))) | Option.none => (pure true)))

def law_hex_nibble_in_range : Prop :=
  ∀ (b : UInt8), __kayo_law_hex_nibble_in_range __KayoHooks.empty b = Outcome.ok true

def __kayo_law_escapeable_rejects_angle_brackets (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (if (__kayo_fn_re_is_escapeable_ascii b) then (if (b != (60 : UInt8)) then (pure (b != (62 : UInt8))) else pure false) else pure true)

def law_escapeable_rejects_angle_brackets : Prop :=
  ∀ (b : UInt8), __kayo_law_escapeable_rejects_angle_brackets __KayoHooks.empty b = Outcome.ok true

def __kayo_law_escapeable_is_ascii (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (if (__kayo_fn_re_is_escapeable_ascii b) then (pure (decide (b < (128 : UInt8)))) else pure true)

def law_escapeable_is_ascii : Prop :=
  ∀ (b : UInt8), __kayo_law_escapeable_is_ascii __KayoHooks.empty b = Outcome.ok true

def __kayo_law_word_byte_escapeable_iff_underscore (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (do let __k_cmp_0 ← (if (__kayo_fn_re_is_word_byte b) then (pure (__kayo_fn_re_is_escapeable_ascii b)) else pure false); pure (__k_cmp_0 == (b == (95 : UInt8))))

def law_word_byte_escapeable_iff_underscore : Prop :=
  ∀ (b : UInt8), __kayo_law_word_byte_escapeable_iff_underscore __KayoHooks.empty b = Outcome.ok true

def __kayo_law_hex_nibble_upper_lower_eq (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (b >= (65 : UInt8))) then (pure (decide (b <= (70 : UInt8)))) else pure false); if __k_sc_0 then (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_fn_re_hex_nibble b)); let __k_cmp_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd b (32 : UInt8))); KayoLift.kLift (__kayo_fn_re_hex_nibble __k_arg_2)); pure (__k_cmp_1 == __k_cmp_3)) else pure true)

def law_hex_nibble_upper_lower_eq : Prop :=
  ∀ (b : UInt8), __kayo_law_hex_nibble_upper_lower_eq __KayoHooks.empty b = Outcome.ok true

def __kayo_law_hex_nibble_digit_exact (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_sc_0 then (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_fn_re_hex_nibble b)); let __k_cmp_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub b (48 : UInt8))); pure (Option.some __k_arg_2)); pure (__k_cmp_1 == __k_cmp_3)) else pure true)

def law_hex_nibble_digit_exact : Prop :=
  ∀ (b : UInt8), __kayo_law_hex_nibble_digit_exact __KayoHooks.empty b = Outcome.ok true

def __kayo_law_hex_nibble_rejects_non_ascii (__kayo_hooks : __KayoHooks) (b : UInt8) : Outcome Bool :=
  (if (decide (b >= (128 : UInt8))) then (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_re_hex_nibble b)); pure (__k_cmp_0 == Option.none)) else pure true)

def law_hex_nibble_rejects_non_ascii : Prop :=
  ∀ (b : UInt8), __kayo_law_hex_nibble_rejects_non_ascii __KayoHooks.empty b = Outcome.ok true

def __kayo_law_class_match_empty_neg (__kayo_hooks : __KayoHooks) (neg : Bool) (b : UInt8) : Outcome Bool :=
  (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_re_class_match neg ([] : List (UInt8 × UInt8)) b)); pure (__k_cmp_0 == neg))

def law_class_match_empty_neg : Prop :=
  ∀ (neg : Bool) (b : UInt8), __kayo_law_class_match_empty_neg __KayoHooks.empty neg b = Outcome.ok true

def __kayo_law_class_match_single_range_complement (__kayo_hooks : __KayoHooks) (b : UInt8) (lo : UInt8) (hi : UInt8) : Outcome Bool :=
  (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_re_class_match true [(lo, hi)] b)); let __k_cmp_2 ← (do let __k_nb_1 ← (KayoLift.kLift (__kayo_fn_re_class_match false [(lo, hi)] b)); pure (!__k_nb_1)); pure (__k_cmp_0 == __k_cmp_2))

def law_class_match_single_range_complement : Prop :=
  ∀ (b : UInt8) (lo : UInt8) (hi : UInt8), __kayo_law_class_match_single_range_complement __KayoHooks.empty b lo hi = Outcome.ok true

def __kayo_law_star_idempotent (__kayo_hooks : __KayoHooks) (r : Re) : Outcome Bool :=
  (pure ((__kayo_fn_re_mk_star (__kayo_fn_re_mk_star r)) == (__kayo_fn_re_mk_star r)))

def law_star_idempotent : Prop :=
  ∀ (r : Re), __kayo_law_star_idempotent __KayoHooks.empty r = Outcome.ok true

def __kayo_law_plus_idempotent (__kayo_hooks : __KayoHooks) (r : Re) : Outcome Bool :=
  (pure ((__kayo_fn_re_mk_plus (__kayo_fn_re_mk_plus r)) == (__kayo_fn_re_mk_plus r)))

def law_plus_idempotent : Prop :=
  ∀ (r : Re), __kayo_law_plus_idempotent __KayoHooks.empty r = Outcome.ok true

def __kayo_law_star_plus_absorbs (__kayo_hooks : __KayoHooks) (r : Re) : Outcome Bool :=
  (pure ((__kayo_fn_re_mk_star (__kayo_fn_re_mk_plus r)) == (__kayo_fn_re_mk_star r)))

def law_star_plus_absorbs : Prop :=
  ∀ (r : Re), __kayo_law_star_plus_absorbs __KayoHooks.empty r = Outcome.ok true

def __kayo_law_plus_star_absorbs (__kayo_hooks : __KayoHooks) (r : Re) : Outcome Bool :=
  (pure ((__kayo_fn_re_mk_plus (__kayo_fn_re_mk_star r)) == (__kayo_fn_re_mk_star r)))

def law_plus_star_absorbs : Prop :=
  ∀ (r : Re), __kayo_law_plus_star_absorbs __KayoHooks.empty r = Outcome.ok true

def __kayo_law_seq_eps_left (__kayo_hooks : __KayoHooks) (r : Re) : Outcome Bool :=
  (pure ((__kayo_fn_re_mk_seq Re.Eps r) == r))

def law_seq_eps_left : Prop :=
  ∀ (r : Re), __kayo_law_seq_eps_left __KayoHooks.empty r = Outcome.ok true

def __kayo_law_seq_eps_right (__kayo_hooks : __KayoHooks) (r : Re) : Outcome Bool :=
  (pure ((__kayo_fn_re_mk_seq r Re.Eps) == r))

def law_seq_eps_right : Prop :=
  ∀ (r : Re), __kayo_law_seq_eps_right __KayoHooks.empty r = Outcome.ok true

def __kayo_law_seq_empty_left (__kayo_hooks : __KayoHooks) (r : Re) : Outcome Bool :=
  (pure ((__kayo_fn_re_mk_seq Re.Empty r) == Re.Empty))

def law_seq_empty_left : Prop :=
  ∀ (r : Re), __kayo_law_seq_empty_left __KayoHooks.empty r = Outcome.ok true

def __kayo_law_seq_empty_right (__kayo_hooks : __KayoHooks) (r : Re) : Outcome Bool :=
  (pure ((__kayo_fn_re_mk_seq r Re.Empty) == Re.Empty))

def law_seq_empty_right : Prop :=
  ∀ (r : Re), __kayo_law_seq_empty_right __KayoHooks.empty r = Outcome.ok true

def __kayo_law_alt_empty_left (__kayo_hooks : __KayoHooks) (r : Re) : Outcome Bool :=
  (pure ((__kayo_fn_re_mk_alt Re.Empty r) == r))

def law_alt_empty_left : Prop :=
  ∀ (r : Re), __kayo_law_alt_empty_left __KayoHooks.empty r = Outcome.ok true

def __kayo_law_alt_empty_right (__kayo_hooks : __KayoHooks) (r : Re) : Outcome Bool :=
  (pure ((__kayo_fn_re_mk_alt r Re.Empty) == r))

def law_alt_empty_right : Prop :=
  ∀ (r : Re), __kayo_law_alt_empty_right __KayoHooks.empty r = Outcome.ok true

def __kayo_law_alt_idempotent (__kayo_hooks : __KayoHooks) (r : Re) : Outcome Bool :=
  (pure ((__kayo_fn_re_mk_alt r r) == r))

def law_alt_idempotent : Prop :=
  ∀ (r : Re), __kayo_law_alt_idempotent __KayoHooks.empty r = Outcome.ok true

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_as_0 ← (do let __k_cmp_1 ← (__kayo_fn_eval_regex_case "check \"(?i)[^k]\" \"K\""); pure (__k_cmp_1 == (Except.ok "F"))); if __k_as_0 then (do let __k_as_2 ← (do let __k_cmp_3 ← (__kayo_fn_eval_regex_case "check \"(?<n>a)b\" \"ab\""); pure (__k_cmp_3 == (Except.ok "T"))); if __k_as_2 then (do let __k_as_4 ← (do let __k_cmp_5 ← (__kayo_fn_eval_regex_case "prefix \"#[^\\n]*\" \"# hi\\nrest\""); pure (__k_cmp_5 == (Except.ok "4;"))); if __k_as_4 then (do let __k_as_6 ← (do let __k_cmp_7 ← (__kayo_fn_eval_regex_case "check \"\\p{L}\" \"a\""); pure (__k_cmp_7 == (Except.error "invalid-regex"))); if __k_as_6 then (do let __k_as_8 ← (do let __k_cmp_9 ← (__kayo_fn_eval_regex_case "bad syntax"); pure (__k_cmp_9 == (Except.error "parse-error"))); if __k_as_8 then (pure ()) else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed")
  kayoFormatOutcome res


end KayoSpec.RegexSpec
