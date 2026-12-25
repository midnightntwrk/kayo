import RegexSpec.Main

open KayoSpec KayoSpec.RegexSpec
namespace RegexProofs

theorem word_byte_is_ascii : law_word_byte_is_ascii := by
  intro b
  revert b
  decide

theorem escapeable_excludes_alnum : law_escapeable_excludes_alnum := by
  intro b
  revert b
  decide

theorem hex_nibble_in_range : law_hex_nibble_in_range := by
  intro b
  revert b
  decide

theorem escapeable_rejects_angle_brackets : law_escapeable_rejects_angle_brackets := by
  intro b
  revert b
  decide

theorem star_idempotent (r : Re) :
    __kayo_fn_re_mk_star (__kayo_fn_re_mk_star r) = __kayo_fn_re_mk_star r := by
  cases r <;> rfl

theorem seq_eps_left (r : Re) :
    __kayo_fn_re_mk_seq .Eps r = r := rfl

theorem seq_eps_right (r : Re) :
    __kayo_fn_re_mk_seq r .Eps = r := by
  cases r <;> rfl

theorem seq_empty_left (r : Re) :
    __kayo_fn_re_mk_seq .Empty r = .Empty := rfl

theorem seq_empty_right (r : Re) :
    __kayo_fn_re_mk_seq r .Empty = .Empty := by
  cases r <;> rfl

theorem alt_empty_left (r : Re) :
    __kayo_fn_re_mk_alt .Empty r = r := rfl

theorem alt_empty_right (r : Re) :
    __kayo_fn_re_mk_alt r .Empty = r := by
  cases r <;> rfl

theorem re_parse_empty_none :
    __kayo_fn_re_parse "" = .ok .none := rfl

private theorem cmp_u8_refl (a : UInt8) : KayoCmp.kCmp a a = .eq := by
  change compare a a = .eq
  simp [compare, compareOfLessAndEq]

private theorem cmp_u64_refl (a : UInt64) : KayoCmp.kCmp a a = .eq := by
  change compare a a = .eq
  simp [compare, compareOfLessAndEq]

private theorem cmp_bool_refl (a : Bool) : KayoCmp.kCmp a a = .eq := by
  cases a <;> rfl

private theorem cmp_prod_refl {α β : Type} [KayoCmp α] [KayoCmp β]
    (ha : ∀ a : α, KayoCmp.kCmp a a = .eq) (hb : ∀ b : β, KayoCmp.kCmp b b = .eq)
    (p : α × β) : KayoCmp.kCmp p p = .eq := by
  rcases p with ⟨a, b⟩
  change (match KayoCmp.kCmp a a with | .eq => KayoCmp.kCmp b b | o => o) = .eq
  rw [ha a, hb b]

private theorem cmp_list_refl {α : Type} [KayoCmp α]
    (ha : ∀ a : α, KayoCmp.kCmp a a = .eq) : ∀ xs : List α, KayoCmp.kCmp xs xs = .eq
  | [] => rfl
  | x :: xs => by
    change (match KayoCmp.kCmp x x with | .eq => KayoCmp.kCmp xs xs | o => o) = .eq
    rw [ha x, cmp_list_refl ha xs]

private theorem cmp_option_refl {α : Type} [KayoCmp α]
    (ha : ∀ a : α, KayoCmp.kCmp a a = .eq) : ∀ x : Option α, KayoCmp.kCmp x x = .eq
  | none => rfl
  | some a => ha a

private theorem cmp_re_refl (x : Re) : __kayo_cmp_Re x x = .eq := by
  induction x with
  | Empty | Eps | Utf8Mb | StartAnchor | EndAnchor => rfl
  | Byte c => exact cmp_u8_refl c
  | Class neg rs =>
    simp only [__kayo_cmp_Re, cmp_bool_refl, cmp_list_refl (cmp_prod_refl cmp_u8_refl cmp_u8_refl)]
  | Utf8MbExcept excl =>
    simp only [__kayo_cmp_Re, cmp_list_refl (cmp_list_refl cmp_u8_refl)]
  | Utf8Ws ws | WordBoundary ws =>
    simp only [__kayo_cmp_Re, cmp_bool_refl]
  | Utf8Tail lo hi more =>
    simp only [__kayo_cmp_Re, cmp_u8_refl]
  | Utf8TailExcept lo hi more excl =>
    simp only [__kayo_cmp_Re, cmp_u8_refl, cmp_list_refl (cmp_list_refl cmp_u8_refl)]
  | Seq a b iha ihb | Alt a b iha ihb =>
    simp only [__kayo_cmp_Re, iha, ihb]
  | Star a iha | Plus a iha =>
    simp only [__kayo_cmp_Re, iha]
  | Rep a lo hi iha =>
    simp only [__kayo_cmp_Re, iha, cmp_u64_refl, cmp_option_refl cmp_u64_refl]

private theorem re_beq_refl (x : Re) : (x == x) = true := by
  simp [BEq.beq, cmp_re_refl]

theorem plus_idempotent (r : Re) :
    __kayo_fn_re_mk_plus (__kayo_fn_re_mk_plus r) = __kayo_fn_re_mk_plus r := by
  cases r <;> rfl

theorem star_plus_absorbs (r : Re) :
    __kayo_fn_re_mk_star (__kayo_fn_re_mk_plus r) = __kayo_fn_re_mk_star r := by
  cases r <;> rfl

theorem plus_star_absorbs (r : Re) :
    __kayo_fn_re_mk_plus (__kayo_fn_re_mk_star r) = __kayo_fn_re_mk_star r := by
  cases r <;> rfl

theorem alt_idempotent (r : Re) :
    __kayo_fn_re_mk_alt r r = r := by
  cases r <;> simp [__kayo_fn_re_mk_alt, re_beq_refl]

theorem law_word_byte_is_ascii : KayoSpec.RegexSpec.law_word_byte_is_ascii := word_byte_is_ascii
theorem law_escapeable_excludes_alnum : KayoSpec.RegexSpec.law_escapeable_excludes_alnum := escapeable_excludes_alnum
theorem law_hex_nibble_in_range : KayoSpec.RegexSpec.law_hex_nibble_in_range := hex_nibble_in_range
theorem law_escapeable_rejects_angle_brackets : KayoSpec.RegexSpec.law_escapeable_rejects_angle_brackets := escapeable_rejects_angle_brackets

theorem law_escapeable_is_ascii : KayoSpec.RegexSpec.law_escapeable_is_ascii := by
  intro b; revert b; decide

theorem law_word_byte_escapeable_iff_underscore : KayoSpec.RegexSpec.law_word_byte_escapeable_iff_underscore := by
  intro b; revert b; decide

theorem law_hex_nibble_upper_lower_eq : KayoSpec.RegexSpec.law_hex_nibble_upper_lower_eq := by
  intro b; revert b; decide

theorem law_hex_nibble_digit_exact : KayoSpec.RegexSpec.law_hex_nibble_digit_exact := by
  intro b; revert b; decide

theorem law_hex_nibble_rejects_non_ascii : KayoSpec.RegexSpec.law_hex_nibble_rejects_non_ascii := by
  intro b; revert b; decide

theorem law_class_match_empty_neg : KayoSpec.RegexSpec.law_class_match_empty_neg := by
  intro neg b
  cases neg <;> rfl

theorem law_class_match_single_range_complement : KayoSpec.RegexSpec.law_class_match_single_range_complement := by
  intro b lo hi
  simp only [__kayo_law_class_match_single_range_complement, __kayo_fn_re_class_match,
    __kayo_fn_re_byte_in_ranges, KayoLift.kLift, pure, Bind.bind, Outcome.bind, KayoRes.bind]
  cases decide (b ≥ lo) <;> cases decide (b ≤ hi) <;> simp

theorem law_star_idempotent : KayoSpec.RegexSpec.law_star_idempotent := by
  intro r; simp [__kayo_law_star_idempotent, star_idempotent, re_beq_refl]; rfl

theorem law_plus_idempotent : KayoSpec.RegexSpec.law_plus_idempotent := by
  intro r; simp [__kayo_law_plus_idempotent, plus_idempotent, re_beq_refl]; rfl

theorem law_star_plus_absorbs : KayoSpec.RegexSpec.law_star_plus_absorbs := by
  intro r; simp [__kayo_law_star_plus_absorbs, star_plus_absorbs, re_beq_refl]; rfl

theorem law_plus_star_absorbs : KayoSpec.RegexSpec.law_plus_star_absorbs := by
  intro r; simp [__kayo_law_plus_star_absorbs, plus_star_absorbs, re_beq_refl]; rfl

theorem law_seq_eps_left : KayoSpec.RegexSpec.law_seq_eps_left := by
  intro r; simp [__kayo_law_seq_eps_left, seq_eps_left, re_beq_refl]; rfl

theorem law_seq_eps_right : KayoSpec.RegexSpec.law_seq_eps_right := by
  intro r; simp [__kayo_law_seq_eps_right, seq_eps_right, re_beq_refl]; rfl

theorem law_seq_empty_left : KayoSpec.RegexSpec.law_seq_empty_left := by
  intro r; simp [__kayo_law_seq_empty_left, seq_empty_left]; rfl

theorem law_seq_empty_right : KayoSpec.RegexSpec.law_seq_empty_right := by
  intro r; simp [__kayo_law_seq_empty_right, seq_empty_right]; rfl

theorem law_alt_empty_left : KayoSpec.RegexSpec.law_alt_empty_left := by
  intro r; simp [__kayo_law_alt_empty_left, alt_empty_left, re_beq_refl]; rfl

theorem law_alt_empty_right : KayoSpec.RegexSpec.law_alt_empty_right := by
  intro r; simp [__kayo_law_alt_empty_right, alt_empty_right, re_beq_refl]; rfl

theorem law_alt_idempotent : KayoSpec.RegexSpec.law_alt_idempotent := by
  intro r; simp [__kayo_law_alt_idempotent, alt_idempotent, re_beq_refl]; rfl

end RegexProofs
