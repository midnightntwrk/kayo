import Spec.Main

open KayoSpec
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

theorem law_word_byte_is_ascii : KayoSpec.law_word_byte_is_ascii := word_byte_is_ascii
theorem law_escapeable_excludes_alnum : KayoSpec.law_escapeable_excludes_alnum := escapeable_excludes_alnum
theorem law_hex_nibble_in_range : KayoSpec.law_hex_nibble_in_range := hex_nibble_in_range
theorem law_escapeable_rejects_angle_brackets : KayoSpec.law_escapeable_rejects_angle_brackets := escapeable_rejects_angle_brackets

end RegexProofs
