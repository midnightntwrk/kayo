import Spec.Main

open KayoSpec
namespace VarintProofs

theorem hex_nibble_in_range : law_hex_nibble_in_range := by
  intro b
  revert b
  decide

theorem payload_fits_seven_bits : law_payload_fits_seven_bits := by
  intro b
  revert b
  decide

theorem continuation_bit_boundary : law_continuation_bit_boundary := by
  intro b
  revert b
  decide

theorem terminating_byte_unchanged : law_terminating_byte_unchanged := by
  intro b
  revert b
  decide

/-- info: 'VarintProofs.hex_nibble_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hex_nibble_in_range

/-- info: 'VarintProofs.payload_fits_seven_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms payload_fits_seven_bits

/-- info: 'VarintProofs.continuation_bit_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continuation_bit_boundary

/-- info: 'VarintProofs.terminating_byte_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminating_byte_unchanged

end VarintProofs
