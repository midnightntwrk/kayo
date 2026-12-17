import KoreLean.Registry.Snapshot
import KoreLean.Registry.Correct

/-! A kernel certificate of consistency for the finite registry. The
    witness is independent of the default policy and never used by the
    interpreter to supply a missing choice. -/

namespace KoreLean.Registry

/-- Sufficient check for a duplicate-free list. A collision can only
    cause the certificate to fail. -/
private def fresh (seen : Nat) : List Nat → Bool
  | [] => true
  | n :: ns => !seen.testBit n && fresh (seen ||| (1 <<< n)) ns

private theorem fresh_sound {ns : List Nat} {seen : Nat} (h : fresh seen ns = true) :
    ns.Nodup ∧ ∀ n ∈ ns, seen.testBit n = false := by
  induction ns generalizing seen with
  | nil => simp
  | cons n ns ih =>
    rw [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨nd, unused⟩ := ih h.2
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨fun mem => ?_, nd⟩
      have bad := unused n mem
      simp [Nat.testBit_or, Nat.one_shiftLeft] at bad
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | mem
      · exact h.1
      · have bits := unused m mem
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at bits
        exact bits.1

/-- This finite projection is checked for collisions on the pinned keys.
    There is no assumption of injectivity on arbitrary strings. -/
private def slot (key : String) : Nat :=
  (key.toByteArray.data.toList.foldl (fun acc b => acc * 257 + b.toNat) 0) % 8194

private def keys := parameters.map (fun p => p.point.key)

/-- Evaluate the projection in blocks to bound peak kernel memory.
    The numerals are the output of mapping slot over keys. Each list
    is checked by reduction against the actual registry. -/
private theorem block0 : (keys.take 34).map slot = [
    6377, 4305, 1851, 2318, 595, 7995, 4367, 6602, 5894, 5857,
    1667, 1017, 2293, 4312, 3449, 7749, 5357, 4686, 1674, 2622,
    3527, 2315, 7412, 2263, 1672, 4096, 5216, 4781, 2524, 6829,
    3056, 6213, 3917, 1974] := by
  decide +kernel

private theorem block34 : ((keys.drop 34).take 34).map slot = [
    3319, 4734, 4075, 6432, 4511, 1214, 3302, 28, 1051, 5862,
    3894, 6513, 3471, 1128, 6712, 6143, 6160, 7513, 3126, 398,
    3457, 6562, 3587, 5338, 5787, 5252, 3933, 5797, 6752, 5,
    2458, 4074, 7940, 7913] := by
  decide +kernel

private theorem block68 : ((keys.drop 68).take 34).map slot = [
    3458, 1593, 2579, 4087, 50, 7893, 5179, 1525, 3505, 7334,
    1688, 6633, 7229, 643, 490, 4665, 6943, 8151, 3607, 1579,
    6963, 6865, 5364, 4078, 968, 3532, 899, 2453, 2400, 8113,
    418, 7800, 252, 7463] := by
  decide +kernel

private theorem block102 : ((keys.drop 102).take 34).map slot = [
    6244, 1400, 2792, 7772, 5090, 6359, 1004, 1724, 4708, 4247,
    8025, 6276, 6315, 1978, 3540, 5726, 4425, 645, 6628, 2407,
    5210, 2107, 335, 3931, 2046, 1018, 1677, 4407, 3592, 6208,
    5442, 102, 258, 3231] := by
  decide +kernel

private theorem block136 : (keys.drop 136).map slot = [
    3649, 7327, 4783, 4964, 6396, 6372, 734, 127, 2858, 131,
    7650, 3786, 5214, 1519, 5306, 6273, 2094, 7950, 5866, 2942,
    7971, 5949, 5173, 4335, 4251, 4923, 5947, 6595, 2859, 1322] := by
  decide +kernel

theorem distinct_keys : (parameters.map (fun p => p.point.key)).Nodup := by
  have ok : fresh 0 (keys.map slot) = true := by
    rw [← List.take_append_drop 34 keys, List.map_append, block0]
    rw [← List.take_append_drop 34 (keys.drop 34), List.map_append, block34, List.drop_drop]
    rw [← List.take_append_drop 34 (keys.drop 68), List.map_append, block68, List.drop_drop]
    rw [← List.take_append_drop 34 (keys.drop 102), List.map_append, block102, List.drop_drop]
    rw [block136]
    decide +kernel
  exact List.Pairwise.of_map slot (fun _ _ ne eq => ne (congrArg slot eq)) (fresh_sound ok).1

theorem populated : ∀ p ∈ parameters, p.alternatives ≠ [] := by
  have h : parameters.all (fun p => !p.alternatives.isEmpty) = true := by decide +kernel
  intro p hp
  simpa using List.all_eq_true.mp h p hp

/-- Existence of an assignment is a separate question from which
    assignment a particular run should consult. -/
theorem admissible_of_keys {ps : Table}
    (unique : (ps.map (fun p => p.point.key)).Nodup)
    (nonempty : ∀ p ∈ ps, p.alternatives ≠ []) : ∃ c, Admissible ps c := by
  let rs : Readings := ps.map (fun p => (p.point.key, p.alternatives.headD ""))
  have nd : (rs.map Prod.fst).Nodup := by
    unfold rs
    rw [List.map_map]
    exact unique
  refine ⟨fun k => (rs.lookup k).getD "", ?_⟩
  intro p hp
  have mem : (p.point.key, p.alternatives.headD "") ∈ rs := List.mem_map.mpr ⟨p,hp,rfl⟩
  apply List.mem_append_left
  change (rs.lookup p.point.key).getD "" ∈ p.alternatives
  rw [lookup_of_mem nd mem, Option.getD_some]
  have ne := nonempty p hp
  cases h : p.alternatives with
  | nil => contradiction
  | cons => exact .head _

theorem admits : ∃ c, Admissible parameters c :=
  admissible_of_keys distinct_keys populated

/-- Every legal partial assignment in the pinned registry extends to a
    semantic choice, including when some keys have instance policies. -/
theorem Valid.has_assignment {rs : Readings} (valid : Valid parameters rs) :
    ∃ c, ExtendsReadings c rs ∧ Admissible parameters c := by
  obtain ⟨base, ok⟩ := admits
  refine ⟨overlay rs base, valid.overlay_extends base, ?_⟩
  intro p hp
  unfold overlay
  cases eq : rs.lookup p.point.key with
  | none => exact ok p hp
  | some value =>
    obtain ⟨q, hq, same, alt⟩ := valid.2 _ (lookup_mem eq)
    obtain rfl := by_key distinct_keys hq hp same
    exact alt

end KoreLean.Registry
