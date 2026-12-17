import KoreLean.Registry.Types

namespace KoreLean.Registry

variable {ps : Table} {rs : Readings} {k v : String} {c : Choice}

theorem allows_iff : allows ps k v = true ↔ Allowed ps k v := by
  simp only [allows, Allowed, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.contains_iff_mem]

theorem accepts_iff : accepts ps rs = true ↔ Valid ps rs := by
  simp only [accepts, Valid, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, allows_iff]

theorem lookup_mem (eq : rs.lookup k = some v) : (k,v) ∈ rs := by
  obtain ⟨l, r, rfl, _⟩ := List.lookup_eq_some_iff.mp eq
  exact List.mem_append_right _ (.head _)

theorem lookup_of_mem (unique : (rs.map Prod.fst).Nodup) (mem : (k,v) ∈ rs) :
    rs.lookup k = some v := by
  induction rs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons pair tail ih =>
    obtain ⟨key, value⟩ := pair
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with eq | inside
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact List.lookup_cons_self
    · have ne : k ≠ key := fun eq =>
        unique.1 (List.mem_map.mpr ⟨(k,v), inside, eq⟩)
      have miss : (k == key) = false := Bool.eq_false_iff.mpr (fun he => ne (eq_of_beq he))
      rw [List.lookup_cons, miss]
      exact ih unique.2 inside

theorem Valid.lookup (h : Valid ps rs) : rs.lookup k = some v ↔ (k,v) ∈ rs :=
  ⟨lookup_mem, lookup_of_mem h.1⟩

theorem Valid.extension (h : Valid ps rs) :
    ExtendsReadings c rs ↔ ∀ key value, rs.lookup key = some value → c key = value :=
  ⟨fun e key value hv => e key value (lookup_mem hv),
   fun e key value hv => e key value (h.lookup.mpr hv)⟩

/-- Any two rows of a table whose keys are distinct are determined by
    their keys. This also applies to a list of explicit assignments. -/
theorem by_key {α β : Type} {key : α → β} {xs : List α} {a b : α}
    (unique : (xs.map key).Nodup) (ha : a ∈ xs) (hb : b ∈ xs)
    (keys : key a = key b) : a = b := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp ha with rfl | tailA
    · rcases List.mem_cons.mp hb with rfl | tailB
      · rfl
      · exact False.elim (unique.1 (List.mem_map.mpr ⟨_, tailB, keys.symm⟩))
    · rcases List.mem_cons.mp hb with rfl | tailB
      · exact False.elim (unique.1 (List.mem_map.mpr ⟨_, tailA, keys⟩))
      · exact ih unique.2 tailA tailB

theorem Valid.allowed_at (h : Valid ps rs) (ok : wellFormed ps = true)
    {p : Parameter} (hp : p ∈ ps) (eq : selected rs p.point = some v) :
    v ∈ p.values := by
  have mem : (p.point.key, v) ∈ rs := lookup_mem eq
  obtain ⟨q, hq, same, alt⟩ := h.2 _ mem
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at ok
  have equal := by_key ok.1.2 hq hp same
  subst q
  exact alt

/-- Complete a partial assignment relative to any admissible total
    assignment. This is a witness for the registry constraint only. -/
def overlay (rs : Readings) (base : Choice) : Choice :=
  fun key => (rs.lookup key).getD (base key)

theorem Valid.overlay_extends (h : Valid ps rs) (base : Choice) :
    ExtendsReadings (overlay rs base) rs := by
  intro key value hv
  simp only [overlay, lookup_of_mem h.1 hv, Option.getD_some]

theorem Valid.overlay_admissible (h : Valid ps rs) (ok : wellFormed ps = true)
    (base : Admissible ps c) : Admissible ps (overlay rs c) := by
  intro p hp
  unfold overlay
  cases eq : rs.lookup p.point.key with
  | none => exact base p hp
  | some value => exact h.allowed_at ok hp eq

theorem resolve_open {p : Parameter} {useDefaults : Bool}
    (unresolved : resolve p rs useDefaults = .openPoint p.point) :
    selected rs p.point = none := by
  cases eq : selected rs p.point with
  | none => rfl
  | some value => simp [resolve, eq] at unresolved

theorem withDefaults_explicit {ps : Table} (hv : rs.lookup k = some v) :
    (withDefaults ps rs).lookup k = some v := by
  simp only [withDefaults, List.lookup_append, hv, Option.or]

theorem withDefaults_fresh {ps : Table} (hv : rs.lookup k = none) :
    (withDefaults ps rs).lookup k = (executionDefaults ps).lookup k := by
  rw [withDefaults, List.lookup_append, hv]
  change ((executionDefaults ps).filter (fun kv => (rs.lookup kv.1).isNone)).lookup k =
    (executionDefaults ps).lookup k
  generalize executionDefaults ps = ds
  induction ds with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨key, x⟩ := pair
    by_cases same : k = key
    · subst key
      simp [hv]
    · have miss : (k == key) = false := Bool.eq_false_iff.mpr (fun he => same (eq_of_beq he))
      cases eq : rs.lookup key <;> simp [eq, List.lookup_cons, miss, ih]

end KoreLean.Registry
