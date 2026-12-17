import KoreLean.Registry.Correct

/-! Satisfiability of the actual model predicates. Registry.prepare is a
    separate input policy, which can reject repeated or unknown keys.
    Here repetitions must agree, and a key outside the registry is
    constrained only by the explicit assignments to that key. -/

namespace KoreLean.Registry

private def requested (rs : Readings) (k : String) : List String :=
  (rs.filter (fun kv => kv.1 == k)).map Prod.snd

private def domains (ps : Table) (k : String) : List (List String) :=
  (ps.filter (fun p => p.point.key == k)).map Parameter.values

private def feasible (values : List String) (sets : List (List String)) (v : String) : Bool :=
  values.all (fun a => v == a) && sets.all (fun domain => domain.contains v)

private def pick (ps : Table) (rs : Readings) (k : String) : Option String :=
  let values := requested rs k
  let sets := domains ps k
  (values ++ sets.flatten).find? (feasible values sets)

/-- An existential witness only. Do not fill unresolved user readings
    with these values when evaluating a request. -/
def completion (ps : Table) (rs : Readings) : Choice :=
  fun k => (pick ps rs k).getD ""

def satisfiable (ps : Table) (rs : Readings) : Bool :=
  rs.all (fun kv => (pick ps rs kv.1).isSome) &&
  ps.all (fun p => (pick ps rs p.point.key).isSome)

variable {ps : Table} {rs : Readings} {k v : String} {p : Parameter} {c : Choice}

private theorem request_mem (h : (k,v) ∈ rs) : v ∈ requested rs k :=
  List.mem_map.mpr ⟨(k,v), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

private theorem domain_mem (h : p ∈ ps) :
    p.values ∈ domains ps p.point.key :=
  List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

private theorem complete_at (h : (pick ps rs k).isSome = true) :
    (∀ a ∈ requested rs k, completion ps rs k = a) ∧
    ∀ domain ∈ domains ps k, completion ps rs k ∈ domain := by
  obtain ⟨a, found⟩ := Option.isSome_iff_exists.mp h
  unfold completion
  rw [found, Option.getD_some]
  unfold pick at found
  have ok := List.find?_some found
  simp only [feasible, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.contains_iff_mem] at ok
  exact ok

theorem completion_correct (ok : satisfiable ps rs = true) :
    ExtendsReadings (completion ps rs) rs ∧ Admissible ps (completion ps rs) := by
  simp only [satisfiable, Bool.and_eq_true, List.all_eq_true] at ok
  exact ⟨fun n a mem => (complete_at (ok.1 (n,a) mem)).1 a (request_mem mem),
    fun d mem => (complete_at (ok.2 d mem)).2 _ (domain_mem mem)⟩

private theorem pick_complete (assign : ExtendsReadings c rs) (allow : Admissible ps c)
    (mem : c k ∈ requested rs k ++ (domains ps k).flatten) :
    (pick ps rs k).isSome = true := by
  unfold pick
  refine List.find?_isSome.mpr ⟨c k, mem, ?_⟩
  simp only [feasible, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.contains_iff_mem]
  constructor
  · intro value hv
    unfold requested at hv
    obtain ⟨⟨key, val⟩, good, eq⟩ := List.mem_map.mp hv
    obtain ⟨present, same⟩ := List.mem_filter.mp good
    have keyEq : key = k := eq_of_beq same
    have valEq : val = value := eq
    subst key
    subst val
    exact assign _ _ present
  · intro domain hd
    unfold domains at hd
    obtain ⟨d, good, rfl⟩ := List.mem_map.mp hd
    obtain ⟨present, same⟩ := List.mem_filter.mp good
    have keyEq : d.point.key = k := eq_of_beq same
    rw [← keyEq]
    exact allow d present

/-- No well-formedness premise is necessary. Multiple declarations of the
    same parameter constrain it to the intersection of their domains. -/
theorem satisfiable_iff : satisfiable ps rs = true ↔
    ∃ choice, ExtendsReadings choice rs ∧ Admissible ps choice := by
  refine ⟨fun ok => ⟨completion ps rs, completion_correct ok⟩, ?_⟩
  rintro ⟨choice, assign, allow⟩
  simp only [satisfiable, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨key, value⟩ h
    apply pick_complete assign allow
    change choice key ∈ requested rs key ++ (domains ps key).flatten
    rw [assign key value h]
    exact List.mem_append_left _ (request_mem h)
  · intro d hd
    apply pick_complete assign allow
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, domain_mem hd, allow d hd⟩)

end KoreLean.Registry
