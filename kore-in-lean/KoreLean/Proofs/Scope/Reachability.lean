import KoreLean.Proofs.Scope.Names
import KoreLean.Proofs.Scope.Order

namespace KoreLean

/-- Reflexive, transitive reachability via import sentences in the definition.
    This relation makes sense even on an unordered or cyclic text. -/
inductive Definition.Reaches (d : Definition) (root : String) : String → Prop where
  | self : Reaches d root root
  | via {m : KModule} {n a} : m ∈ d.modules → Reaches d root m.name →
      Sentence.imports n a ∈ m.sentences → Reaches d root n

theorem Definition.Reaches.trans {d : Definition} {x y z : String}
    (first : d.Reaches x y) (rest : d.Reaches y z) : d.Reaches x z := by
  induction rest with
  | self => exact first
  | via hm _ edge ih => exact .via hm ih edge

namespace Scope

private def scan (root : String) (ms : List KModule) :=
  ms.reverse.foldl (fun (ns : Std.HashSet String) m =>
    if ns.contains m.name then m.imports.foldl (fun s n => s.insert n) ns else ns)
    (({} : Std.HashSet String).insert root)

private theorem add_iff (ns : Std.HashSet String) (xs : List String) (x : String) :
    x ∈ xs.foldl (fun (s : Std.HashSet String) n => s.insert n) ns ↔ x ∈ ns ∨ x ∈ xs := by
  induction xs generalizing ns with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => h.elim (fun e => .inr (.inl e.symm)) Or.inl)
        (fun h => .inr (.inr h)),
      fun h => h.elim (fun h => .inl (.inr h))
        (fun h => h.elim (fun e => .inl (.inl e.symm)) Or.inr)⟩

private theorem imports_iff (m : KModule) (n : String) :
    n ∈ m.imports ↔ ∃ a, Sentence.imports n a ∈ m.sentences := by
  rw [KModule.imports, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    cases s with
    | imports name attrs =>
      have eq : name = n := Option.some.inj h
      subst name
      exact ⟨attrs, hs⟩
    | _ => contradiction
  · rintro ⟨a, ha⟩
    exact ⟨_, ha, rfl⟩

private theorem scan_cons (root : String) (m : KModule) (ms : List KModule) (x : String) :
    x ∈ scan root (m :: ms) ↔ x ∈ scan root ms ∨
      (m.name ∈ scan root ms ∧ ∃ a, Sentence.imports x a ∈ m.sentences) := by
  rw [scan, List.reverse_cons, List.foldl_append]
  change x ∈ (if (scan root ms).contains m.name then
    m.imports.foldl (fun (s : Std.HashSet String) n => s.insert n) (scan root ms)
    else scan root ms) ↔ _
  by_cases h : m.name ∈ scan root ms
  · rw [ite_eq_left (Std.HashSet.mem_iff_contains.mp h), add_iff, imports_iff, and_iff_right h]
  · rw [ite_eq_right (fun e => h (Std.HashSet.contains_iff_mem.mp e))]
    simp only [h, false_and, or_false]

private theorem root_mem (root : String) (ms : List KModule) : root ∈ scan root ms := by
  induction ms with
  | nil => exact Std.HashSet.mem_insert_self
  | cons m ms ih => exact (scan_cons _ _ _ _).mpr (.inl ih)

private theorem sound {d : Definition} {root x : String} {ms : List KModule}
    (inside : ∀ m ∈ ms, m ∈ d.modules) (h : x ∈ scan root ms) : d.Reaches root x := by
  induction ms generalizing x with
  | nil =>
    change x ∈ (∅ : Std.HashSet String).insert root at h
    have eq : root = x := by simpa [Std.HashSet.mem_insert] using h
    subst x
    exact .self
  | cons m ms ih =>
    have tail := fun n hn => inside n (.tail m hn)
    rcases (scan_cons _ _ _ _).mp h with old | ⟨needed, a, edge⟩
    · exact ih tail old
    · exact .via (inside m (.head _)) (ih tail needed) edge

/-- Later modules have already been processed by the reverse scan.
    An earlier module cannot add a later one, since its imports must refer
    to earlier names and module names cannot be redeclared. -/
private theorem closed {seen : List String} {ms : List KModule} {root : String}
    (order : P1.InOrder seen ms) (nd : (ms.map KModule.name).Nodup)
    (fresh : ∀ m ∈ ms, m.name ∉ seen) :
    ∀ m ∈ ms, m.name ∈ scan root ms →
      ∀ n a, Sentence.imports n a ∈ m.sentences → n ∈ scan root ms := by
  induction order with
  | nil => intro m hm; exact False.elim (List.not_mem_nil hm)
  | @cons seen m ms block _ ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have rest : ∀ t ∈ ms, t.name ∉ m.name :: seen := by
      intro t ht h
      cases List.mem_cons.mp h with
      | inl eq => exact nd.1 (List.mem_map.mpr ⟨t, ht, eq⟩)
      | inr earlier => exact fresh t (.tail _ ht) earlier
    intro t ht needed n a edge
    rw [scan_cons] at needed ⊢
    cases List.mem_cons.mp ht with
    | inl eq =>
      subst t
      exact .inr ⟨needed.elim id And.left, a, edge⟩
    | inr later =>
      have old : t.name ∈ scan root ms := by
        rcases needed with h | ⟨_, attrs, use⟩
        · exact h
        · exact False.elim (fresh t (.tail _ later) (block.earlier use))
      exact .inl (ih nd.2 rest t later old n a edge)

private theorem complete {d : Definition} {root x : String} (order : P1.InOrder [] d.modules)
    (nd : (d.modules.map KModule.name).Nodup) (path : d.Reaches root x) :
    x ∈ scan root d.modules := by
  induction path with
  | self => exact root_mem _ _
  | via hm _ edge ih =>
    exact closed order nd (fun _ _ => List.not_mem_nil) _ hm ih _ _ edge

end Scope

namespace Definition

theorem scope_sublist (d : Definition) (root : String) :
    (d.scope root).Sublist d.modules := List.filter_sublist

theorem scope_nodup {d : Definition} (h : P1.Distinct d) (root : String) :
    ((d.scope root).map KModule.name).Nodup :=
  ((d.scope_sublist root).map KModule.name).nodup h.modules

/-- Even an invalid import order cannot introduce an unrelated module. -/
theorem scope_sound {d : Definition} {root : String} {m : KModule}
    (h : m ∈ d.scope root) : m ∈ d.modules ∧ d.Reaches root m.name := by
  obtain ⟨hm, found⟩ := List.mem_filter.mp h
  exact ⟨hm, Scope.sound (ms := d.modules) (fun _ h => h)
    (Std.HashSet.contains_iff_mem.mp found)⟩

theorem mem_scope_iff {d : Definition} {root : String} {m : KModule}
    (order : P1.InOrder [] d.modules) (nd : (d.modules.map KModule.name).Nodup) :
    m ∈ d.scope root ↔ m ∈ d.modules ∧ d.Reaches root m.name := by
  refine ⟨scope_sound, ?_⟩
  rintro ⟨hm, path⟩
  exact List.mem_filter.mpr ⟨hm, Std.HashSet.mem_iff_contains.mp (Scope.complete order nd path)⟩

end Definition

theorem P1.Valid.scope_iff {d : Definition} (valid : P1.Valid d) {root : String} {m : KModule} :
    m ∈ d.scope root ↔ m ∈ d.modules ∧ d.Reaches root m.name :=
  Definition.mem_scope_iff ((P1.importsOK_iff _ _).mp valid.2.2.2.1)
    ((P1.uniqueNames_iff _).mp valid.2.1).modules

end KoreLean
