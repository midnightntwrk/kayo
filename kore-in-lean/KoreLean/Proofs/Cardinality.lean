import KoreLean.Theory.Cardinality
import KoreLean.Proofs.ContextFacts

namespace KoreLean.Cardinality

variable {x : Request} {std : Standard} {w : Frame} {f : Operation}

/-- The written index depends on the selected text alone. Even if a
    client changes all readings the same written witnesses are present. -/
theorem written_unchanged (sig : Signature) (rs rs' : Readings) :
    (Exec.facts sig rs).functions = (Exec.facts sig rs').functions := rfl

theorem written_mem {sig : Signature} {rs : Readings} {h : Head} :
    h ∈ (Exec.facts sig rs).functions ↔ ∃ ax ∈ sig.axioms, factAxiom sig ax = true ∧
      Exec.functionalFact? ax.body = some h := by
  simp only [Exec.facts, Exec.factBodies_eq, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_filterMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨ax, ⟨mem, active⟩, rfl⟩, found⟩
    exact ⟨ax, mem, active, found⟩
  · rintro ⟨ax, mem, active, found⟩
    exact ⟨_, ⟨ax, ⟨mem, active⟩, rfl⟩, found⟩

/-- The variable assignments and freshness checks that justify the
    executable recognition of a written sentence are discharged by
    Written.Indexed.functional. No reading or declaration mark is needed. -/
theorem written (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled x.signature f) {ax : Formula}
    (mem : ax ∈ x.signature.axioms) (active : asserted ax = true)
    (found : Exec.writtenFunction? ax.body = some f.head) : OneValue w.M f :=
  by
    have fact : factAxiom x.signature ax = true := by
      obtain ⟨ps, body, attrs⟩ := ax
      cases body <;> first | exact Bool.and_eq_true_iff.mpr ⟨active, rfl⟩ | contradiction
    have hit : Exec.functionalFact? ax.body = some f.head := by
      obtain ⟨ps, body, attrs⟩ := ax
      cases body <;> first | contradiction | exact found
    exact oneValue_iff.mpr (((Written.Indexed.of_frame valid hw).functional
      (written_mem.mpr ⟨ax, mem, fact, hit⟩)).apply typed)

/-- At the weaker reading, a positive functionality check requires
    evidence independent of t400. The composite case requires a path of
    profiled legs with explicit one-value sentences. -/
theorem weak_check {host : Builtin.Host}
    (choice : selected x.readings Point.cardinality = some "at-least-one") (h : Head) :
    (Exec.Context.make x host).functional h = true ↔
      h ∈ (Exec.facts x.signature x.readings).functions ∨
      (Exec.Context.make x host).composite h = true ∨
      (Exec.Context.make x host).paired h = true ∨
      ((Exec.Context.make x host).marked h "functional" = true ∧
        selected x.readings Point.functional = some "functional-axiom") ∨
      (Exec.Context.make x host).uniqueOutput h = true := by
  have ne : (some "at-least-one" : Option String) ≠ some "one-value" := by decide
  simp only [Exec.Context.functional, Exec.Context.otherFunctional, Exec.Context.make, choice, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, Std.HashSet.contains_iff_mem, ne, false_and, or_assoc, or_comm, or_left_comm, false_or]

end KoreLean.Cardinality
