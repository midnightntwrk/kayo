import KoreLean.Proofs.CellFinite
import KoreLean.Interpreter.Facts

namespace KoreLean.CellErratum

variable {sig : Signature} {f : Formula}

theorem excluded_from_facts (removed : kept sig f = false) :
    factAxiom sig f = false := by
  have no : retained sig f = false :=
    Bool.eq_false_iff.mpr fun yes => Bool.false_ne_true (removed.symm.trans (kept_of_retained yes))
  change (asserted f && (retained sig f && (EquationOrder.lhs? f.body).isNone)) = false
  simp [no]

theorem cover_mem (sig : Signature) (rs : Readings) (c : KSort × List Head) :
    c ∈ (Exec.facts sig rs).covers ↔
      ∃ f ∈ sig.axioms, factAxiom sig f = true ∧ Exec.writtenCover? f.body = some c := by
  simp only [Exec.facts, Exec.factBodies_eq, List.mem_filterMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨a, ⟨mem, active⟩, rfl⟩, found⟩
    exact ⟨a, mem, active, found⟩
  · rintro ⟨a, mem, active, found⟩
    exact ⟨a.body, ⟨a, ⟨mem, active⟩, rfl⟩, found⟩

/-- A different retained axiom might give the same pair of sort and
    generator list. The exclusion blocks this index entry precisely
    when all its potential sources are excluded (or otherwise inactive). -/
theorem absent (rs : Readings) (c : KSort × List Head)
    (only : ∀ f ∈ sig.axioms, Exec.writtenCover? f.body = some c →
      kept sig f = false ∨ factAxiom sig f = false) :
    c ∉ (Exec.facts sig rs).covers := by
  intro member
  obtain ⟨a, mem, active, hit⟩ := (cover_mem _ _ _).mp member
  have blocked := (only a mem hit).elim excluded_from_facts id
  exact Bool.false_ne_true (blocked.symm.trans active)

/-- t446 governs the axiom reader. The executable relation for
    subsort reachability still reads all declared edges. -/
theorem subsorts (sig : Signature) (rs : Readings) :
    (Exec.facts sig rs).subsorts = (sig.axioms.flatMap subPairs).eraseDups := rfl

namespace Witness

theorem raw_cover (w : Witness) (cell : w.cell.ground = true)
    (collection : w.collection.ground = true) :
    Exec.writtenCover? w.body = some (w.collection, [w.head]) := by
  have simple : Exec.simpleVars? [.var w.x] = some [w.x] := rfl
  have ground : w.head.sorts.all KSort.ground = true := by
    simp [head, cell, collection]
  have call : Exec.cover? [w.x] (.app w.head [.var w.x]) = some [w.head] := by
    simp [Exec.cover?, guard, ground, simple]
  have full : Exec.cover? [] w.body = some [w.head] := by
    rw [body, Exec.cover?, Exec.cover?, Exec.cover?, call] <;> rfl
  have out : w.body.annotatedSort? = some w.collection := rfl
  simp [Exec.writtenCover?, out, guard, collection, full]

/-- The single-axiom case exhibits the difference between recognizing
    raw syntax and admitting an actual proof witness for the evaluator. -/
theorem sole_cover (w : Witness) (rs : Readings)
    (plain : (plan sig).aliases = [])
    (allowed : w.Allowed (plan sig).sorts sig.declarations)
    (attrs : Attrs) (source : sig.axioms = [⟨[], w.body, attrs⟩]) :
    (Exec.facts sig rs).covers = [] ∧
    Except.ok (receipt ⟨[], w.body, attrs⟩ w) ∈ audit sig := by
  let a : Formula := ⟨[], w.body, attrs⟩
  have removed : kept sig a = false := plain_dropped plain a w ⟨rfl, rfl, allowed⟩
  constructor
  · have no := excluded_from_facts removed
    change sig.axioms = [a] at source
    simp [Exec.facts, Exec.factBodies_eq, source, no]
  · apply (audit_iff sig _).mpr
    refine ⟨a, ?_, (plain_iff plain a w).mpr ⟨rfl, rfl, allowed⟩⟩
    rw [source]
    exact .head _

end Witness
end KoreLean.CellErratum
