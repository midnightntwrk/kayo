import KoreLean.Proofs.CellImage

/-! t446 §3. A finite instance sort gives a contradiction even without
    the one-cell reading of t260. The collection only needs an empty
    value and a different singleton for each instance. -/

namespace KoreLean.CellErratum.Witness

def op (w : Witness) : Operation := ⟨w.head, [w.cell], w.collection⟩

variable {w : Witness} {M : Model} {sig : Signature}

/-- A single-valued operation whose image covers the codomain puts an
    upper bound on every list of different elements in that codomain.
    The operation need not be total, and the input list may repeat. -/
theorem image_bound (onto : w.Onto M) (one : M.SingleValued w.op)
    {inputs outputs : List M.Val}
    (cover : ∀ x, M.carrier w.cell x → x ∈ inputs)
    (values : ∀ z ∈ outputs, M.carrier w.collection z)
    (distinct : outputs.Nodup) : outputs.length ≤ inputs.length := by
  classical
  let pick (x : M.Val) :=
    if h : ∃ z, M.rel w.head [x] z then Classical.choose h else x
  have subset : outputs ⊆ inputs.map pick := by
    intro y hy
    obtain ⟨x, hx, rel⟩ := onto y (values y hy)
    refine List.mem_map.mpr ⟨x, cover x hx, ?_⟩
    have h : ∃ z, M.rel w.head [x] z := ⟨y, rel⟩
    unfold pick
    rw [dite_eq_left h]
    exact one [x] ⟨hx, trivial⟩ _ y (Classical.choose_spec h) rel
  simpa only [List.length_map] using distinct.length_le_of_subset subset

/-- Semantic evidence supplied by the hook theory. This does not say
    what the injection means or require any particular concatenation. -/
structure Singletons (w : Witness) (M : Model) where
  member : M.Val → M.Val → Prop
  unit : M.Val
  pack : M.Val → M.Val
  empty : M.carrier w.collection unit
  absent : ∀ x, ¬ member x unit
  typed : ∀ x, M.carrier w.cell x → M.carrier w.collection (pack x)
  singleton : ∀ x, M.carrier w.cell x → ∀ y, member y (pack x) ↔ y = x

namespace Singletons

variable (v : Singletons w M)

theorem distinct {xs : List M.Val}
    (typed : ∀ x ∈ xs, M.carrier w.cell x) (unique : xs.Nodup) :
    (xs.map v.pack).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun y hy => typed y (.tail _ hy)) rest⟩
    intro mem
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    have holds := (v.singleton y (typed y (.tail _ hy)) y).mpr rfl
    rw [eq] at holds
    exact fresh (((v.singleton x (typed x (.head _)) y).mp holds) ▸ hy)

theorem larger {xs : List M.Val}
    (typed : ∀ x ∈ xs, M.carrier w.cell x) (unique : xs.Nodup) :
    (v.unit :: xs.map v.pack).Nodup ∧
    ∀ y ∈ v.unit :: xs.map v.pack, M.carrier w.collection y := by
  constructor
  · refine List.nodup_cons.mpr ⟨?_, v.distinct typed unique⟩
    intro mem
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp mem
    have holds := (v.singleton x (typed x hx) x).mpr rfl
    rw [eq] at holds
    exact v.absent x holds
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact v.empty
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      exact v.typed x (typed x hx)

include v in
theorem finite (one : M.SingleValued w.op)
    {xs : List M.Val} (complete : ∀ x, M.carrier w.cell x ↔ x ∈ xs)
    (unique : xs.Nodup) : ¬ w.Onto M := by
  intro onto
  obtain ⟨nd, values⟩ := v.larger (fun x => (complete x).mpr) unique
  have bound := image_bound onto one (fun x => (complete x).mp) values nd
  rw [List.length_cons, List.length_map] at bound
  exact Nat.not_succ_le_self _ bound

include v in
/-- The cardinality bound requires an independent upper bound on the image. -/
theorem not_satisfied {std : Standard} {c : Choice} {u : Formula → Nat}
    (text : ModelsText std sig c u M) (one : M.SingleValued w.op)
    {xs : List M.Val} (complete : ∀ x, M.carrier w.cell x ↔ x ∈ xs)
    (unique : xs.Nodup) (attrs : Attrs) : ¬ M.Satisfies sig ⟨[], w.body, attrs⟩ := by
  exact fun ax => v.finite one complete unique (w.onto text.sorted ax)

end Singletons
end KoreLean.CellErratum.Witness
