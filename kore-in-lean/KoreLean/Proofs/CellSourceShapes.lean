import KoreLean.Proofs.CellSourceIndex
import KoreLean.Proofs.CellIndex

namespace KoreLean.CellErratum.Source

open Parser.Disjunction (formula written)

/-- Either variant has exactly the same ordinary AST as the explicit
    two-operand version. The distinction survives in the written view. -/
def branch (w : Witness) : Pat :=
  .bind .ex w.collection w.x (.app w.head [.var w.x])

def single (w : Witness) : Formula :=
  ⟨[], written w.collection [branch w], []⟩

def emptyTail (w : Witness) : Formula :=
  ⟨[], written w.collection [branch w, written w.collection []], []⟩

def explicit (w : Witness) : Formula := ⟨[], w.body, []⟩

theorem erase_single (w : Witness) : formula (single w) = explicit w := rfl

theorem erase_emptyTail (w : Witness) : formula (emptyTail w) = explicit w := rfl

theorem erase_explicit (w : Witness) : formula (explicit w) = explicit w := rfl

inductive Synthetic (w : Witness) : Formula → Prop where
  | singleton : Synthetic w (single w)
  | empty : Synthetic w (emptyTail w)

variable {w : Witness} {f : Formula} {v : Views}

theorem Synthetic.same (h : Synthetic w f) : formula f = explicit w := by
  cases h <;> rfl

theorem Synthetic.other (h : Synthetic w f) (u : Witness) : f.body ≠ u.body := by
  cases h with
  | singleton =>
    change Pat.app ⟨Parser.Disjunction.tag, [w.collection]⟩ [branch w] ≠
      .bin .disj u.collection (branch u) (.bot u.collection)
    intro eq
    contradiction
  | empty =>
    intro eq
    have right : written w.collection [] = .bot u.collection := (Pat.bin.inj eq).2.2.2
    exact Parser.Disjunction.written_not_bottom _ _ _ right

/-- The conclusion also applies to a root alias or a substituted
    argument, conditional on this result of the expansion algorithm. -/
theorem Synthetic.after_expansion (h : Synthetic w f) {p : Plan} {original : Formula}
    (expanded : p.expansion original = .ok f.body) :
    p.inspect original = .ok none := by
  have missing : direct? p.sorts p.symbols original.params f.body = none := by
    cases found : direct? p.sorts p.symbols original.params f.body with
    | none => rfl
    | some u =>
      have same := ((direct_iff _ _ _ _ _).mp found).2.1
      exact False.elim (h.other u same)
  unfold Plan.inspect
  split
  · rw [expanded]
    simp only [Plan.classify, missing]
    cases h <;> cases original.params <;> rfl
  · rfl

theorem Synthetic.usable (h : Synthetic w f) (p : Plan) (plain : p.aliases = []) :
    Views.usable p f = true := by
  have raw := h.after_expansion (expansion_plain plain f)
  rw [Views.usable, Views.retainedBy, raw, h.same] <;> rfl

theorem Synthetic.restored (h : Synthetic w f)
    (raw : v.rawPlan.aliases = []) (normal : (plan v.normal).aliases = [])
    (allowed : w.Allowed (plan v.normal).sorts v.normal.declarations) :
    v.restored f = true := by
  have dropped : kept v.normal (explicit w) = false :=
    plain_dropped normal _ w ⟨rfl, rfl, allowed⟩
  have retained := h.after_expansion (expansion_plain raw f)
  rw [Views.restored, Views.keptBy, retained, h.same, dropped] <;> rfl

theorem explicit_dropped (plain : v.rawPlan.aliases = [])
    (allowed : w.Allowed (plan v.normal).sorts v.normal.declarations) :
    v.rawPlan.inspect (explicit w) = .ok (some (receipt (explicit w) w)) :=
  (inspect_iff _ _ _).mpr ⟨rfl, rfl, expansion_plain plain _, allowed⟩

/-- A second, kept occurrence suffices even alongside an explicitly
    omitted copy with the very same normalized body. -/
theorem Synthetic.survives (h : Synthetic w f)
    (member : f ∈ v.written.axioms)
    (raw : v.rawPlan.aliases = []) (normal : (plan v.normal).aliases = [])
    (allowed : w.Allowed (plan v.normal).sorts v.normal.declarations)
    (cell : w.cell.ground = true) (collection : w.collection.ground = true) :
    (w.collection, [w.head]) ∈ v.covers ∧
      ∀ M : Model, v.Restored M → M.Satisfies v.normal (explicit w) := by
  constructor
  · apply (Views.covers_iff _ _).mpr
    refine ⟨f, member, h.usable _ raw, ?_⟩
    rw [h.same]
    exact w.raw_cover cell collection
  · intro M obligations
    have active : asserted (formula f) = true := by rw [h.same] <;> rfl
    have sat := obligations f member active (h.restored raw normal allowed)
    rw [h.same] at sat
    exact sat

/-- Existing finite-instance arguments now refute the paired P3 when
    a kept occurrence imposes the otherwise omitted cover. All extra
    collection geometry is explicit. No choice of t260 is assumed. -/
theorem Synthetic.no_model {x : Input} {base : Standard}
    (h : Synthetic w f) (member : f ∈ x.views.written.axioms)
    (raw : x.views.rawPlan.aliases = []) (normal : (plan x.request.signature).aliases = [])
    (allowed : w.Allowed (plan x.request.signature).sorts x.request.signature.declarations)
    (geometry : ∀ M : Model, Models base x.request M →
      M.SingleValued w.op ∧ Nonempty (Witness.Singletons w M) ∧
        ∃ xs : List M.Val, (∀ z, M.carrier w.cell z ↔ z ∈ xs) ∧ xs.Nodup) :
    ¬ P3 (x.standard base) x.request := by
  intro existsModel
  obtain ⟨M, old, added⟩ := (x.p3_iff base).mp existsModel
  obtain ⟨one, ⟨data⟩, xs, complete, unique⟩ := geometry M old
  obtain ⟨c, u, _, law⟩ := old
  have active : asserted (formula f) = true := by rw [h.same] <;> rfl
  have ax := added f member active (h.restored (v := x.views) raw normal allowed)
  rw [h.same] at ax
  exact data.not_satisfied law.text one complete unique [] ax

end KoreLean.CellErratum.Source
