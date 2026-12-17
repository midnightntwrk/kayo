import KoreLean.Parser.CellSource
import KoreLean.Obligations

namespace KoreLean.CellErratum.Source

open Parser.Disjunction (formula)

namespace Views

/-- Every active occurrence kept by the written shape test but lost in
    normalization must hold under its ordinary KORE denotation. -/
def Restored (v : Views) (M : Model) : Prop :=
  ∀ f ∈ v.written.axioms, asserted (formula f) = true → v.restored f = true →
    M.Satisfies v.normal (formula f)

/-- Extra requirements at the chosen signature only. Preserve all
    prior hook, priority, choice and convention policies. -/
def standard (v : Views) (base : Standard) : Standard :=
  { base with conventions := fun sig c M =>
      base.conventions sig c M ∧ (sig = v.normal → v.Restored M) }

theorem text_iff (v : Views) (base : Standard) (c : Choice) (u : Formula → Nat) (M : Model) :
    ModelsText (v.standard base) v.normal c u M ↔
      ModelsText base v.normal c u M ∧ v.Restored M := by
  constructor
  · intro h
    exact ⟨⟨h.sorted, h.sentences, h.aliases, h.attributes, h.units, h.injections,
      h.builtin, h.extra.1⟩, h.extra.2 rfl⟩
  · rintro ⟨h, added⟩
    exact ⟨h.sorted, h.sentences, h.aliases, h.attributes, h.units, h.injections,
      h.builtin, ⟨h.extra, fun _ => added⟩⟩

end Views

namespace Input

def standard (x : Input) (base : Standard) : Standard := x.views.standard base

/-- Frame positivity and closure transport in both directions. They
    depend on the priority policy, which the source view preserves. -/
theorem models_iff (x : Input) (base : Standard) (M : Model) :
    Models (x.standard base) x.request M ↔ Models base x.request M ∧ x.views.Restored M := by
  constructor
  · rintro ⟨c, u, ext, law⟩
    obtain ⟨baseText, added⟩ := (x.views.text_iff base c u M).mp law.text
    exact ⟨⟨c, u, ext, law.readings, baseText, law.positive, law.closure⟩, added⟩
  · rintro ⟨⟨c, u, ext, law⟩, added⟩
    have text := (x.views.text_iff base c u M).mpr ⟨law.text, added⟩
    exact ⟨c, u, ext, law.readings, text, law.positive, law.closure⟩

/-- An old witness for P3 needs an additional proof about the very
    same model. Separate existential witnesses do not suffice. -/
theorem p3_iff (x : Input) (base : Standard) :
    P3 (x.standard base) x.request ↔ ∃ M, Models base x.request M ∧ x.views.Restored M := by
  unfold P3 HasModel
  exact exists_congr (x.models_iff base)

theorem p3_of_model {x : Input} {base : Standard} {M : Model}
    (old : Models base x.request M) (extra : x.views.Restored M) :
    P3 (x.standard base) x.request :=
  (x.p3_iff base).mpr ⟨M, old, extra⟩

theorem no_model {x : Input} {base : Standard}
    (old : ¬ P3 base x.request) : ¬ P3 (x.standard base) x.request := by
  intro yes
  obtain ⟨M, original, _⟩ := (x.p3_iff base).mp yes
  exact old ⟨M, original⟩

end Input
end KoreLean.CellErratum.Source
