import KoreLean.Registry
import KoreLean.Proofs.Obligations

namespace KoreLean.Registry.Issuable

/- Indexing the pinned list reduces only the requested prefix.
   Each theorem checks the whole identifier, including its suffix. -/
theorem fixed : Ticket "unsupported:fixpoint" :=
  List.mem_of_getElem? (l := tickets) (i := 0) rfl

theorem sortVar : Ticket "unsupported:sortvar" :=
  List.mem_of_getElem? (l := tickets) (i := 6) rfl

theorem priority : Ticket "unsupported:prio-pair" :=
  List.mem_of_getElem? (l := tickets) (i := 8) rfl

theorem connective : Ticket "unsupported:connective" :=
  List.mem_of_getElem? (l := tickets) (i := 18) rfl

theorem setVar : Ticket "unsupported:setvar" :=
  List.mem_of_getElem? (l := tickets) (i := 19) rfl

theorem nonground : Ticket "unsupported:nonground" :=
  List.mem_of_getElem? (l := tickets) (i := 22) rfl

theorem unbuilt : Ticket "unsupported:unbuilt" :=
  List.mem_of_getElem? (l := tickets) (i := 51) rfl

theorem scope : Ticket "unsupported:invariant-off-sort" :=
  List.mem_of_getElem? (l := tickets) (i := 55) rfl

theorem reading : Ticket "unsupported:readings-inadmissible" :=
  List.mem_of_getElem? (l := tickets) (i := 84) rfl

theorem searchBound : Ticket "unsupported:search-bound" :=
  List.mem_of_getElem? (l := tickets) (i := 168) rfl

end KoreLean.Registry.Issuable

namespace KoreLean.Exec.Diagnostic

def Registered (p : Point) : Prop := ∃ d ∈ Registry.parameters, d.point = p

theorem blocking_registered : Registered Point.blocking :=
  ⟨⟨Point.blocking, none, ["applied-blocks", "undefined-rhs-does-not-block"],
    .fixed "applied-blocks"⟩, List.mem_of_getElem? (i := 0) rfl, rfl⟩

theorem cardinality_registered : Registered Point.cardinality :=
  ⟨⟨Point.cardinality, none, ["one-value", "at-least-one"], .fixed "one-value"⟩,
    List.mem_of_getElem? (i := 5) rfl, rfl⟩

theorem requires_registered : Registered Point.requires :=
  ⟨⟨Point.requires, none, ["evaluates-to-true", "can-evaluate-to-true"],
    .fixed "can-evaluate-to-true"⟩, List.mem_of_getElem? (i := 107) rfl, rfl⟩

/-- Only two kinds of failures can escape step preparation and exploration.
    For a point we additionally retain evidence about where it was consulted. -/
inductive Classified (rs : Readings) (atPoint : Point → Prop) : End → Prop where
  | ticket {id} : Registry.Ticket id → Classified rs atPoint (.unsupported id)
  | query (p : Point) : Registered p → atPoint p → selected rs p = none →
      Classified rs atPoint (.openPoints { first := p.entry })

theorem Classified.map {rs : Readings} {P Q : Point → Prop} {e : End}
    (h : Classified rs P e) (f : ∀ p, P p → Q p) : Classified rs Q e := by
  cases h with
  | ticket ok => exact .ticket ok
  | query p key event absent => exact .query p key (f p event) absent

end KoreLean.Exec.Diagnostic
