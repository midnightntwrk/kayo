import KoreLean.Proofs.Sweep.Invariant

namespace KoreLean.Exec.Sweep

open Guards

/-- The rule applies at an assignment among those a row stands for. -/
def AppliesAt (w : Frame) (A : SortEnv → Prop) (s : KSort) (r : Rule) (x : w.M.Val) : Prop :=
  ∃ σ ρ, A σ ∧ w.MatchAt s r σ ρ x ∧
    (w.choice Point.blocking.key = "applied-blocks" ∨
      Inhabits (w.M.denote σ ρ (beforeEnsures r.post r.rhs)))

def ImageAt (w : Frame) (A : SortEnv → Prop) (s : KSort) (a : Region w.M.Val) (r : Rule) :
    Region w.M.Val :=
  fun y => ∃ x σ ρ, w.Remaining s a (w.priority r) x ∧ AppliesAt w A s r x ∧ A σ ∧
    w.MatchAt s r σ ρ x ∧ w.M.denote σ ρ r.rhs y

/-- Evidence for the contribution of one row. It reads the obligations of
    a piece at the assignments that the row stands for. -/
structure Share (w : Frame) (s : KSort) (η : Valuation w.M) (p : Pat)
    (r : Rule) (A : SortEnv → Prop) (c : Contribution) : Prop where
  blocks : Checked w.sig [] s c.blocks
  target : Checked w.sig [] s c.target
  guard : ∀ z, w.Remaining s (w.M.denotes η p) (w.priority r) z →
    (w.M.denotes η c.blocks z ↔ AppliesAt w A s r z)
  image : SameRegion (w.M.denotes η c.target) (ImageAt w A s (w.M.denotes η p) r)
  unique : ∀ z σ ρ, w.M.denotes η p z → w.Enabled s r z → A σ → w.MatchAt s r σ ρ z →
    AtMostOne (w.M.denote σ ρ r.rhs)

variable {w : Frame} {s : KSort} {η : Valuation w.M} {p : Pat} {r : Rule}
  {A : SortEnv → Prop} {c : Contribution}

/-- Rows that leave no matching assignment out account for the whole rule. -/
theorem Share.piece (h : Share w s η p r A c)
    (all : ∀ σ ρ z, w.MatchAt s r σ ρ z → A σ) : Piece w s η p r c := by
  have same : ∀ z, AppliesAt w A s r z ↔ w.Applies s r z := fun z =>
    ⟨fun ⟨σ, ρ, _, matched, blocks⟩ => ⟨σ, ρ, matched, blocks⟩,
      fun ⟨σ, ρ, matched, blocks⟩ => ⟨σ, ρ, all σ ρ z matched, matched, blocks⟩⟩
  refine ⟨h.blocks, h.target, fun z rem => (h.guard z rem).trans (same z), ?_,
    fun z σ ρ hz en matched => h.unique z σ ρ hz en (all σ ρ z matched) matched⟩
  intro y
  refine (h.image y).trans ⟨?_, ?_⟩
  · rintro ⟨x, σ, ρ, rem, applies, _, matched, rhs⟩
    exact ⟨x, σ, ρ, rem, (same x).mp applies, matched, rhs⟩
  · rintro ⟨x, σ, ρ, rem, applies, matched, rhs⟩
    exact ⟨x, σ, ρ, rem, (same x).mpr applies, all σ ρ x matched, matched, rhs⟩

end KoreLean.Exec.Sweep
