import KoreLean.Theory.Presentation
import KoreLean.Validity

namespace KoreLean.Rulings

namespace Separation

def opOK (sig : Signature) (d : SymbolDecl) (op : Operation) :=
  decide (d ∈ sig.declarations ∧ op.head.sorts.length = d.params.length ∧
    op.head.sorts.all (sig.sortOK []) = true ∧ op = d.operation op.head.sorts)

end Separation

namespace Algebra

def cell (h : Head) (x y : Pat) := Pat.app h [x,y]

def marked (sig : Signature) (s : KSort) (h : Head) (key : String) :=
  sig.declarations.any fun d => Separation.opOK sig d ⟨h,[s,s],s⟩ && bare d.attrs key

def Typed (sig : Signature) (s : KSort) (p : Pat) :=
  sig.result? p = some s ∧ P1.patternOK sig [] p = true

/-- t406 (5) on homogeneous binary declarations. The diagonal law
    requires a singleton operand and an inhabited application. -/
structure Laws (sig : Signature) (M : Model) : Prop where
  comm : ∀ s h, marked sig s h "comm" = true →
    ∀ ρ : Valuation M, ρ.Sorted sig KSort.var → ∀ x y, Typed sig s x → Typed sig s y →
    M.denotes ρ (cell h x y) = M.denotes ρ (cell h y x)
  assoc : ∀ s h, marked sig s h "assoc" = true →
    ∀ ρ : Valuation M, ρ.Sorted sig KSort.var → ∀ x y z, Typed sig s x → Typed sig s y →
    Typed sig s z → M.denotes ρ (cell h (cell h x y) z) = M.denotes ρ (cell h x (cell h y z))
  idem : ∀ s h, marked sig s h "idem" = true →
    ∀ ρ : Valuation M, ρ.Sorted sig KSort.var → ∀ x, Typed sig s x →
    (∃ v, ∀ y, M.denotes ρ x y ↔ y = v) → Inhabits (M.denotes ρ (cell h x x)) →
    M.denotes ρ (cell h x x) = M.denotes ρ x

theorem absent {sig : Signature} {M : Model}
    (none : ∀ d ∈ sig.declarations, lawForm d = false) : Laws sig M := by
  have off {s h k} (key : k ∈ ["assoc","comm","idem"])
      (mark : marked sig s h k = true) : False := by
    obtain ⟨d,mem,ok⟩ := List.any_eq_true.mp mark
    have on : ["assoc","comm","idem"].any (bare d.attrs) = true :=
      List.any_eq_true.mpr ⟨k,key,(Bool.and_eq_true_iff.mp ok).2⟩
    have no := none d mem
    simp [lawForm,on] at no
  exact ⟨fun _ _ m => False.elim (off (by decide) m),
    fun _ _ m => False.elim (off (by decide) m),
    fun _ _ m => False.elim (off (by decide) m)⟩

end Algebra
end KoreLean.Rulings
