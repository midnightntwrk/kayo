import KoreLean.Bridge.Progress

/-! A user can prove equivalence by computation, by hand, or using both
    in the same derivation. This interface depends only on the meaning
    of KORE, including for partial or many-valued applications. -/

namespace KoreLean.Bridge

def Equivalent (std : Standard) (x : Request) (p q : Pat) : Prop :=
  ∀ w : Frame, w.Realizes std x → ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
    w.M.denotes ρ p = w.M.denotes ρ q

namespace Equivalent

variable {std : Standard} {x : Request} {p q r : Pat}

theorem refl (p : Pat) : Equivalent std x p p := fun _ _ _ _ => rfl

theorem symm (h : Equivalent std x p q) : Equivalent std x q p :=
  fun _ hw _ sorted => (h _ hw _ sorted).symm

theorem trans (h : Equivalent std x p q) (k : Equivalent std x q r) :
    Equivalent std x p r :=
  fun _ hw _ sorted => (h _ hw _ sorted).trans (k _ hw _ sorted)

private theorem replace_arg {M : Model} {ρ : Valuation M} (same : M.denotes ρ p = M.denotes ρ q)
    (before after : List Pat) :
    M.denoteArgs KSort.var ρ (before ++ p :: after) =
    M.denoteArgs KSort.var ρ (before ++ q :: after) := by
  unfold Model.denotes at same
  induction before with
  | nil => simp only [List.nil_append, Model.denoteArgs, same]
  | cons a rest ih => simp only [List.cons_append, Model.denoteArgs, ih]

/-- Rewrite one argument of a user symbol without a functionality law. -/
theorem arg (h : Equivalent std x p q) (head : Head) (before after : List Pat) :
    Equivalent std x (.app head (before ++ p :: after)) (.app head (before ++ q :: after)) := by
  intro w hw ρ sorted
  have same := replace_arg (h w hw ρ sorted) before after
  simp only [Model.denotes, Model.denote, same]

theorem unary (h : Equivalent std x p q) (head : Head) :
    Equivalent std x (.app head [p]) (.app head [q]) :=
  h.arg head [] []

theorem reach (h : Equivalent std x p q) (goal : P4 std x p) : P4 std x q := by
  intro w hw s ty ρ sorted z start
  rw [← h w hw ρ sorted]
  exact goal w hw s ty ρ sorted z start

theorem deadline (h : Equivalent std x p q) {n : Nat} (goal : AllWithin std x n p) :
    AllWithin std x n q := by
  intro w hw s ty ρ sorted z start
  rw [← h w hw ρ sorted]
  exact goal w hw s ty ρ sorted z start

theorem immediate (h : Equivalent std x x.start q) : AllWithin std x 0 q := by
  intro w hw _ _ ρ sorted z start
  rw [← h w hw ρ sorted]
  exact .now start

/-- Transport exactness to an equivalent singleton report. Output
    writability and syntax-level agreement are separate judgments. -/
theorem finals (h : Equivalent std x p q) (goal : P2 std x [p]) : P2 std x [q] := by
  intro w hw s ty ρ sorted z
  have ans := goal w hw s ty ρ sorted z
  simpa only [Model.unionOf, List.mem_singleton, exists_eq_left, h w hw ρ sorted] using ans

end Equivalent
end KoreLean.Bridge
