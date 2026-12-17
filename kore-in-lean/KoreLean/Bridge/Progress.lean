import KoreLean.Bridge

/-! Progress on every branch. The bound counts semantic transitions.
    It has no relation to worklist fuel, host cost or the size of a proof. -/

namespace KoreLean.Bridge

inductive Within {α : Type} (R : α → α → Prop) (goal : α → Prop) : Nat → α → Prop where
  | now {n a} : goal a → Within R goal n a
  | later {n a} : (∃ b, R a b) → (∀ b, R a b → Within R goal n b) →
      Within R goal (n + 1) a

/-- Pad a finite maximal run by its last state. An unfinished prefix at
    a state with a successor is never a complete run. -/
def Run {α : Type} (R : α → α → Prop) (f : Nat → α) : Prop :=
  ∀ i, R (f i) (f (i+1)) ∨ ((∀ b, ¬ R (f i) b) ∧ f (i+1) = f i)

variable {α : Type} {R : α → α → Prop} {goal : α → Prop} {a : α} {n : Nat}

theorem Within.path (h : Within R goal n a) : ∃ b, Path R a b ∧ goal b := by
  induction h with
  | now hit => exact ⟨_, .refl _, hit⟩
  | later live _ ih =>
    obtain ⟨b, edge⟩ := live
    obtain ⟨c, path, hit⟩ := ih b edge
    exact ⟨c, .cons edge path, hit⟩

theorem Within.hits (h : Within R goal n a) (f : Nat → α) (run : Run R f)
    (start : f 0 = a) : ∃ i, i ≤ n ∧ goal (f i) := by
  induction h generalizing f with
  | now hit => exact ⟨0, Nat.zero_le _, start.symm ▸ hit⟩
  | later live _ ih =>
    have edge := run 0
    rw [start] at edge
    rcases edge with step | ⟨stuck, _⟩
    · obtain ⟨i, le, hit⟩ := ih (f 1) step (fun j => f (j+1)) (fun j => run (j+1)) rfl
      exact ⟨i+1, Nat.succ_le_succ le, hit⟩
    · obtain ⟨b, bad⟩ := live
      exact False.elim (stuck b bad)

namespace Presentation

variable {d : Presentation α} {w : Frame} {ρ : Valuation w.M}

/-- Coverage controls all branches. Lifting prevents a spurious claim
    of progress when the actual interpretation is stuck. -/
theorem within (cover : d.Covers w ρ) (liftStep : d.Lifts w ρ)
    (h : Within d.step goal n a) {target : Region w.M.Val}
    (read : ∀ b y, d.Represents w ρ b y → goal b → target y)
    {z : w.M.Val} (hz : d.Represents w ρ a z) :
    Within (w.M.step d.ty) target n z := by
  induction h generalizing z with
  | now hit => exact .now (read _ _ hz hit)
  | later live _ ih =>
    obtain ⟨b, edge⟩ := live
    obtain ⟨u, step, _⟩ := liftStep _ _ edge _ hz
    refine .later ⟨u, step⟩ ?_
    intro y hy
    obtain ⟨c, hc, repr⟩ := cover _ _ hz y hy
    exact ih c hc repr

end Presentation

/-- Uniform progress to a KORE target, allowing an arbitrary start set. -/
def AllWithin (std : Standard) (x : Request) (n : Nat) (target : Pat) : Prop :=
  ∀ w : Frame, w.Realizes std x →
  ∀ s, x.signature.result? x.start = some s →
  ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
  ∀ a, w.M.denotes ρ x.start a → Within (w.M.step s) (w.M.denotes ρ target) n a

theorem AllWithin.onePath {std : Standard} {x : Request} {q : Pat}
    (h : AllWithin std x n q) : P4 std x q :=
  fun w hw s hs ρ hρ z hz => (h w hw s hs ρ hρ z hz).path

end KoreLean.Bridge
