import KoreLean.Interpreter.Normalize.Values
import KoreLean.Semantics.Applications

namespace KoreLean

def AtMostOne {α : Type} (a : Region α) : Prop := ∀ x y, a x → a y → x = y

namespace Exec

/-- The fact compiler and sorting proof must justify the leaves of the
    uniqueness check. P restricts applications to the well-sorted fragment.
    No premise assumes uniqueness of a compound pattern. -/
structure ValueFacts (ctx : Context) (M : Model) (σ : SortEnv) (ρ : Valuation M)
    (P : Pat → Prop) : Prop where
  child : ∀ h ps, P (.app h ps) → ∀ p ∈ ps, P p
  conjuncts : ∀ s p q, P (.bin .conj s p q) → P p ∧ P q
  scalar : ∀ s t, P (.dv s t) → ctx.uniqueToken s t = true →
    AtMostOne (M.token (s.subst σ) t)
  index : ∀ h s t, ctx.residualIndex h s t = true → AtMostOne (M.token (s.subst σ) t)
  constant : ∀ h ps, P (.app h ps) → ctx.constantBound h ps = true →
    AtMostOne (M.denote σ ρ (.app h ps))
  operation : ∀ h ps, P (.app h ps) →
    (ctx.functional h || ctx.isFunction h) = true →
    ∃ f : Operation, f.head = h.subst σ ∧ M.SingleValued f ∧
      ∀ xs, M.denoteArgs σ ρ ps xs → M.TypedArgs f.args xs

namespace ValueFacts

variable {ctx : Context} {M : Model} {σ : SortEnv} {ρ : Valuation M} {P : Pat → Prop}

mutual
  theorem one (facts : ValueFacts ctx M σ ρ P) {residual : Bool}
      (p : Pat) (hp : P p) (ok : ctx.bounded residual p = true) : AtMostOne (M.denote σ ρ p) := by
    intro a b ha hb
    cases p with
    | var x =>
      have he : x.isSet = false := by simpa [Context.bounded] using ok
      rw [Model.elem_iff he] at ha hb
      exact ha.trans hb.symm
    | bot s =>
      rw [Model.denote] at ha
      exact False.elim ha
    | dv s t =>
      rw [Context.bounded] at ok
      rw [Model.denote] at ha hb
      exact facts.scalar s t hp ok a b ha hb
    | app h ps =>
      rw [Context.bounded.eq_def] at ok
      rcases Bool.or_eq_true_iff.mp ok with fixed | ok
      · exact facts.constant h ps hp fixed a b ha hb
      rw [Bool.and_eq_true] at ok
      rw [Model.denote] at ha hb
      obtain ⟨xs, hx, rx⟩ := ha
      obtain ⟨ys, hy, ry⟩ := hb
      have eq : xs = ys := by
        rcases Bool.or_eq_true_iff.mp ok.2 with ordinary | held
        · exact args facts ps (facts.child h ps hp) ordinary xs ys hx hy
        replace held := (Bool.and_eq_true_iff.mp held).2
        split at held <;> try contradiction
        next p s t _ =>
          obtain ⟨index,first⟩ := Bool.and_eq_true_iff.mp held
          simp only [Model.denoteArgs, Model.denote] at hx hy
          obtain ⟨x,_,rfl,hx,i,_,rfl,hi,rfl⟩ := hx
          obtain ⟨y,_,rfl,hy,j,_,rfl,hj,rfl⟩ := hy
          rw [one facts p (facts.child h _ hp p (.head _)) first x y hx hy,
            facts.index h s t index i j hi hj]
      subst ys
      obtain ⟨f, hf, bound, typed⟩ := facts.operation h ps hp ok.1
      rw [← hf] at rx ry
      exact bound xs (typed xs hx) a b rx ry
    | bin op s p q =>
      cases op with
      | conj =>
        rw [Context.bounded, Bool.or_eq_true] at ok
        rw [Model.denote, Model.binary] at ha hb
        have good := facts.conjuncts _ _ _ hp
        cases ok with
        | inl h => exact one facts p good.1 h a b ha.1 hb.1
        | inr h => exact one facts q good.2 h a b ha.2 hb.2
      | _ => simp [Context.bounded] at ok
    | _ => simp [Context.bounded] at ok

  theorem args (facts : ValueFacts ctx M σ ρ P) {residual : Bool} (ps : List Pat)
      (hp : ∀ p ∈ ps, P p) (ok : ctx.boundedArgs residual ps = true) :
      AtMostOne (M.denoteArgs σ ρ ps) := by
    intro xs ys hx hy
    cases ps with
    | nil =>
      rw [Model.denoteArgs] at hx hy
      exact hx.trans hy.symm
    | cons p ps =>
      rw [Context.boundedArgs, Bool.and_eq_true] at ok
      rw [Model.denoteArgs] at hx hy
      obtain ⟨a, as', rfl, ha, h₁⟩ := hx
      obtain ⟨b, bs, rfl, hb, h₂⟩ := hy
      have head := one facts p (hp p (.head _)) ok.1 a b ha hb
      have tail := args facts ps (fun q hq => hp q (.tail _ hq)) ok.2 as' bs h₁ h₂
      rw [head, tail]
end

/-- Transfer uniqueness back across the optimized RHS. The equation must
    hold for this rule instance, before existential closure over its variables. -/
theorem forced {w : Frame} {η : Valuation w.M} {r : Rule} {s : KSort} {z y : w.M.Val}
    (hw : w.Lawful) (enabled : w.Enabled s r z) (matched : w.MatchAt s r σ η z)
    (facts : ValueFacts ctx w.M σ η P) {p : Pat} (good : P p)
    (check : ctx.atMostOne p = true)
    (same : SameRegion (w.M.denote σ η p) (w.M.denote σ η r.rhs))
    (hy : w.M.denote σ η p y) : w.M.step s z y :=
  Frame.step_of_unique hw enabled matched ((same y).mp hy)
    (fun a ha => one facts (residual := false) p good check a y ((same a).mpr ha) hy)

end ValueFacts
end Exec
end KoreLean
