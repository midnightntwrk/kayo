import KoreLean.Semantics

/-! A sufficient condition for monotonicity in a set variable.
Both directions are computed together. Equivalence and equality require
invariance of both operands. A fixed point can shadow the selected variable.
This analysis is independent of the P1 validity policy. -/

namespace KoreLean

structure Polarity where
  positive : Bool
  negative : Bool
  deriving Repr, DecidableEq

namespace Polarity

def stable : Polarity := ⟨true, true⟩
def flip (p : Polarity) : Polarity := ⟨p.negative, p.positive⟩
def meet (p q : Polarity) : Polarity :=
  ⟨p.positive && q.positive, p.negative && q.negative⟩
def invariant (p : Polarity) : Polarity :=
  ⟨p.positive && p.negative, p.positive && p.negative⟩

def permits (p : Polarity) (up : Bool) : Bool := if up then p.positive else p.negative

theorem permits_meet (p q : Polarity) (up : Bool) :
    (p.meet q).permits up = true ↔ p.permits up = true ∧ q.permits up = true := by
  cases up <;> simp [permits, meet]

theorem permits_flip (p : Polarity) (up : Bool) :
    p.flip.permits up = p.permits (!up) := by
  cases up <;> rfl

theorem permits_invariant (p : Polarity) (up : Bool) :
    p.invariant.permits up = true ↔ p.permits up = true ∧ p.permits (!up) = true := by
  cases up <;> simp [permits, invariant, and_comm]

end Polarity

namespace Pat

mutual
  def polarity (x : Var) : Pat → Polarity
    | .var y => ⟨true, !y.isSet || y != x⟩
    | .app _ ps => polarityArgs x ps
    | .un .neg _ p => (polarity x p).flip
    | .un .next _ p | .test _ _ _ p => polarity x p
    | .bin .conj _ p q | .bin .disj _ p q | .cmp .mem _ _ p q =>
      (polarity x p).meet (polarity x q)
    | .bin .imp _ p q | .bin .rewrites _ p q =>
      (polarity x p).flip.meet (polarity x q)
    | .bin .iff _ p q | .cmp .eq _ _ p q =>
      ((polarity x p).meet (polarity x q)).invariant
    | .bind b _ y p =>
      if b.fixed && y == x then .stable else polarity x p
    | .lit _ | .top _ | .bot _ | .dv _ _ => .stable

  def polarityArgs (x : Var) : List Pat → Polarity
    | [] => .stable
    | p :: ps => (polarity x p).meet (polarityArgs x ps)
end

def positive (x : Var) (p : Pat) : Bool := (p.polarity x).positive

def negative (x : Var) (p : Pat) : Bool := (p.polarity x).negative

/-- An optional whole-pattern check. A reading may impose a different
    admissibility criterion for fixed point syntax. -/
def positiveBinder : Pat → Bool
  | .bind b _ x p => !b.fixed || p.positive x
  | _ => true

def positiveFixedPoints (p : Pat) : Bool := p.every positiveBinder

end Pat
end KoreLean
