import KoreLean.Syntax

namespace KoreLean.Pat

/-- Count occurrences, including repeated subtrees. -/
def nodeCount : Pat → Nat := fold fun _ counts => counts.sum + 1

mutual
  /-- Stop walking as soon as the node allowance is spent. In particular
      do not traverse every copy in a large shared substitution. -/
  def consume (p : Pat) (remaining : Nat) : Option Nat :=
    match remaining with
    | 0 => none
    | n + 1 =>
      match p with
      | .app _ args => consumeArgs args n
      | .un _ _ q | .test _ _ _ q | .bind _ _ _ q => consume q n
      | .bin _ _ q r | .cmp _ _ _ q r => (consume q n).bind fun left => consume r left
      | _ => some n
  termination_by structural p

  def consumeArgs (args : List Pat) (n : Nat) : Option Nat :=
    match args with
    | [] => some n
    | p :: ps => (consume p n).bind fun left => consumeArgs ps left
  termination_by structural args
end

def fits (p : Pat) (limit : Nat) : Bool := (p.consume limit).isSome

end KoreLean.Pat

namespace KoreLean.Exec

/-- These limits govern only local equality search. The caller's outer
    reachability budget counts different work. -/
structure Limits where
  passes : Nat := 32
  guardDepth : Nat := 1
  guardPasses : Nat := 4
  extraNodes : Nat := 4096
  deriving Repr

inductive Stop where
  | stable
  | exhausted
  | growth
  deriving Repr, DecidableEq

structure Reduction where
  term : Pat
  stop : Stop
  deriving Repr

/-- A cutoff returns the last accepted residual. Stability concerns one
    deterministic pass, including its guards and resource restrictions. -/
def iterate (step : Pat → Pat) (cap : Nat) : Nat → Pat → Reduction
  | 0, p => ⟨p, .exhausted⟩
  | n + 1, p =>
    let q := step p
    if !q.fits cap then ⟨p, .growth⟩
    else if q == p then ⟨p, .stable⟩
    else iterate step cap n q

theorem iterate_stable (step : Pat → Pat) (cap n : Nat) (p : Pat)
    (h : (iterate step cap n p).stop = .stable) :
    step (iterate step cap n p).term = (iterate step cap n p).term := by
  induction n generalizing p with
  | zero => cases h
  | succ n ih =>
    rw [iterate] at h ⊢
    by_cases over : (!(step p).fits cap) = true
    · rw [ite_eq_left over] at h
      cases h
    rw [ite_eq_right over] at h ⊢
    by_cases same : (step p == p) = true
    · rw [ite_eq_left same]
      exact eq_of_beq same
    rw [ite_eq_right same] at h ⊢
    exact ih _ h

end KoreLean.Exec
