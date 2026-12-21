import KoreLean.Interpreter.Equations
import KoreLean.Interpreter.Rounds

namespace KoreLean.Exec.Context

structure GroundAllowance where
  work : Nat
  output : Nat
  truncated : Bool := false
  deriving Inhabited, Repr

inductive GroundCut where
  | work
  | output
  | depth
  | blocked (work output : Nat)
  | rounds
  | conflict
  deriving Inhabited, Repr, BEq, DecidableEq

abbrev GroundM (α : Type) :=
  StateT GroundAllowance (Except GroundCut) α

structure GroundLimits where
  cap : Nat
  depth : Nat
  rounds : Nat
  work : Nat
  output : Nat
  deriving Inhabited, Repr

def spendWork (cost : Nat := 1) : GroundM Unit :=
  fun a =>
    if cost ≤ a.work then
      .ok ((), { a with work := a.work - cost })
    else
      .error .work

def spendOutput (cost : Nat) : GroundM Unit :=
  fun a =>
    if cost ≤ a.output then
      .ok ((), { a with output := a.output - cost })
    else
      .error .output

def chargeTerm (cap : Nat) (p : Pat) : GroundM Unit :=
  fun a =>
    let limit := min cap a.output
    match p.consume limit with
    | none => .error .output
    | some left =>
      .ok ((), { a with output := a.output - (limit - left) })

def groundLimits (p : Pat) : GroundLimits :=
  let n := p.nodeCount
  let cap := n + 150000
  { cap := cap
    depth := min 5000 (1200 + n / 10)
    rounds := 256
    work := 256 * cap
    output := 8 * cap }

mutual
  def substCost (θ : Var → Option Pat) (p : Pat) (n : Nat) : Option Nat :=
    match n with
    | 0 => none
    | k + 1 =>
      match p with
      | .var x => match θ x with
        | some q => q.consume (k + 1)
        | none => some k
      | .app _ ps => substArgsCost θ ps k
      | .un _ _ q | .test _ _ _ q => substCost θ q k
      | .bin _ _ q r | .cmp _ _ _ q r => (substCost θ q k).bind (substCost θ r)
      | .bind _ _ x q => substCost (fun y => if x == y then none else θ y) q k
      | _ => some k
  termination_by structural p

  def substArgsCost (θ : Var → Option Pat) (ps : List Pat) (n : Nat) : Option Nat :=
    match ps with
    | [] => some n
    | p :: rest => (substCost θ p n).bind (substArgsCost θ rest)
  termination_by structural ps
end

mutual
  theorem substCost_eq (θ : Var → Option Pat) (p : Pat) (n : Nat) :
      substCost θ p n = (p.subst KSort.var θ).consume n := by
    cases n with
    | zero => rw [substCost, Pat.consume]
    | succ n =>
      cases p <;> simp only [substCost, Pat.subst, Pat.consume]
      case var x => cases θ x <;> rfl
      all_goals first | rfl | exact substArgsCost_eq .. | exact substCost_eq .. |
        (rw [substCost_eq]; congr 1; funext k; exact substCost_eq ..)
  termination_by structural p

  theorem substArgsCost_eq (θ : Var → Option Pat) (ps : List Pat) (n : Nat) :
      substArgsCost θ ps n = Pat.consumeArgs (Pat.substList KSort.var θ ps) n := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      rw [substArgsCost, Pat.substList, Pat.consumeArgs, substCost_eq]
      congr 1
      funext k
      exact substArgsCost_eq ..
  termination_by structural ps
end

def instantiateChecked (cap : Nat) (env : Bindings) (p : Pat) : GroundM Pat :=
  fun a =>
    let θ := fun x => env.lookup x
    let limit := min cap a.output
    match substCost θ p limit with
    | none => .error .output
    | some left =>
      .ok (p.subst KSort.var θ, { a with output := a.output - (limit - left) })

/-- An incomplete probe cannot authorize a branch or an otherwise equation. -/
def probe (m : GroundM Pat) : GroundM Pat := fun a =>
  match m { a with truncated := false } with
  | .error e => .error e
  | .ok (p, b) =>
    if b.truncated then .error (.blocked b.work b.output)
    else .ok (p, { b with truncated := a.truncated })

/-- Suspend the enclosing decision with its unspent allowance.
    In particular, a blocked candidate cannot fall through to a later equation. -/
def deferProbe (residual : Pat) (m : GroundM Pat) : GroundM Pat := fun a =>
  match m a with
  | .error (.blocked work output) => .ok (residual, ⟨work, output, true⟩)
  | result => result

def uniqueMatchM {α β : Type} (key : β → Pat) (rankOf : α → Option Int)
    (xs : List α) (f : α → GroundM (Option β)) : GroundM (Equation.Selection β) :=
  go xs none
where
  go : List α → Option (β × Option Int) → GroundM (Equation.Selection β)
    | [], none => pure .NoMatch
    | [], some (v, _) => pure (.Unique v)
    | x :: rest, acc => do
      spendWork 1
      match acc with
      | none =>
        match ← f x with
        | none => go rest none
        | some v => go rest (some (v, rankOf x))
      | some (prev, rank) =>
        if rankOf x != rank then go rest acc
        else match ← f x with
          | none => go rest acc
          | some v => if key v == key prev then go rest acc else return .Conflict

def emitGround (cap : Nat) (p : Pat) : GroundM Pat := do
  chargeTerm cap p
  return p

end KoreLean.Exec.Context
