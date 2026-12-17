import KoreLean.Interpreter.Certificate
import KoreLean.Obligations

/-! A finite graph of ground constructor terms, read directly from the
    selected signature. Patterns remain the graph keys and the outputs.
    All tests for applicability are made before taking the minimum rank.
    In particular an empty RHS can win without adding an edge. -/

namespace KoreLean.Exec.Ground

def declared (sig : Signature) (h : Head) (ts : List KSort) (s : KSort) : Bool :=
  sig.declarations.any fun d =>
    decide (d.params = [] ∧ h.sorts = [] ∧ bare d.attrs "constructor" = true ∧
      constructorTerm d = true ∧ (⟨h, ts, s⟩ : Operation) = d.operation [])

mutual
  def tree (sig : Signature) (s : KSort) : Pat → Bool
    | .app h ps =>
      match sig.profile? h with
      | none => false
      | some (ts, t) => s == t && (declared sig h ts s && trees sig ts ps)
    | _ => false

  def trees (sig : Signature) : List KSort → List Pat → Bool
    | [], [] => true
    | t :: ts, p :: ps => tree sig t p && trees sig ts ps
    | _, _ => false
end

def blocksEmpty (rs : Readings) : Bool :=
  rs.contains (Point.blocking.key, "applied-blocks")

def knownEmpty (rs : Readings) : Bool :=
  blocksEmpty rs || rs.contains (Point.blocking.key, "undefined-rhs-does-not-block")

def emptyResult (r : Rule) : Bool := r.rhs == Pat.bot r.ty

def supportedRule (sig : Signature) (rs : Readings) (s : KSort) (r : Rule) : Bool :=
  decide (r.params = [] ∧ r.ty = s ∧ (priority? r.attrs).isSome = true ∧
    tree sig s r.lhs = true ∧
    (tree sig s r.rhs = true ∨ (emptyResult r = true ∧ knownEmpty rs = true)))

def pool (x : Request) : List Pat :=
  x.start :: ((x.signature.rules.filter (fun r => !emptyResult r)).map Rule.rhs).eraseDups

/-- This is a sufficient-shape check. Failure selects the symbolic route.
    The cardinality reading is explicit, and t03 is required only for bottom. -/
def supports (x : Request) (s : KSort) : Bool :=
  let sig := x.signature
  decide (sig.result? x.start = some s ∧ s.ground = true ∧
    sig.rules ≠ [] ∧ unopposed sig = true ∧
    (Point.cardinality.key, "one-value") ∈ x.readings ∧
    tree sig s x.start = true ∧ sig.rules.all (supportedRule sig x.readings s) = true ∧
    writable x (pool x) = true)

def rank (r : Rule) : Int := (priority? r.attrs).getD 0

def candidates (rs : Readings) (rules : List Rule) (p : Pat) : List Rule :=
  rules.filter fun r => r.lhs == p && (!emptyResult r || blocksEmpty rs)

def winners (cs : List Rule) : List Rule :=
  let first := (cs.map rank).min?
  cs.filter fun r => first == some (rank r)

def targets (cs : List Rule) : List Pat :=
  (((winners cs).filter (fun r => !emptyResult r)).map Rule.rhs).eraseDups

def expand (rs : Readings) (rules : List Rule) (p : Pat) : Expansion :=
  let cs := candidates rs rules p
  ⟨if cs.isEmpty then [p] else [], targets cs⟩

/-- Cache the finite universe and rule list once. Checking the source
    also protects replay against rows that were never discovered. -/
def step (x : Request) : Stepper :=
  let keys := pool x
  let rules := x.signature.rules
  fun p =>
    if keys.contains p then .ok (expand x.readings rules p)
    else .error (.unsupported "unsupported:invariant-off-sort")

/-- Count all edges in the pool, including unreachable ones, plus a
    visit to the start and the final empty-worklist observation.
    The bound is useful only after checking support. -/
def budget (x : Request) : Nat := edgeCount (step x) (pool x) + 2

def budget? (x : Request) : Option Nat :=
  match x.signature.result? x.start with
  | some s => if supports x s then some (budget x) else none
  | none => none

end KoreLean.Exec.Ground
