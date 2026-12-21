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

local instance : Hashable Pat := ⟨fingerprint⟩

private def distinctAux : List Pat → Std.HashSet Pat → List Pat → List Pat
  | [], _, acc => acc.reverse
  | p :: ps, seen, acc =>
    if seen.contains p then distinctAux ps seen acc
    else distinctAux ps (seen.insert p) (p :: acc)

private theorem distinctAux_eq (ps : List Pat) (seen : Std.HashSet Pat) (acc : List Pat)
    (sync : ∀ p, seen.contains p = acc.contains p) :
    distinctAux ps seen acc = List.eraseDupsBy.loop (· == ·) ps acc := by
  induction ps generalizing seen acc with
  | nil => rfl
  | cons p ps ih =>
    rw [distinctAux, List.eraseDupsBy.loop, List.any_beq, sync]
    cases acc.contains p
    · apply ih
      intro q
      rw [Std.HashSet.contains_insert, List.contains_cons, sync, BEq.comm]
    · exact ih seen acc sync

private def distinctRhs (rules : List Rule) : List Pat :=
  distinctAux ((rules.filter (fun r => !emptyResult r)).map Rule.rhs) {} []

private theorem distinctRhs_eq (rules : List Rule) :
    distinctRhs rules = ((rules.filter (fun r => !emptyResult r)).map Rule.rhs).eraseDups :=
  distinctAux_eq _ _ _ (fun _ => by simp)

private def indexedPool (x : Request) := x.start :: distinctRhs x.signature.rules

@[csimp] private theorem pool_eq_indexedPool : @pool = @indexedPool := by
  funext x
  rw [indexedPool, distinctRhs_eq, pool]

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

private def indexedTargets (cs : List Rule) := distinctRhs (winners cs)

@[csimp] private theorem targets_eq_indexedTargets : @targets = @indexedTargets := by
  funext cs
  exact (distinctRhs_eq (winners cs)).symm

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

def bucketize (rules : List Rule) : Std.HashMap Pat (List Rule) :=
  rules.foldr (fun r m => m.insert r.lhs (r :: m.getD r.lhs [])) {}

structure Index where
  keys : Std.HashSet Pat
  rules : Std.HashMap Pat (List Rule)

def buildIndex (x : Request) : Index :=
  let rules := x.signature.rules
  let keys := x.start :: (rules.filter (fun r => !emptyResult r)).map Rule.rhs
  ⟨.ofList keys, bucketize rules⟩

def Index.bucket (i : Index) (p : Pat) : List Rule := i.rules.getD p []

def Index.step (i : Index) (rs : Readings) (p : Pat) : Except End Expansion :=
  if i.keys.contains p then .ok (expand rs (i.bucket p) p)
  else .error (.unsupported "unsupported:invariant-off-sort")

@[macro_inline] def indexedStep (x : Request) : Stepper :=
  (buildIndex x).step x.readings

theorem bucketize_lookup (rules : List Rule) (p : Pat) :
    (bucketize rules).getD p [] = rules.filter (fun r => r.lhs == p) := by
  induction rules with
  | nil => simp [bucketize]
  | cons r rules ih =>
    change ((bucketize rules).insert r.lhs (r :: (bucketize rules).getD r.lhs [])).getD p [] = _
    rw [Std.HashMap.getD_insert, List.filter_cons]
    split
    next h => rw [eq_of_beq h, ih]
    next => exact ih

theorem indexed_candidates (x : Request) (p : Pat) :
    candidates x.readings ((buildIndex x).bucket p) p =
      candidates x.readings x.signature.rules p := by
  simp only [Index.bucket, buildIndex, bucketize_lookup, candidates, List.filter_filter]
  congr 1
  funext r
  cases r.lhs == p <;> simp

theorem indexedStep_apply (x : Request) (p : Pat) : indexedStep x p = step x p := by
  have keys : (buildIndex x).keys.contains p = (pool x).contains p := by
    rw [Bool.eq_iff_iff]
    simp [buildIndex, pool]
  simp only [indexedStep, Index.step, step, keys, expand, indexed_candidates]

@[csimp] theorem step_eq_indexedStep : @step = @indexedStep := by
  funext x p
  exact (indexedStep_apply x p).symm

/-- Count all edges in the pool, including unreachable ones, plus a
    visit to the start and the final empty-worklist observation.
    The bound is useful only after checking support. -/
def budget (x : Request) : Nat := edgeCount (step x) (pool x) + 2

def budget? (x : Request) : Option Nat :=
  match x.signature.result? x.start with
  | some s => if supports x s then some (budget x) else none
  | none => none

end KoreLean.Exec.Ground
