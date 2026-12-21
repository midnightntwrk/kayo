import KoreLean.Agreement
import KoreLean.Interpreter.Ground

namespace KoreLean.Exec

inductive RowReason where
  | ground (winningRank : Option Int)
  | stationary
  | discharged (priorRows : List Nat)
  deriving Inhabited, Repr, BEq

structure RowWitness where
  row : Row
  reason : RowReason
  deriving Inhabited, Repr, BEq

structure WitnessGraph where
  store : List RowWitness
  graph : List Nat
  deriving Inhabited, Repr, BEq

def graphShape (root : Pat) (rows : Certificate) : Bool :=
  let sources := rows.map Row.source
  discovered [root] rows && sources.contains root &&
    rows.all fun r => r.result.successors.all sources.contains

def sameMembers (xs ys : List Pat) : Bool := Agreement.setEq xs ys

/-- Derivation indices count backwards from the most recently checked row. -/
def selectRows (prior : Certificate) (ids : List Nat) : Option Certificate :=
  ids.mapM fun i => prior[i]?

def checkCandidates (r : Row) (claimed : Option Int) (cs : List Rule) : Bool :=
  let winners := cs.filter fun a => claimed == some (Ground.rank a)
  let live := (winners.filter fun a => !Ground.emptyResult a).map Rule.rhs
  claimed == (cs.map Ground.rank).min? &&
    sameMembers r.result.finals (if cs.isEmpty then [r.source] else []) &&
    sameMembers r.result.successors live

def checkGroundRow (x : Request) (s : KSort) (r : Row) (claimed : Option Int) : Bool :=
  Ground.supports x s && (Ground.pool x).contains r.source &&
    checkCandidates r claimed (Ground.candidates x.readings x.signature.rules r.source)

def checkStationaryRow (x : Request) (r : Row) : Bool :=
  x.signature.rules.isEmpty && r.result.finals == [r.source] && r.result.successors.isEmpty

def checkDischargedRow (prior : Certificate) (r : Row) (ids : List Nat) : Bool :=
  match selectRows prior ids with
  | none => false
  | some sub =>
    r.result.successors.isEmpty && graphShape r.source sub &&
      sameMembers r.result.finals (outputs sub)

private def checkWith (x : Request) (ground : Row → Option Int → Bool)
    (prior : Certificate) (entry : RowWitness) : Bool :=
  match entry.reason with
  | .ground rank => ground entry.row rank
  | .stationary => checkStationaryRow x entry.row
  | .discharged ids => checkDischargedRow prior entry.row ids

def checkLocal (x : Request) (s : KSort) : Certificate → RowWitness → Bool :=
  checkWith x (checkGroundRow x s)

abbrev checkRowWitness := checkLocal

@[macro_inline] def indexedLocal (x : Request) (s : KSort) : Certificate → RowWitness → Bool :=
  let supported := Ground.supports x s
  let index := Ground.buildIndex x
  checkWith x fun r rank =>
    supported && index.keys.contains r.source &&
      checkCandidates r rank (Ground.candidates x.readings (index.bucket r.source) r.source)

@[csimp] theorem checkLocal_eq_indexedLocal : @checkLocal = @indexedLocal := by
  funext x s
  unfold checkLocal indexedLocal
  apply congrArg (checkWith x)
  funext r rank
  have keys : (Ground.buildIndex x).keys.contains r.source = (Ground.pool x).contains r.source := by
    rw [Bool.eq_iff_iff]
    simp [Ground.buildIndex, Ground.pool]
  simp only [checkGroundRow, keys, Ground.indexed_candidates]

def checkStoreWith (accept : Certificate → RowWitness → Bool) :
    Certificate → List RowWitness → Option Certificate
  | prior, [] => some prior
  | prior, entry :: rest =>
    if accept prior entry then checkStoreWith accept (entry.row :: prior) rest else none

def checkStore (x : Request) (s : KSort) := checkStoreWith (checkLocal x s)

def checkWitnessGraph (x : Request) (c : WitnessGraph) : Option Certificate := do
  let s ← x.signature.result? x.start
  let checked ← checkStore x s [] c.store
  let rows ← selectRows checked c.graph
  if graphShape x.start rows && writable x (outputs rows) then some rows else none

end KoreLean.Exec
