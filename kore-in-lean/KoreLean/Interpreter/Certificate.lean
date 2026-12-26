import KoreLean.Rewriting

namespace KoreLean.Exec

structure Expansion where
  finals : List Pat
  successors : List Pat
  deriving Inhabited, Repr, BEq

structure Row where
  source : Pat
  result : Expansion
  deriving Inhabited, Repr, BEq

abbrev Certificate := List Row
abbrev Stepper := Pat → Except End Expansion

def fanout (step : Stepper) (p : Pat) : Nat :=
  match step p with
  | .ok e => e.successors.length
  | .error _ => 0

def edgeCount (step : Stepper) : List Pat → Nat
  | [] => 0
  | p :: ps => fanout step p + edgeCount step ps

def outputs (rows : Certificate) := rows.flatMap (fun r => r.result.finals)

def replayRow (step : Stepper) (r : Row) : Bool :=
  match step r.source with
  | .ok e => e.finals == r.result.finals && e.successors == r.result.successors
  | .error _ => false

/-- Check the positive direction in discovery order. Every source must
    already have been introduced by the root or an earlier expansion. -/
def discovered (known : List Pat) : Certificate → Bool
  | [] => true
  | r :: rs => known.contains r.source && discovered (r.result.successors ++ known) rs

/-- Closure is checked even for revisited targets and the empty certificate. -/
def check (step : Stepper) (root : Pat) (rows : Certificate) : Bool :=
  let sources := rows.map Row.source
  discovered [root] rows && sources.contains root &&
    rows.all fun r => replayRow step r && r.result.successors.all sources.contains

/-- Use hash buckets only for search. Replay does not trust any hash equality. -/
def fingerprint : Pat → UInt64 := Pat.fold fun p hashes =>
  let seed := match p with
    | .var x => hash x.name
    | .app h _ => hash h.name
    | .lit t | .dv _ t => hash t
    | _ => 0
  hashes.foldl mixHash seed

structure Work where
  todo : List Pat
  seen : Std.HashMap UInt64 (List Pat) := {}
  log : Certificate := []

inductive Tick where
  | halt (result : Except End Certificate)
  | progress (work : Work)

def Work.record (w : Work) (p : Pat) (ps : List Pat) (result : Expansion) : Work :=
  let key := fingerprint p
  { todo := result.successors ++ ps
    seen := w.seen.insert key (p :: w.seen.getD key [])
    log := ⟨p, result⟩ :: w.log }

def advance (step : Stepper) (w : Work) : Tick :=
  match w.todo with
  | [] => .halt (.ok w.log.reverse)
  | p :: ps =>
    let key := fingerprint p
    let bucket := w.seen.getD key []
    if bucket.contains p then
      .progress { w with todo := ps }
    else
      match step p with
      | .error e => .halt (.error e)
      | .ok result => .progress (w.record p ps result)

def search (step : Stepper) (w : Work) : Nat → Option (Except End Certificate)
  | 0 => none
  | n + 1 =>
    match advance step w with
    | .halt result => some result
    | .progress work => search step work n

def explore (step : Stepper) (root : Pat) (budget : Nat) :=
  search step { todo := [root] } budget

end KoreLean.Exec
