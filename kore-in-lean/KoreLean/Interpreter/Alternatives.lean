import KoreLean.Interpreter.Normalize
import KoreLean.Validity

/-! Negative P3 evidence. For a given application collect consequences
    from the model laws, the ordinary reducer, and each retained equation.
    A contradiction can live entirely in an equation the ordinary search
    would skip after its first success. -/

namespace KoreLean.Exec.Conflict

/-- Both forms below are *equalities* in any model. The audit is
    independent of the operational convention for choosing a residual. -/
inductive Witness where
  | incompatible (call a b : Pat)
  | multiple (call unionTerm : Pat)
  deriving Inhabited, Repr, DecidableEq

def one (ctx : Context) (h : Head) (ps : List Pat) (cap : Nat)
    (eqn : Equation) : Option Pat := do
  let check := ctx.checkGuard {} cap ({} : Limits).guardDepth
  let rhs ← ctx.reduceEquation? check cap h ps eqn
  return ctx.normalize (ctx.retain (.app h ps) rhs)

/-- Include the original application for its written one-value or
    definedness evidence. A hook may be undefined on the very same input. -/
def alternatives (ctx : Context) (h : Head) (ps : List Pat) : List Pat :=
  let raw := Pat.app h ps
  if !raw.closed && ctx.groundMode then [raw] else
  let cap := raw.nodeCount + ({} : Limits).extraNodes
  let peers := match ctx.info.equations[h.name]? with
    | none => []
    | some group => group.filterMap (one ctx h ps cap)
  raw :: ctx.normalize raw :: peers

def disjoint (ctx : Context) (a b : Pat) : Bool :=
  ctx.apart a b || ctx.apart b a

def incompatible (ctx : Context) (a b : Pat) : Bool :=
  disjoint ctx a b && (ctx.inhabited a || ctx.inhabited b)

def parts : Pat → List Pat
  | .bin .disj _ a b => parts a ++ parts b
  | p => [p]

def many (ctx : Context) (p : Pat) : Bool :=
  let live := (parts p).filter ctx.inhabited
  live.any fun a => live.any (disjoint ctx a)

def against (ctx : Context) (raw : Pat) (xs : List Pat) (a : Pat) : Option Witness :=
  if ctx.atMostOne raw && many ctx a then some (.multiple raw a)
  else (xs.find? (incompatible ctx a)).map (Witness.incompatible raw a)

/-- Only positive facts can establish a clash. Unknown calls, unresolved
    overlaps, growth cutoffs and resource exhaustion supply no premise. -/
def inspect (ctx : Context) (p : Pat) : Option Witness := do
  let .app h ps := p | none
  let some _ := ctx.sig.result? p | none
  guard (P1.patternOK ctx.sig [] p)
  let xs := alternatives ctx h ps
  xs.findSome? (against ctx p xs)

def applications : Pat → List Pat := Pat.fold fun p children =>
  match p with
  | .app .. => p :: children.flatten
  | _ => children.flatten

/-- Explicit queries are permitted even when the expression never
    occurs in an execution. This checks model existence, not reachability. -/
def audit (host : Builtin.Host) (x : Request) (queries : List Pat) : Option Witness :=
  if (P1.refusal x).isNone then
    let ctx := Context.make x host
    queries.findSome? (inspect ctx)
  else none

def start (host : Builtin.Host) (x : Request) : Option Witness :=
  audit host x (applications x.start)

end KoreLean.Exec.Conflict
