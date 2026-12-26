import KoreLean.Interpreter.Normalize.Values
import KoreLean.Interpreter.Certificate

namespace KoreLean.Exec

def close (s : KSort) (p : Pat) : Pat :=
  p.freeVars.eraseDups.foldr (fun x body => .bind .ex s x body) p


/-- Region of the source blocked for later ranks and the successor contribution.
    A bottom successor may still have a nonempty blocker. -/
structure Contribution where
  blocks : Pat
  target : Pat

def unite (s : KSort) (a b : Pat) : Pat :=
  if isBot b then a else if isBot a then b else .bin .disj s a b

/-- One rule with several matches. Each match keeps its own successor. -/
def Contribution.join (s : KSort) : List Contribution → Contribution
  | [] => ⟨.bot s, .bot s⟩
  | c :: cs =>
    let rest := Contribution.join s cs
    ⟨disjoin s c.blocks rest.blocks, unite s c.target rest.target⟩

/-- The successors written in a joined target. -/
def branches : Pat → List Pat
  | .bot _ => []
  | .bin .disj _ a b => branches a ++ branches b
  | p => [p]

def splitConditions : Pat → Pat × List Pat
  | .bin .conj s p q =>
    if predicate q then
      let (base, conds) := splitConditions p
      (base, q :: conds)
    else (.bin .conj s p q, [])
  | p => (p, [])

/-- Re-entering a cycle with the same guard must not grow a tower of ceils.
    Preserve the first occurrence of each condition along a path. -/
def attach (s : KSort) (conds : List Pat) (target : Pat) : Pat :=
  let (base, extra) := splitConditions target
  let allConds := (conds.reverse ++ extra.reverse).eraseDups
  if allConds.any (fun a => allConds.any (complement a)) then .bot s
  else allConds.foldl (conjoin s) base

/-- The loop accumulates targets in reverse order. Here the input list
    is already in discovery order, after reversing that accumulator. -/
def Guards.conditioned (s : KSort) (cs ps : List Pat) : List Pat :=
  ((ps.map (attach s cs)).filter fun a => !isBot a).eraseDups

def Guards.finish (s : KSort) (cs : List Pat) (e : Expansion) : Expansion :=
  ⟨Guards.conditioned s cs e.finals, Guards.conditioned s cs e.successors⟩

end KoreLean.Exec
