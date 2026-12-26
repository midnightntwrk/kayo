import KoreLean.Interpreter.Normalize.Ground

namespace KoreLean.Exec.Context

def canonical (ctx : Context) (p : Pat) :=
  if ctx.info.overloads.isEmpty then ctx.commute (ctx.idempotent false (ctx.associate p)) else p

def normalizePass (ctx : Context) (check : Pat → Pat) (cap : Nat) : Pat → Pat :=
  Pat.bottomUp fun p =>
    let p := ctx.boundedConstant (ctx.excludedValue (ctx.closedMember (ctx.hookValue p)))
    let p := ctx.twinEquality (ctx.fixedCall (ctx.sortValue p))
    let p := ctx.outputSpelling (ctx.canonical (ctx.contractIdentity (ctx.counterexample p)))
    let p := ctx.projectGuard (ctx.fuse (ctx.simplifyRoot (ctx.emptyAll (ctx.logicRoot p))))
    let p := ctx.absorb (ctx.meetEmpty (ctx.meetValues (ctx.imageMeet p)))
    let p := ctx.constantWitness cap (ctx.ownValue (ctx.instantiateWitness cap p))
    let p := ctx.equationRoot check cap (ctx.narrowScope (ctx.openWitness cap p))
    let p := ctx.tieRoot (ctx.liftTest (ctx.dropArgument cap p))
    let p := ctx.ownDefined (ctx.definedValue (ctx.emptyCall (ctx.constantImage p)))
    ctx.definedArgument (ctx.meetArgument p)

/-- Premises can themselves call functions. Recursive descent is on a
    separate depth. At depth zero only builtin and logical rules fire. -/
def checkGuard (ctx : Context) (limits : Limits) (cap : Nat) : Nat → Pat → Pat
  | 0, p => ctx.simplify p
  | n + 1, p =>
    let pass := ctx.normalizePass (ctx.checkGuard limits cap n) cap
    (iterate pass cap limits.guardPasses p).term

def normalizeWith (ctx : Context) (limits : Limits) (p : Pat) : Reduction :=
  let cap := p.nodeCount + limits.extraNodes
  let check := ctx.checkGuard limits cap limits.guardDepth
  iterate (ctx.normalizePass check cap) cap limits.passes p

def stateCases? (ctx : Context) (s : KSort) (state : Pat) (conds : List Pat) (call : Pat) :
    Option (List (Pat × Pat) × Pat) :=
  let limits : Limits := {}
  let cap := state.nodeCount + limits.extraNodes
  ctx.stuckCases? (ctx.checkGuard limits cap limits.guardDepth) s conds call

/-- Plain unary calls on canonical literals are already normal in the
    absence of equations and overloads. These recur in each ground row. -/
def plainLiteral (ctx : Context) : Pat → Bool
  | .app h [p@(.dv ..)] =>
    ctx.info.equations.isEmpty && ctx.info.overloads.isEmpty &&
    (ctx.info.plain[h.name]?).any (fun d => !hookForm d.attrs &&
      !hasAttr d.attrs "function" && !bare d.attrs "sortInjection") &&
    ctx.outputSpelling p == p
  | _ => false

/-- Checked normalization that reports `none` when an internal evaluation cut
    (ground round cap or non-stable step/node limit) prevented stability. -/
def normalizeChecked (ctx : Context) (p : Pat) : Option Pat :=
  if ctx.groundMode then
    if p.closed then ctx.groundChecked p else some p
  else if ctx.plainLiteral p then some p else
    let r := ctx.normalizeWith {} p
    if r.stop == .stable then some r.term else none

/-- Stepping and replay share one policy. Exhaustion leaves a pattern,
    never a negative conclusion about applicability. A reduction cut off
    before it is stable keeps the pattern as written. -/
def normalize (ctx : Context) (p : Pat) : Pat :=
  (ctx.normalizeChecked p).getD p

end KoreLean.Exec.Context
