import KoreLean.Interpreter.Step
import KoreLean.Obligations

namespace KoreLean.Exec

/-- Top-level disjunction contributes both branches. A bottom branch
    contributes none. Never distribute through a binder or application. -/
def collectFinals : Pat → List Pat → List Pat
  | .bot _, tail => tail
  | .bin .disj _ a b, tail => collectFinals a (collectFinals b tail)
  | p, tail => p :: tail

/-- An inert data tree has no logical reduction, explicit equation,
    hooked operation or alias to evaluate. -/
def dataNode (plain : Bool) : Pat → Bool
  | .app .. => plain
  | .dv .. | .var .. | .top .. => true
  | _ => false

def inert (x : Request) : Bool :=
  let sig := x.signature
  let plain := unopposed sig && sig.declarations.all fun d => (Builtin.hookName? d.attrs).isNone
  x.start.every (dataNode plain)

/-- At a configuration with no rewrite rules, functions still have
    equations. Use the ordinary bounded reducer and retain a writable
    residual. Splitting is linear and leaves the order of branches intact. -/
def stationaryTerms (x : Request) (host : Builtin.Host) : List Pat :=
  if x.start.closed && x.start.finalForm && !inert x then
    let qs := collectFinals ((Context.make x host).normalize x.start) []
    if writable x qs then qs else [x.start]
  else [x.start]

/-- A replay can supply arbitrary rows. Normalize only the checked start.
    With no rules every other row is a sound identity row. -/
def stationaryStep (x : Request) (host : Builtin.Host) : Stepper := fun p =>
  .ok ⟨if p == x.start then stationaryTerms x host else [p], []⟩

end KoreLean.Exec
