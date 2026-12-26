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
    equations. Gate non-identity fixpoints and internal evaluation cuts
    instead of returning silent unreduced finals. -/
def stationaryTerms? (x : Request) (host : Builtin.Host) : Except End (List Pat) :=
  if !x.start.finalForm then .error (.unsupported "unsupported:fixpoint")
  else if x.start.closed && !inert x then
    match (Context.make x host).normalizeChecked x.start with
    | none => .error (.unsupported "unsupported:search-bound")
    | some norm =>
      let qs := collectFinals norm []
      .ok (if writable x qs then qs else [x.start])
  else .ok [x.start]

def stationaryTerms (x : Request) (host : Builtin.Host) : List Pat :=
  match stationaryTerms? x host with
  | .ok qs => qs
  | .error _ => [x.start]

/-- A replay can supply arbitrary rows. Normalize only the checked start.
    With no rules every other row is a sound identity row. -/
def stationaryStep (x : Request) (host : Builtin.Host) : Stepper := fun p =>
  if !p.finalForm then .error (.unsupported "unsupported:fixpoint")
  else if p == x.start then (stationaryTerms? x host).map fun qs => ⟨qs, []⟩
  else .ok ⟨[p], []⟩

private def stationaryTermsPrepared (x : Request) (ctx : Thunk Context) : Except End (List Pat) :=
  if !x.start.finalForm then .error (.unsupported "unsupported:fixpoint")
  else if x.start.closed && !inert x then
    match ctx.get.normalizeChecked x.start with
    | none => .error (.unsupported "unsupported:search-bound")
    | some norm =>
      let qs := collectFinals norm []
      .ok (if writable x qs then qs else [x.start])
  else .ok [x.start]

def stationaryStepPrepared (x : Request) (ctx : Thunk Context) : Stepper := fun p =>
  if !p.finalForm then .error (.unsupported "unsupported:fixpoint")
  else if p == x.start then (stationaryTermsPrepared x ctx).map fun qs => ⟨qs, []⟩
  else .ok ⟨[p], []⟩

theorem stationaryStepPrepared_eq (x : Request) (host : Builtin.Host) (ctx : Thunk Context)
    (prepared : ctx.get = Context.make x host) :
    stationaryStepPrepared x ctx = stationaryStep x host := by
  funext p
  simp only [stationaryStepPrepared, stationaryStep, stationaryTermsPrepared, stationaryTerms?, prepared]

end KoreLean.Exec
