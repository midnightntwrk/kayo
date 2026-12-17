import KoreLean.Schemas.Fill

namespace KoreLean.Exec

/-- The executable works on the instance. Semantic comparisons still
    use the source rule, including its original attributes and formula. -/
structure Ranked where
  rank : Int
  row : Schemas.Instance
  deriving Inhabited

abbrev Ranked.rule (i : Ranked) : Rule := i.row.source

namespace Schedule

def number (rs : Readings) (r : Rule) : Option Int :=
  Priority.resolve (selected rs) .rewrite r.attrs

def rank (rs : Readings) (r : Schemas.Instance) : Ranked := ⟨(number rs r.source).getD 0, r⟩

def before (a b : Ranked) : Bool := decide (a.rank ≤ b.rank)

def issue (_rs : Readings) (rules : List Schemas.Instance) : Option End :=
  if rules.any (fun r => !(r.lhs.finalForm && r.rhs.finalForm)) then
    some (.unsupported "unsupported:connective")
  else if rules.any (fun r => r.freeVars.any Var.isSet) then
    some (.unsupported "unsupported:setvar")
  else none

def comparable (rs : Readings) (rules : List Ranked) : Bool :=
  decide (rules.length ≤ 1) || rules.all (fun i => (number rs i.rule).isSome)

end Schedule

/-- The configuration sort determines each applicable schema's parameters.
    Incompatible schemas drop out before priority comparison. A lone row
    needs no numerical priority even if it has infinitely many matches. -/
def schedule (sig : Signature) (s : KSort) (rs : Readings := []) : Except End (List Ranked) :=
  match Schemas.compile sig s with
  | none => .error (.unsupported "unsupported:sortvar")
  | some rules =>
    let rows := rules.map (Schemas.settle rs)
    match Schedule.issue rs rows with
    | some e => .error e
    | none => .ok ((rows.map (Schedule.rank rs)).mergeSort Schedule.before)

end KoreLean.Exec
