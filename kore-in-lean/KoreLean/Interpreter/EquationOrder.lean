import KoreLean.Theory.EquationOrder

namespace KoreLean.EquationOrder

/-- Every potential competitor is kept, even if it cannot be reduced
    by the evaluator. Shape, participation and reducibility are distinct. -/
abbrev Families := Std.HashMap String (List Formula)

def add (g : Formula) (acc : Families) : Families :=
  match lhs? g.body with
  | none => acc
  | some lhs => acc.insert lhs.head.name (g :: acc.getD lhs.head.name [])

def families (sig : Signature) : Families := sig.axioms.foldr add {}

def number? (rs : Readings) (f : Formula) : Option Int :=
  Priority.resolve (selected rs) .equation f.attrs

def noEarlier (rs : Readings) (f g : Formula) : Bool :=
  if simplificationAttr g.attrs then true
  else if bare g.attrs "non-executable" &&
      selected rs Point.equationNonexec == some "outside-order" then true
  else
    match number? rs f, number? rs g with
    | some p, some q => decide (p ≤ q)
    | _, _ => decide (f = g)

/-- A sufficient check for using an equation directly, without a
    negative test at the call site. All peers at the first rank qualify.
    An ambient law such as a bare equality has no priority guard. -/
def direct (rs : Readings) (groups : Families) (f : Formula) : Bool :=
  match lhs? f.body with
  | none => true
  | some lhs =>
    (bare f.attrs "non-executable" &&
      selected rs Point.equationNonexec == some "outside-order") ||
      (groups.getD lhs.head.name []).all (noEarlier rs f)

def usable (rs : Readings) (groups : Families) : Sentence → Bool
  | .ax f => direct rs groups f
  | _ => true

end KoreLean.EquationOrder
