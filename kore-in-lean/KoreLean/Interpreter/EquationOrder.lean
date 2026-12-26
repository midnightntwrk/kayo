import KoreLean.Theory.EquationOrder

namespace KoreLean.EquationOrder

/-- Every potential competitor is kept, even if it cannot be reduced
    by the evaluator. Shape, participation and reducibility are distinct. -/
structure Family where
  members : List Formula
  runs : List Attrs
  covers : ∀ g ∈ members, g.attrs ∈ runs

def Family.empty : Family := ⟨[], [], by simp⟩

def Family.push (b : Family) (g : Formula) : Family where
  members := g :: b.members
  runs := if b.runs.head? == some g.attrs then b.runs else g.attrs :: b.runs
  covers := by
    intro h mem
    split
    next same =>
      rcases List.mem_cons.mp mem with rfl | old
      · exact List.mem_of_mem_head? (eq_of_beq same)
      · exact b.covers h old
    next =>
      rcases List.mem_cons.mp mem with rfl | old
      · exact .head _
      · exact .tail _ (b.covers h old)

abbrev Families := Std.HashMap String Family

def add (g : Formula) (acc : Families) : Families :=
  match lhs? g.body with
  | none => acc
  | some lhs => acc.insert lhs.head.name ((acc.getD lhs.head.name .empty).push g)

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

def noEarlierAt (rs : Readings) (f : Formula) (rank : Option Int) (g : Formula) : Bool :=
  if simplificationAttr g.attrs then true
  else if bare g.attrs "non-executable" &&
      selected rs Point.equationNonexec == some "outside-order" then true
  else
    match rank, number? rs g with
    | some p, some q => decide (p ≤ q)
    | _, _ => decide (f = g)

def Family.first (b : Family) (rs : Readings) (f : Formula) : Bool :=
  (number? rs f).any fun n =>
    b.runs.all fun attrs => (Priority.resolve (selected rs) .equation attrs).any (n ≤ ·)

/-- A sufficient check for using an equation directly, without a
    negative test at the call site. All peers at the first rank qualify.
    An ambient law such as a bare equality has no priority guard. -/
def direct (rs : Readings) (groups : Families) (f : Formula) : Bool :=
  match lhs? f.body with
  | none => true
  | some lhs =>
    (bare f.attrs "non-executable" &&
      selected rs Point.equationNonexec == some "outside-order") ||
      let b := groups.getD lhs.head.name .empty
      b.first rs f || b.members.all (noEarlier rs f)

def usable (rs : Readings) (groups : Families) : Sentence → Bool
  | .ax f => direct rs groups f
  | _ => true

end KoreLean.EquationOrder
