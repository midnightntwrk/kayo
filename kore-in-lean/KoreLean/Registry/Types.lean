import KoreLean.Signature

/-! A catalogue entry may contain several independent questions. Its
    citation alone is insufficient to identify a parameter. Fixed defaults
    and policies that choose at each use have different types. -/

namespace KoreLean.Registry

inductive Decision where
  | fixed (reading : String)
  | policy (name : String) (picks : List String)
  | undecided
  deriving DecidableEq, Repr

structure Parameter where
  point : Point
  question : Option String
  alternatives : List String
  decision : Decision
  deriving DecidableEq, Repr

abbrev Table := List Parameter

def Parameter.readingId (p : Parameter) (value : String) : String :=
  let sub := match p.question with
    | none => ""
    | some name => "/" ++ name
  p.point.entry ++ sub ++ "#" ++ value

def executablePolicies : List String :=
  ["least-candidate", "nonnegative-numeral-else-unstated",
   "stated-value-else-none", "meet-closed-family", "either-form-value",
   "per-case", "unsigned-index-else-none"]

def recognizedPolicy (name : String) : Bool := executablePolicies.contains name

def Parameter.policy? (p : Parameter) : Option String :=
  match p.decision with
  | .policy name _ => if recognizedPolicy name then some name else none
  | _ => none

def Parameter.wellFormed (p : Parameter) : Bool :=
  !p.point.key.isEmpty && p.point.entry.startsWith "kk:" &&
  !p.alternatives.isEmpty && decide p.alternatives.Nodup &&
  match p.decision with
  | .fixed v => p.alternatives.contains v
  | .policy n vs => !n.isEmpty && recognizedPolicy n && !vs.isEmpty && vs.all p.alternatives.contains
  | .undecided => true

def wellFormed (ps : Table) : Bool :=
  ps.all Parameter.wellFormed && decide (ps.map (fun p => p.point.key)).Nodup &&
    decide (ps.map (fun p => (p.point.entry, p.question))).Nodup

def Parameter.values (p : Parameter) : List String :=
  p.alternatives ++ p.policy?.toList

def Allowed (ps : Table) (key v : String) : Prop :=
  ∃ p ∈ ps, p.point.key = key ∧ v ∈ p.values

def allows (ps : Table) (key v : String) : Bool :=
  ps.any fun p => p.point.key == key && p.values.contains v

def Valid (ps : Table) (rs : Readings) : Prop :=
  (rs.map Prod.fst).Nodup ∧ ∀ kv ∈ rs, Allowed ps kv.1 kv.2

def accepts (ps : Table) (rs : Readings) : Bool :=
  decide (rs.map Prod.fst).Nodup && rs.all fun kv => allows ps kv.1 kv.2

/-- This is the registry component of a standard's admissibility test.
    A standard can impose further joint constraints on choices. -/
def Admissible (ps : Table) (c : Choice) : Prop :=
  ∀ p ∈ ps, c p.point.key ∈ p.values

/-- Fixed hypotheses alone, for clients that handle policy sites themselves. -/
def fixedDefaults (ps : Table) : Readings :=
  ps.filterMap fun p =>
    match p.decision with
    | .fixed v => some (p.point.key, v)
    | _ => none

def Parameter.executionDefault? (p : Parameter) : Option String :=
  match p.decision with
  | .fixed v => some v
  | .policy _ _ => p.policy?
  | .undecided => none

def executionDefaults (ps : Table) : Readings :=
  ps.filterMap fun p => p.executionDefault?.map fun v => (p.point.key, v)

/-- The policy is evaluated at each site, after explicit overrides. -/
def withDefaults (ps : Table) (rs : Readings) : Readings :=
  rs ++ (executionDefaults ps).filter (fun kv => (rs.lookup kv.1).isNone)

inductive Resolution where
  | given (value : String)
  | fromDefault (value : String)
  | consult (policy : String) (picks : List String)
  | openPoint (point : Point)
  deriving Repr, DecidableEq

def resolve (p : Parameter) (rs : Readings) (useDefaults : Bool) : Resolution :=
  match selected rs p.point with
  | some v => .given v
  | none =>
    if useDefaults then
      match p.decision with
      | .fixed v => .fromDefault v
      | .policy name picks => if recognizedPolicy name then .consult name picks else .openPoint p.point
      | .undecided => .openPoint p.point
    else .openPoint p.point

end KoreLean.Registry
