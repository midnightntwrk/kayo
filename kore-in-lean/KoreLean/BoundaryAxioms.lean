import KoreLean.BoundaryForms
import KoreLean.BoundaryAliases

namespace KoreLean.Boundary

inductive Kind where
  | claim
  | repair (entry : String)
  | fact (written : Written)
  | cover (stated : Cover)
  | overload (link : Overload)
  | rewrite
  | equation
  | anywhere
  | unread (form : String)
  deriving Inhabited, Repr

structure Reading where
  ax : AxiomAt
  kind : Kind
  issues : List Reason := []
  deriving Inhabited, Repr

def Reading.theory (a : Reading) : Bool :=
  match a.kind with
  | .claim | .repair _ | .unread _ => false
  | .overload e => e.kind != .unread
  | _ => true

def Reading.unread (a : Reading) : Bool :=
  match a.kind with
  | .unread _ => true
  | .overload e => e.kind == .unread
  | _ => false

def Reading.anywhere (a : Reading) : Bool :=
  match a.kind with
  | .anywhere => true
  | _ => false

private def classify (t : Text) (r : Subsorts) (a : AxiomAt) (expanded : Pat) : Kind := Id.run do
  let f := a.value
  if let some entry := repair? t r f.params expanded then return .repair entry
  if !f.params.isEmpty && unitNoConfusion t r expanded then
    if let some fact := fact? t {f with body := expanded} then return .fact fact
    return .unread "parametric-variant"
  if let some fact := fact? t f then return .fact fact
  if let some cover := cover? t a then return .cover cover
  if hasOverload f.conventions then
    if let some link := overload? t a then return .overload link
    return .unread "overload"
  if let .bin .rewrites _ _ _ := f.body then return .rewrite
  let heads := (equations f.body).filterMap fun pair => head? pair.1
  if heads.any t.anywhere then return .anywhere
  if heads.any (fun n => t.function n || t.constructor n) then return .equation
  return .unread (if heads.isEmpty then unreadForm f.body else "unmarked-equation")

private def readTheoryAxiom (t : Text) (r : Subsorts) (a : AxiomAt) : Reading := Id.run do
  let (expanded, stops) := match repairBody t a with
    | .ok p => (p, [])
    | .error issue => (a.value.body, [issue])
  let kind := classify t r a expanded
  let mut issues := stops
  match kind with
  | .unread form => issues := ⟨a.site, .unreadAxiom form, []⟩ :: issues
  | .overload edge =>
    if edge.kind == .unread then issues := ⟨a.site, .unreadAxiom "overload", []⟩ :: issues
  | .fact _ =>
    if !a.value.params.isEmpty && unitNoConfusion t r expanded then
      let law := (applications expanded).find? fun h =>
        match t.sole h.name with
        | some d => match unitShape t r d with | .law _ => true | _ => false
        | none => false
      if let some h := law then issues := ⟨a.site, .variantBesideUnitLaw, [h.name]⟩ :: issues
  | _ => pure ()
  return ⟨a, kind, issues⟩

/-- t217 sets simplification claims aside before the recursive alias check
    on theory axioms (t481). The optional t446 receipt ignores attributes,
    so we still inspect the expanded or written shape.
    Failure to expand a claim imposes no obligation on the theory. -/
def readAxiom (t : Text) (r : Subsorts) (a : AxiomAt) : Reading :=
  if simplificationAttr a.value.attrs then
    let body := (repairBody t a).toOption.getD a.value.body
    if (CellErratum.direct? t.sorts t.symbols a.value.params body).isSome then
      ⟨a, .repair CellErratum.entry, []⟩
    else ⟨a, .claim, []⟩
  else readTheoryAxiom t r a

theorem simplification_set_aside (t : Text) (r : Subsorts) (a : AxiomAt)
    (claim : simplificationAttr a.value.attrs = true) :
    (readAxiom t r a).issues = [] ∧ (readAxiom t r a).theory = false ∧
      (readAxiom t r a).unread = false := by
  simp only [readAxiom, claim, ite_true]
  split <;> exact ⟨rfl, rfl, rfl⟩

structure Evaluation where
  ax : AxiomAt
  name : String
  rhs : Pat
  anywhere : Bool
  deriving Inhabited, Repr

def Evaluation.repaired (e : Evaluation) : Bool :=
  head? e.rhs == some e.name || bare e.rhs

def Evaluation.keyed (e : Evaluation) : Bool := hasAttr e.ax.value.attrs "anywhere"

def Evaluation.unconditional (e : Evaluation) : Bool :=
  match e.ax.value.body with
  | .bin .imp _ p _ => allTop p
  | _ => false

private def evaluations (t : Text) (a : Reading) : List Evaluation :=
  let collect := fun (anywhere : Bool) =>
    (equations a.ax.value.body).filterMap fun (lhs,rhs) => do
      let name ← head? lhs
      guard (if anywhere then t.anywhere name else t.function name)
      return Evaluation.mk a.ax name rhs anywhere
  match a.kind with
  | .anywhere => collect true
  | .equation => collect false
  | _ => []

/-- A boundary reading records which default conventions discharge a
    missing written fact. It is independent of user-selected run readings. -/
structure Policy where
  functional : Bool
  injective : Bool
  constructorNoConfusion : Bool
  constructorNoJunk : Bool
  injectionApart : Bool
  overloadEqual : Bool
  congruenceApart : Bool
  deriving Inhabited, Repr

def compilerDefaults : Policy :=
  { functional := true, injective := true, constructorNoConfusion := true,
    constructorNoJunk := true, injectionApart := true, overloadEqual := true,
    congruenceApart := true }

structure Evidence where
  policy : Policy
  text : Text
  relation : Subsorts
  readings : List Reading
  facts : List Written
  covers : List Cover
  overloads : List Overload
  evals : List Evaluation
  constructors : List Decl
  evaluated : List Decl

namespace Evidence

def collect (policy : Policy) (t : Text) : Evidence :=
  let relation := Subsorts.read t
  let readings := t.axioms.map (readAxiom t relation)
  let facts := readings.filterMap fun a => match a.kind with
    | .fact w => some w
    | _ => none
  let covers := readings.filterMap fun a => match a.kind with
    | .cover c => if c.generators.contains .vacuous then none else some c
    | _ => none
  let overloads := readings.filterMap fun a => match a.kind with
    | .overload link => some link
    | _ => none
  let evals := readings.flatMap (evaluations t)
  let evalAt := fun n => evals.any (fun e => e.anywhere && e.name == n)
  let constructors := t.declarations.filter fun a =>
    let d := a.value
    !excluded d && !evalAt d.name &&
      (hasAttr d.attrs "constructor" || hasAttr d.attrs "anywhere" || !t.hooked d.result)
  let evaluated := t.declarations.filter fun a =>
    let d := a.value
    !d.hooked && evalAt d.name && !(d.args.isEmpty &&
      evals.any (fun e => e.anywhere && e.name == d.name && e.unconditional))
  ⟨policy, t, relation, readings, facts, covers, overloads, evals, constructors, evaluated⟩

def repairs (e : Evidence) : List Repair :=
  e.readings.filterMap fun a =>
    match a.kind with
    | .repair key =>
      let scope := if key == CellErratum.entry then some CellCollection.scopeEntry else none
      some ⟨a.ax.site, key, scope⟩
    | .anywhere =>
      if e.evals.any (fun v => v.ax.site == a.ax.site && v.repaired)
      then some ⟨a.ax.site, "t493-same-head-anywhere", none⟩ else none
    | _ => none

def member (e : Evidence) (n : String) : Bool :=
  e.overloads.any fun edge => edge.left == n || edge.right == n

def linked (e : Evidence) (n m : String) : Bool :=
  e.overloads.any fun edge => edge.kind != .top &&
    ((edge.left == n && edge.right == m) || (edge.left == m && edge.right == n))

def apart (e : Evidence) (n m : String) : Bool :=
  e.facts.contains (.apart n m) || e.facts.contains (.apart m n)

def evalAt (e : Evidence) (n : String) : Bool :=
  e.evals.any fun v => v.anywhere && v.name == n

def injection (e : Evidence) : String :=
  (e.text.injections.head?.map (fun a => a.value.name)).getD "inj"

def constructorNoConfusion (e : Evidence) (d : SymbolDecl) : Bool :=
  e.policy.constructorNoConfusion && e.text.constructor d.name && !e.member d.name && !hasLaw d &&
    match unitShape e.text e.relation d with
    | .absent | .void => true
    | _ => false

def marked (e : Evidence) (n : String) : Bool :=
  e.text.declarations.any (fun a => a.value.name == n && e.constructorNoConfusion a.value)

def equated (e : Evidence) (a : Reading) : List String :=
  let heads := fun p : Pat => match p with | Pat.app h _ => some h.name | _ => none
  let observed := fun n => e.text.function n || (e.evalAt n && !e.marked n)
  (equations a.ax.value.body).flatMap fun (lhs, rhs) =>
    let ns := [lhs, rhs].filterMap heads
    if ns.any observed then [] else ns

def equatedMember (e : Evidence) (n : String) : Bool :=
  e.readings.any fun a => match a.kind with
    | .equation => (e.equated a).contains n
    | _ => false

def equationIssues (e : Evidence) (a : Reading) : List Reason :=
  match a.kind with
  | .overload link =>
    if link.kind == .equation && e.apart link.left link.right then
      [⟨a.ax.site, .overloadVsNoConfusion, [link.left, link.right]⟩]
    else []
  | .equation | .anywhere =>
    let check := !a.anywhere || e.evals.any (fun v => v.ax.site == a.ax.site && e.marked v.name)
    if check then ((e.equated a).filter e.marked).map fun n => ⟨a.ax.site, .equatedConstructor, [n]⟩
    else []
  | _ => []

def rhsIssues (e : Evidence) : List Reason :=
  e.evals.filterMap fun v =>
    if oneValued v.rhs then none
    else some ⟨v.ax.site, .manyValuedRightSide, [v.name, connective v.rhs]⟩

end Evidence
end KoreLean.Boundary
