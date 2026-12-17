import KoreLean.BoundaryAxioms

namespace KoreLean.Boundary.Evidence

def family (e : Evidence) (n : String) : List String :=
  if e.member n then component (e.overloads.map (fun pair => (pair.left, pair.right))) n
  else []

def closed (e : Evidence) (n : String) : Bool := Id.run do
  if !e.policy.overloadEqual then return false
  let names := e.family n
  if names.isEmpty || names.any e.equatedMember then return false
  if e.overloads.any (fun edge => edge.kind == .unread && names.contains edge.left) then
    return false
  let members := e.constructors.filter (fun a => names.contains a.value.name)
  let ds := members.map Located.value
  if ds.length != names.length || !names.all (fun k => ds.any (·.name == k)) then return false
  if ds.any (fun d => !d.params.isEmpty || hasLaw d || hasUnit d.attrs ||
      (d.result :: d.args).any e.relation.cycle) then return false
  return e.relation.meetClosed ds

private def sourceOf (e : Evidence) (n : String) : Option Site :=
  let found := e.readings.find? fun a =>
    a.unread && (applications a.ax.value.body).any (·.name == n)
  found.map fun a => a.ax.site

private def missing (e : Evidence) (a : Decl) (fact : Fact) (others : List String := []) (extra : List String := []) :
    Reason := Id.run do
  let names := a.value.name :: others
  for n in names ++ extra do
    if let some site := e.sourceOf n then
      let ref := site.moduleName ++ "#" ++ toString (site.sentence.getD 0)
      return ⟨a.site, .factInUnreadAxiom fact, names ++ [ref]⟩
  return ⟨a.site, .unstatedFact fact, names⟩

def oneValue (e : Evidence) (d : SymbolDecl) : Bool :=
  e.facts.contains (.one d.name) || (e.policy.functional && hasAttr d.attrs "functional")

def oneWay (e : Evidence) (d : SymbolDecl) (repaired : Bool := false) : Bool :=
  d.args.isEmpty || e.facts.contains (.injective d.name) || e.constructorNoConfusion d ||
    (e.policy.injective && hasAttr d.attrs "injective" && !repaired)

def requiresApart (e : Evidence) (a b : SymbolDecl) : Bool :=
  a.result == b.result && !e.linked a.name b.name && !e.apart a.name b.name &&
    !(e.constructorNoConfusion a && e.constructorNoConfusion b)

private def unitExempt (e : Evidence) (d : SymbolDecl) : Bool :=
  match unitShape e.text e.relation d with
  | .absent | .void => false
  | _ => true

private def pairIssue (e : Evidence) (a b : Decl) : Option Reason := Id.run do
  let d := a.value
  let f := b.value
  if hasLaw f || e.unitExempt f || !e.requiresApart d f then return none
  let member := e.member d.name
  let other := e.member f.name
  let family := (e.family d.name).contains f.name
  let marked := fun x : SymbolDecl => hasAttr x.attrs "constructor"
  let outsideFamily := fun x : SymbolDecl =>
    !e.member x.name && marked x && !hasAttr x.attrs "anywhere"
  if (family && e.closed d.name) || (e.closed d.name && outsideFamily f) ||
      (outsideFamily d && e.closed f.name) then return none
  if (member || other) && ((marked d && marked f) || family ||
      (member && marked f && !other) || (!member && marked d)) then
    return some ⟨a.site, .overloadMemberFact .apart, [d.name, f.name]⟩
  return some (e.missing a .apart [f.name])

def injectionAt (e : Evidence) (sub sup : KSort) : String :=
  e.injection ++ Printer.braces [Printer.sortText sub, Printer.sortText sup]

private def injectionIssues (e : Evidence) (a : Decl) : List Reason :=
  let d := a.value
  let linked := e.overloads.any fun edge => edge.kind != .top &&
    (edge.left == d.name || edge.right == d.name)
  if linked || e.apart d.name e.injection then []
  else (e.relation.below d.result).filterMap fun sub =>
    if e.relation.fits d.result sub then none
    else if e.member d.name && d.result != .app "SortK" [] then
      if e.closed d.name then none
      else some ⟨a.site, .overloadMemberFact .apart, [d.name, e.injectionAt sub d.result]⟩
    else if e.policy.injectionApart && !e.member d.name && !hasAttr d.attrs "anywhere" &&
        d.result != .app "SortK" [] then none
    else some (e.missing a .apart [e.injectionAt sub d.result] [e.injection])

private def declarationIssues (e : Evidence) (a : Decl) (later : List Decl) : List Reason := Id.run do
  let d := a.value
  if hasLaw d then return [⟨a.site, .lawOnConstructor, [d.name]⟩]
  let mut issues : List Reason := []
  if !e.oneValue d then
    if e.facts.any (fun | .instanceOnly h => h.name == d.name | _ => false) then
      issues := [⟨a.site, .oneValueAtSomeInstances, [d.name]⟩]
    else issues := [e.missing a .oneValue]
  match unitShape e.text e.relation d with
  | .law _ => return issues
  | .unresolved => return ⟨a.site, .unitShapeOpen, [d.name]⟩ :: issues
  | _ => pure ()
  if !e.oneWay d then
    if e.member d.name then
      if !e.closed d.name then issues := ⟨a.site, .overloadMemberFact .oneWay, [d.name]⟩ :: issues
    else issues := e.missing a .oneWay :: issues
  return issues.reverse ++ later.filterMap (e.pairIssue a) ++ e.injectionIssues a

def constructorIssues (e : Evidence) : List Reason :=
  e.constructors.zipIdx.flatMap fun (d,i) => e.declarationIssues d (e.constructors.drop (i+1))

end KoreLean.Boundary.Evidence
