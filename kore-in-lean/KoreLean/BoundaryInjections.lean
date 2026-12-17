import KoreLean.BoundaryConstructors

namespace KoreLean.Boundary.Evidence

private def atSort (e : Evidence) (s : KSort) : List Decl :=
  e.constructors.filter fun a => a.value.result == s

def noJunk (e : Evidence) (s : KSort) : Bool :=
  e.covers.any (·.sort == s) || (e.policy.constructorNoJunk && !(e.atSort s).isEmpty &&
    (e.atSort s).all (fun a => hasAttr a.value.attrs "constructor"))

private def coverIssues (e : Evidence) (c : Cover) : List Reason := Id.run do
  let mut issues : List Reason := []
  let unlisted := (e.atSort c.sort).filterMap fun a =>
    if hasAttr a.value.attrs "constructor" && !c.generators.contains (.symbol a.value.name) then
      some a.value.name else none
  if !unlisted.isEmpty then issues := [⟨c.site, .noJunkOmitsConstructor, unlisted⟩]
  let missing := (e.relation.below c.sort).filter fun sub =>
    sub != c.sort && !c.generators.any fun
      | .injection above => e.relation.fits sub above
      | _ => false
  if !missing.isEmpty then
    issues := ⟨c.site, .noJunkOmitsSubsort, (c.sort :: missing).map Printer.sortText⟩ :: issues
  return issues

def noJunkIssues (e : Evidence) : List Reason :=
  let sorts := (e.constructors.map (fun a => a.value.result)).eraseDups
  let absent := sorts.filterMap fun s => do
    guard (!e.noJunk s)
    let ds := e.atSort s
    let first ← ds.head?
    let unmarked := ds.filterMap fun a =>
      if !hasAttr a.value.attrs "constructor" then some a.value.name else none
    return Reason.mk first.site .noJunkUnstated (Printer.sortText s :: unmarked)
  absent ++ e.covers.flatMap e.coverIssues

private def unscoped (e : Evidence) (s : KSort) : Bool :=
  e.text.hooked s ||
  e.text.declarations.any (fun a => a.value.result == s && (e.evalAt a.value.name ||
    (e.text.function a.value.name && !e.noJunk s))) ||
  (e.atSort s).any (fun a => hasAttr a.value.attrs "anywhere" || e.member a.value.name ||
    hasLaw a.value || hasUnit a.value.attrs)

private def meets (e : Evidence) (site : Site) (sup : KSort) : List Reason :=
  let below := e.relation.below sup
  below.zipIdx.flatMap fun (a,i) =>
    (below.drop (i+1)).filterMap fun b =>
      if !e.relation.fits a b && !e.relation.fits b a &&
          (e.relation.below a).any (fun sub => e.relation.holds sub b) &&
          e.unscoped a && e.unscoped b then
        some ⟨site, .injectionsMeetUnruled, [sup,a,b].map Printer.sortText⟩
      else none

private def relationIssues (e : Evidence) (a : AxiomAt) : List Reason :=
  match subsort? a with
  | none => []
  | some (sub,sup) =>
    let issue := if injectionValue e.text sub sup a.value.body then []
      else [Reason.mk a.site .subsortAxiomNotInjection ([sub,sup].map Printer.sortText)]
    let cycles := if e.relation.holds sup sub then
      [Reason.mk a.site .subsortCycle ([sub,sup].map Printer.sortText)] else []
    issue ++ cycles ++ e.meets a.site sup

private def offRelation (e : Evidence) (a : Reading) : List Reason :=
  if !a.theory then []
  else (applications a.ax.value.body).filterMap fun h =>
    match h.sorts with
    | [sub,sup] =>
      if e.text.marked h.name "sortInjection" && sub.ground && sup.ground &&
          !e.relation.holds sub sup then
        some ⟨a.ax.site, .injectionOffRelation, [h.name, Printer.sortText sub, Printer.sortText sup]⟩
      else none
    | _ => none

def subsortIssues (e : Evidence) : List Reason :=
  let unique := match e.text.injections with
    | _ :: second :: _ =>
      [Reason.mk second.site .injectionNotUnique (e.text.injections.map (fun a => a.value.name))]
    | _ => []
  unique ++ e.text.axioms.flatMap e.relationIssues ++ e.readings.flatMap e.offRelation

end KoreLean.Boundary.Evidence
