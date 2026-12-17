import KoreLean.BoundaryConstructors

namespace KoreLean.Boundary.Evidence

private def boundedRoot (e : Evidence) (n : String) : Bool :=
  !e.text.function n && !e.member n &&
    !["unit","idem","hook","macro","macro-rec","alias","alias-rec"].any (e.text.marked n)

private def bounded (e : Evidence) : Bool :=
  e.evals.all fun v => !v.anywhere || (e.boundedRoot v.name &&
    ((head? v.rhs).map e.boundedRoot).getD false)

private def edges (e : Evidence) : Edges String :=
  let anyEdges := e.evals.filterMap fun v => do
    guard v.anywhere
    return (v.name, ← head? v.rhs)
  let overloadEdges := e.readings.flatMap fun a =>
    match a.kind with
    | .overload link =>
      if link.kind != .equation then [] else
        (equations a.ax.value.body).filterMap fun (p,q) => do return (← head? p, ← head? q)
    | _ => []
  anyEdges ++ overloadEdges

private def partner (e : Evidence) (d : SymbolDecl) : Bool :=
  hasAttr d.attrs "constructor" && !e.evalAt d.name && !hasUnit d.attrs &&
    !d.attrs.contains (.app ⟨"idem",[]⟩ []) && !e.member d.name

private def keyedCongruence (e : Evidence) (d : SymbolDecl) : Bool :=
  e.policy.congruenceApart && !hasAttr d.attrs "constructor" &&
    e.evals.any (fun v => v.anywhere && v.name == d.name && v.keyed)

private def congruenceScope (e : Evidence) (n : String) : Bool :=
  e.text.declarations.any fun a =>
    let d := a.value
    !d.hooked && d.name == n && !hasLaw d &&
      (e.partner d || (e.keyedCongruence d && !hasUnit d.attrs && !e.member n))

private def congruence (e : Evidence) : Bool :=
  let axs := e.readings.filter Reading.anywhere
  !axs.isEmpty && axs.all fun a =>
    hasAttr a.ax.value.attrs "anywhere" && congruenceRuled e.congruenceScope a.ax.value.body

private def evaluationIssues (e : Evidence) (ruled bounded : Bool) (a : Decl)
    (others : List Decl) : List Reason := Id.run do
  let d := a.value
  let report := fun (fact : Fact) (partners : List String) =>
    Reason.mk a.site (.evaluatedFactUnstated fact) (d.name :: partners)
  let mut issues : List Reason := []
  if !e.oneValue d then issues := [report .oneValue []]
  let repaired := e.evals.any fun v => v.anywhere && v.name == d.name && v.repaired
  let here := e.keyedCongruence d
  if !e.oneWay d repaired && !(here && ruled) then
    issues := report .oneWay [] :: issues
  let connected := component e.edges d.name
  let separate := fun n => here && bounded && !connected.contains n
  let mut missing := others.filterMap fun b =>
    let f := b.value
    if !e.requiresApart d f || (here && e.partner f &&
        (separate f.name || (ruled && e.congruenceScope f.name))) then none
    else some f.name
  if !e.apart d.name e.injection then
    for sub in e.relation.below d.result do
      if e.relation.fits d.result sub || d.result == .app "SortK" [] || !separate e.injection then
        missing := e.injectionAt sub d.result :: missing
  if !missing.isEmpty then issues := report .apart missing :: issues
  return issues.reverse

private def functionIssue (e : Evidence) (a : Decl) : Option Reason := do
  let d := a.value
  guard (!d.hooked && hasAttr d.attrs "function" && hasAttr d.attrs "anywhere" && !d.args.isEmpty)
  let repaired := e.readings.any fun row =>
    (row.anywhere || (match row.kind with | .equation => true | _ => false)) &&
      hasAttr row.ax.value.attrs "anywhere" && (equations row.ax.value.body).any fun (lhs,rhs) =>
        head? lhs == some d.name && (head? rhs == some d.name || bare rhs)
  guard (!e.oneWay d repaired)
  return ⟨a.site, .evaluatedFactUnstated .oneWay, [d.name]⟩

def evaluatedIssues (e : Evidence) : List Reason :=
  let ruled := e.congruence
  let bounded := e.bounded
  let anywhere := e.evaluated.zipIdx.flatMap fun (a,i) =>
    e.evaluationIssues ruled bounded a (e.constructors ++ e.evaluated.drop (i+1))
  anywhere ++ e.text.declarations.filterMap e.functionIssue ++ e.rhsIssues

end KoreLean.Boundary.Evidence
