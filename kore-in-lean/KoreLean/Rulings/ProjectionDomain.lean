import KoreLean.Rulings.Separation

namespace KoreLean.Rulings.ProjectionDomain
open Exec Exec.Refute

/-- A projection must be defined on its entire written image. Probe its
    domain sentence with a value from an uncovered overload member. -/
def check (ctx : Context) (i : Instance) : Bool :=
  match i.pattern with
  | .bin .imp s (.top t) (.cmp .eq _ _ (.test .ceil a u call)
      (.bind .ex _ v (.cmp .eq k _ p q))) =>
    s == t && u == s && !v.isSet && ctx.sig.sortOK [] v.ty &&
    Separation.grounded ctx i && checkedAt ctx a call && ctx.inhabited (ctx.normalize call) &&
    vertex ctx k p && checkedAt ctx k q && ctx.apart p q
  | _ => false

def probes (ctx : Context) (f : Formula) : List Instance :=
  match f.body with
  | .bin .imp _ _ (.cmp .eq _ _ (.test .ceil a _ (.app _ [.var x]))
      (.bind .ex _ _ (.cmp .eq _ _ _ (.app h [.app g [.app cast [z]],tail])))) =>
    if ctx.info.injections.contains h && ctx.directInjection g then
      ctx.sig.declarations.filterMap fun d =>
        let op := Head.mk d.name []
        let p := Pat.app h [.app g [.app op [z]],tail]
        if ctx.castMember cast op then some ⟨f,a,[(x,p)],none⟩ else none
    else []
  | _ => []

/-- Recheck both the normalized domain and the separation at the same
    substitution. The source of a candidate is not itself a premise. -/
def provenance (ctx : Context) (i : Instance) : List Entry :=
  let noCast := {ctx with info := {ctx.info with uniqueCast := false}}
  let cast := !check noCast i
  let base := if cast then ctx else noCast
  let reduced := {base with readings := base.readings.filter fun r => r.1 != Point.uncovered.key}
  (if cast then [.coherence] else []) ++
    (if check reduced i then [] else [.overloadUncovered]) ++ [.writtenFacts]

def citations (ctx : Context) : Option (List Entry) := do
  guard (!ctx.info.overloads.isEmpty)
  let i ← (ctx.sig.axioms.flatMap (probes ctx)).find? (check ctx)
  return provenance ctx i

end KoreLean.Rulings.ProjectionDomain
