import KoreLean.Rulings.Separation
import KoreLean.Builtins.Collections.Operations

namespace KoreLean.Rulings.Conditional
open Exec Exec.Refute Builtin

def isolated (sig : Signature) :=
  sig.axioms.all fun f => !hasAttr f.conventions "subsort"

/-- t207 (7) on disconnected sorts. The conditional returns its selected
    argument with its sort. There is no implicit transport between carriers.
    This states only a necessary condition on graph edges, never totality. -/
def Laws (sig : Signature) (c : Choice) (M : Model) : Prop :=
  (c Collections.declaredSort.key = "hook-carries" ∨ c Collections.declaredSort.key = "dedup") → isolated sig = true →
  ∀ d h b l r s, Declared sig d ⟨h,[b,l,r],s⟩ → hookName? d.attrs = some "KEQUAL.ite" →
    domainName? sig b = some "BOOL.Bool" → domainName? sig s = none →
    ∀ (pick : Bool) v x y z, domainName? sig (if pick then l else r) = some "INT.Int" →
      M.token b (toString pick) v → M.carrier l x → M.carrier r y →
      M.rel h [v,x,y] z → (if pick then l else r) = s

def fails (ctx : Context) (d : SymbolDecl) (op : Operation) :=
  match op.args with
  | [b,l,r] =>
    let pick := l != op.result
    let s := op.result
    Separation.opOK ctx.sig d ⟨op.head,[b,l,r],s⟩ &&
      domainName? ctx.sig b == some "BOOL.Bool" && domainName? ctx.sig s == none &&
      ctx.sig.sortOK [] l && ctx.sig.sortOK [] r &&
      domainName? ctx.sig (if pick then l else r) == some "INT.Int" &&
      (if pick then l else r) != s && vertex ctx b (.dv b (toString pick))
  | _ => false

def sorts (sig : Signature) := sig.sentences.filterMap fun
  | .sortDecl d => if d.params.isEmpty then some (KSort.app d.name []) else none
  | _ => none

def violates (ctx : Context) (d : SymbolDecl) :=
  hookName? d.attrs == some "KEQUAL.ite" && d.params.length == 2 &&
    (bare d.attrs "function" && bare d.attrs "total" ||
      (bare d.attrs "functional" && selected ctx.readings Point.functional == some "functional-axiom")) &&
    (sorts ctx.sig).any fun l => (sorts ctx.sig).any fun r =>
      fails ctx d (d.operation [l,r])

/-- Only a one-value sentence at the declaration's full parameter profile
    supplies a second reading-independent ground beside t465. -/
def written (sig : Signature) (d : SymbolDecl) :=
  sig.axioms.any fun f => asserted f && match f.body with
    | .bind .ex (.var r) x (.cmp .eq s (.var t) (.var y) (.app h args)) =>
      let op := d.operation h.sorts
      x == y && !x.isSet && r == t && f.params.contains r && x.ty == s && s == op.result &&
        h.name == d.name && h.sorts.length == d.params.length &&
        h.sorts.eraseDups == h.sorts && (h.sorts.all fun
          | .var a => a != r && f.params.contains a
          | _ => false) &&
        (simpleVars? args).any fun vs => !vs.contains x && vs.eraseDups == vs &&
          vs.map Var.ty == op.args && vs.all fun v => !v.isSet
    | _ => false

def citations (ctx : Context) : Option (List Entry) := do
  let reading := selected ctx.readings Collections.declaredSort
  guard ((reading == some "hook-carries" || reading == some "dedup") && isolated ctx.sig)
  let d ← ctx.sig.declarations.find? (violates ctx)
  if bare d.attrs "function" && bare d.attrs "total" then
    return [.totalFunction] ++ if written ctx.sig d then [.writtenFacts] else []
  return [.writtenFacts]

end KoreLean.Rulings.Conditional
