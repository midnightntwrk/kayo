import KoreLean.BoundaryAliases
import KoreLean.Rulings.Collapse

namespace KoreLean.Rulings.AliasGuard
open Exec

/-- The alias's binder is local to its definition. In particular it may
    share its name with a variable at the call site. -/
def diagonal (ctx : Context) (s : KSort) (h : Head) :=
  ctx.sig.sentences.any fun
    | .aliasDecl _ (.app g [.var a,.var b]) body@(.bind .ex t v _) =>
      let σ := fun _ : String => s
      decide (ctx.sig.sortOK [] s = true ∧ g.subst σ = h ∧
        a.ty.subst σ = s ∧ b.ty.subst σ = s ∧ a.isSet = false ∧ b.isSet = false ∧
        Boundary.diagonalBody a b v t body)
    | _ => false

def guarded (s : KSort) (h g : Head) (x y : Var) (v : Pat) :=
  let args := [Pat.var x,Pat.var y]
  Pat.bin .imp s (.un .neg s (.app g args))
    (.cmp .eq s s (.app h args) (.bin .conj s v (.top s)))

def reduce (ctx : Context) : Pat → Option Pat
  | .app h [p,q] => ctx.sig.axioms.findSome? fun f =>
    match f.body with
    | .bin .imp _ (.un .neg _ (.app g [.var x,.var y])) (.cmp .eq s _ _ (.bin .conj _ v _)) =>
      let k := g.subst fun _ => s
      if x.isSet = false ∧ y.isSet = false ∧ x ≠ y ∧ x.ty = s ∧ y.ty = s ∧
        v.closed = true ∧ v.binderKinds = true ∧ Refute.vertex ctx s v = true ∧
        Refute.vertex ctx s p = true ∧ Refute.vertex ctx s q = true ∧
        ctx.statedAt s (.un .neg s (.bin .conj s p q)) = true ∧ diagonal ctx s k = true ∧
        ctx.statedAt s (guarded s h k x y v) = true then some v else none
    | _ => none
  | _ => none

end KoreLean.Rulings.AliasGuard
