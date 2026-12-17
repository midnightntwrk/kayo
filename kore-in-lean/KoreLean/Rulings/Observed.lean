import KoreLean.Rulings.Collapse

namespace KoreLean.Rulings.Observed
open Exec

def blocked (s t : KSort) (h : Head) (v : Var) (p q : Pat) :=
  let pair := Pat.bin .conj s
  Pat.test .ceil s s (.bind .ex s v (pair (.app h [.var v])
    (pair (.app h [q]) (.un .neg s (.cmp .eq t s p (.var v))))))

/-- A reversed equality at the actual sort instance decides the negative
    guard after cancellation of a common injective head. -/
def cancel (ctx : Context) : Pat → Option Pat
  | pat@(.bin .conj s u (.bin .conj _ (.un .neg _ (.test .ceil _ _ (.bind .ex _ v
      (.bin .conj _ (.app h _) (.bin .conj _ _ (.un .neg _ (.cmp .eq t _ p _)))))))
      (.test .ceil _ _ q))) =>
    if v.isSet = false ∧ v.ty = t ∧ Collapse.profile ctx h [t] s = true ∧ ctx.injective h = true ∧
      Refute.vertex ctx t p = true ∧ ctx.singleton p = true ∧ p.closed = true ∧
      q.closed = true ∧ q.binderKinds = true ∧ Refute.vertex ctx s u = true ∧
      ctx.statedAt s (.cmp .eq t s (.bin .conj t (.top t) p) q) = true ∧
      pat = .bin .conj s u (.bin .conj s (.un .neg s (blocked s t h v p q)) (.test .ceil t s q))
    then some u else none
  | _ => none

def identity (ctx : Context) (s : KSort) (h : Head) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .cmp .eq _ _ _ (.var y) => decide (y.isSet = false ∧ y.ty = s ∧
        ctx.statedAt s (.cmp .eq s s (.app h [.var y]) (.var y)) = true)
    | _ => false

/-- If a pointwise identity observes the same region at both arguments,
    every point of the first belongs to the image of the second. -/
def erase (ctx : Context) : List Pat → Bool
  | [.bin .conj s p (.un .neg _ (.bind .ex _ x q))] =>
    ctx.sig.axioms.any fun f => match f.body with
    | .cmp .eq _ _ (.app h [_]) r =>
      decide (x.isSet = false ∧ ctx.sig.sortOK [] x.ty = true ∧ Refute.vertex ctx s p = true ∧
        p.closed = true ∧ Refute.vertex ctx s q = true ∧ identity ctx s h = true ∧
        ctx.statedAt s (.cmp .eq s s (.app h [p]) r) = true ∧
        ctx.statedAt s (.cmp .eq s s (.app h [q]) r) = true)
    | _ => false
  | _ => false

end KoreLean.Rulings.Observed
