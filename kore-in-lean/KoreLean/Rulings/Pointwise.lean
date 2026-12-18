import KoreLean.Rulings.Collapse

namespace KoreLean.Rulings.Pointwise
open Exec

def residual (s : KSort) (v : Pat) (x : Var) (h : Head) :=
  Pat.bin .disj s v (.bin .disj s (.bind .ex s x (.app h [.var x])) (.bot s))

def narrow (ctx : Context) (g : Head) (f : Formula) : Option Pat :=
  match f.body with
  | .bin .disj s v (.bin .disj _ (.bind .ex _ x (.app h _)) _) =>
    if x.isSet = false ∧ Collapse.profile ctx g [] s = true ∧
        Collapse.profile ctx h [x.ty] s = true ∧ ctx.separated g h = true ∧
        ctx.total g = true ∧ Refute.vertex ctx s v = true ∧ ctx.singleton v = true ∧
        ctx.statedAt s (residual s v x h) = true then some v else none
  | _ => none

def projected (s : KSort) (h : Head) (x y : Var) (p : Pat) :=
  Pat.bin .imp s (.cmp .eq s s (.var x) (.bin .conj s p
    (.bind .all s y (.test .ceil y.ty s (.var y)))))
    (.cmp .eq s s (.app h [.var x,.var y]) p)

def projection (ctx : Context) (h : Head) (p q : Pat) (f : Formula) :=
  match f.body with
  | .bin .imp _ _ (.cmp .eq s _ (.app g [.var x,.var y]) _) =>
    decide (g.name = h.name ∧ x.isSet = false ∧ y.isSet = false ∧ x ≠ y ∧ x.ty = s ∧
      p.closed = true ∧ ctx.singleton p = true ∧ Refute.vertex ctx s p = true ∧
      Refute.vertex ctx y.ty q = true ∧ ctx.statedAt s (projected s h x y p) = true)
  | _ => false

def root (ctx : Context) : Pat → Pat
  | p@(.app h []) =>
    match ctx.sig.axioms.findSome? (narrow ctx h) with
    | some q => ctx.retain p q
    | none => p
  | a@(.app h [p,q]) =>
    if ctx.sig.axioms.any (projection ctx h p q) then ctx.retain a p else a
  | p => p

def reduce (ctx : Context) (p : Pat) : Option Pat := do
  guard (p.fits 128 && p.every (P1.nodeOK ctx.sig []))
  let s ← ctx.sig.result? p
  let q := p.bottomUp (root ctx)
  guard (q != p && ctx.sig.result? q == some s)
  return ctx.normalize q

end KoreLean.Rulings.Pointwise
