import KoreLean.Rulings.Collapse

namespace KoreLean.Rulings.Cut
open Exec

def allEqual (ctx : Context) (s : KSort) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bind .all _ x (.bind .all _ y _) =>
      decide (x.ty = s ∧ y.ty = s ∧ x ≠ y ∧ x.isSet = false ∧ y.isSet = false ∧
        ctx.statedAt s (.bind .all s x (.bind .all s y (.bin .disj s
          (.cmp .eq s s (.var x) (.var y)) (.bot s)))) = true)
    | _ => false

def thin (ctx : Context) (s : KSort) :=
  (ctx.unaryFrom s).any fun (h,t) =>
    decide (Collapse.profile ctx h [s] t = true ∧ ctx.total h = true ∧
      ctx.injective h = true ∧ allEqual ctx t = true)

/-- A closed argument has the value required by a universally quantified
    implication. Use the original sentence even when its premise is an
    equality with a partial function. -/
def viaPremise (ctx : Context) (s t : KSort) (h : Head) (p q : Pat) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bind .all _ x (.bin .imp _ (.cmp .eq _ _ _ g) _) =>
      decide (x.isSet = false ∧ x.ty = t ∧ g.closed = true ∧ g.binderKinds = true ∧
        q.closed = true ∧ q.binderKinds = true ∧ ctx.singleton p = true ∧
        ctx.statedAt s (.bind .all s x (.bin .imp s (.cmp .eq t s (.var x) g)
          (.cmp .eq s s (.app h [.var x]) (.app h [q])))) = true ∧
        ctx.sig.axioms.any (fun a => match a.body with
          | .bin .imp _ (.bind .all _ y _) _ =>
            ctx.statedAt s (.bin .imp s (.bind .all s y (.top s)) (.cmp .eq t s p g))
          | _ => false) = true)
    | _ => false

def included (ctx : Context) (s : KSort) : Pat → Pat → Bool
  | .app h [p], .app g [q] =>
    match ctx.sig.result? p with
    | some t => decide (h = g ∧ Refute.vertex ctx t p = true ∧ Refute.vertex ctx t q = true ∧
        (thin ctx t = true ∨ viaPremise ctx s t h p q = true))
    | none => false
  | _,_ => false

def transfer (ctx : Context) : Pat → Pat → Option Pat
  | .bin .conj _ a (.un .neg s b),
    .bin .conj _ p (.bin .conj _ c (.test .ceil _ t (.bin .conj _ l r))) =>
      if s = t ∧ a = l ∧ b = r ∧ c = .un .neg s b ∧
         Refute.vertex ctx s a = true ∧ included ctx s a b = true
      then some (.bin .conj s p c) else none
  | _,_ => none

/-- A total call whose image on the whole input sort is a singleton
    has that value at every inhabited argument. -/
def range (ctx : Context) : Pat → Option Pat
  | .app h [p] => ctx.sig.axioms.findSome? fun f =>
    match f.body with
    | .bin .imp _ (.top _) (.cmp .eq s _ (.app _ [.top t]) v) =>
      if Collapse.profile ctx h [t] s = true ∧ ctx.total h = true ∧
          Refute.vertex ctx t p = true ∧ Refute.vertex ctx s v = true ∧ ctx.singleton v = true ∧
          ctx.statedAt s (.bin .imp s (.top s) (.cmp .eq s s (.app h [.top t]) v)) = true
      then some v else none
    | _ => none
  | _ => none

def overlap (s : KSort) (p q : Pat) := Pat.test .ceil s s (.bin .conj s p q)

/-- A complete binary split. The two positive branches may overlap. -/
def partition (s : KSort) (a b c u : Pat) :=
  let l := overlap s a b
  let r := overlap s a c
  let pair := Pat.bin .conj s
  [pair a (pair (.un .neg s b) (.un .neg s c)),
   pair u (pair l r),pair u (pair (.un .neg s r) l),
   pair u (pair r l),pair u (pair (.un .neg s l) r)]

def cover (ctx : Context) (fs : List Pat) : Option Pat := do
  let .bin .conj s a@(.app h [p]) (.bin .conj _ (.un .neg _ b@(.app g [q]))
    (.un .neg _ c@(.app k [r]))) :: .bin .conj _ u _ :: _ := fs | none
  let t ← ctx.sig.result? p
  guard (decide (h = g ∧ h = k ∧ Refute.vertex ctx t p = true ∧
    Refute.vertex ctx s a = true ∧ Refute.vertex ctx s u = true ∧
    ctx.statedAt t (.bin .disj t q (.bin .disj t r (.bot t))) = true ∧
    fs = partition s a b c u))
  return u

end KoreLean.Rulings.Cut
