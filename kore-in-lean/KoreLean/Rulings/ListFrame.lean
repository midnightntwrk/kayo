import KoreLean.Rulings.Collapse

namespace KoreLean.Rulings.ListFrame
open Builtin Collections Exec

/-- A frame below an arbitrary observation. Only the wrapper of the
    intermediate state must be one-to-one. -/
structure View where
  r : Roles
  s : KSort
  x : Var
  tail : Var
  y : Var
  rest : Var
  k : Head
  h : Head
  e : Head
  first : Pat
  second : Pat
  done : Pat

namespace View

def cell (v : View) (p : Pat) := Pat.app v.r.elem [p]
def cons (v : View) (p q : Pat) := Pat.app v.r.concat [v.cell p,q]
def see (v : View) (p : Pat) := Pat.app v.k [.app v.h [p]]
def start (v : View) := v.see (v.cons v.first (v.cell v.second))
def wrap (v : View) (p : Pat) := Pat.app v.e [p]
def pair (v : View) := Pat.bin .conj v.s
def ceil (v : View) := Pat.test .ceil v.s v.s
def existsAt (v : View) := Pat.bind .ex v.s

def middle (v : View) :=
  v.existsAt v.tail (v.pair (v.wrap (.var v.tail))
    (v.ceil (v.existsAt v.x (v.pair (v.see (v.cons (.var v.x) (.var v.tail))) v.start))))

def more (v : View) :=
  v.existsAt v.y (v.existsAt v.rest (v.wrap (v.cons (.var v.y) (.var v.rest))))

def before (v : View) :=
  [v.pair (.un .neg v.s v.more) v.middle, v.pair v.done (v.ceil (v.pair v.middle v.more))]

def after (v : View) :=
  [v.done,v.pair (v.wrap (.app v.r.unit []))
    (v.ceil (v.pair v.start (v.existsAt v.x (v.see (v.cell (.var v.x))))))]

def check (v : View) (ctx : Context) :=
  decide (v.tail.ty = v.r.sort ∧ v.rest.ty = v.r.sort ∧ v.x.ty = item ∧ v.y.ty = item ∧
    v.x.isSet = false ∧ v.y.isSet = false ∧ v.tail.isSet = false ∧ v.rest.isSet = false ∧
    v.x ≠ v.tail ∧ v.y ≠ v.rest ∧
    Collapse.profile ctx v.r.unit [] v.r.sort = true ∧
    Collapse.profile ctx v.r.elem [item] v.r.sort = true ∧
    Collapse.profile ctx v.r.concat [v.r.sort,v.r.sort] v.r.sort = true ∧
    Collapse.profile ctx v.e [v.r.sort] v.s = true ∧ ctx.injective v.e = true ∧ ctx.total v.e = true ∧
    v.start.closed = true ∧ Refute.vertex ctx v.s v.start = true ∧
    Refute.vertex ctx item v.first = true ∧ Refute.vertex ctx item v.second = true ∧
    Refute.vertex ctx v.s v.done = true)
end View

def read : List Pat → Option (KSort × (Roles → View))
  | [.bin .conj s (.un .neg _ (.bind .ex _ y (.bind .ex _ rest _)))
      (.bind .ex _ tail (.bin .conj _ (.app e _) (.test .ceil _ _ (.bind .ex _ x
        (.bin .conj _ _ (.app k [.app h [.app _ [.app _ [a],.app _ [b]]]])))))),
    .bin .conj _ done _] => some (tail.ty,fun r => ⟨r,s,x,tail,y,rest,k,h,e,a,b,done⟩)
  | _ => none

def reduce (ctx : Context) (fs : List Pat) : Option (List Pat) := do
  let (ty,mk) ← read fs
  let r ← roles? ctx.sig .list ty
  let v := mk r
  guard (v.check ctx && fs == v.before)
  return v.after

end KoreLean.Rulings.ListFrame
