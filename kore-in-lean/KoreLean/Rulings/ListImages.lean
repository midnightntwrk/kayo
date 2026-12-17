import KoreLean.Rulings.CollectionClash

namespace KoreLean.Rulings.ListImages
open Exec Builtin Collections CollectionClash

/-- Equations observing a list through the same unary operation. -/
structure Observation where
  v : Var
  op : Head
  out : KSort
  left : Head
  right : Head

def image (o : Observation) (p : Pat) (b : Head) :=
  let s := o.out
  Pat.bin .imp s (.bin .conj s (.top s)
    (.bin .conj s (.cmp .mem o.v.ty s (.var o.v) p) (.top s)))
    (.cmp .eq s s (.app o.op [.var o.v]) (.bin .conj s (.app b []) (.top s)))

inductive Input where
  | swap (x y : Pat)
  | cover (a : Head) (tail witness : Var)

def profile (ctx : Context) (h : Head) (ts : List KSort) (s : KSort) :=
  ctx.sig.profile? h == some (ts,s) && h.sorts.all (ctx.sig.sortOK [])

def check (ctx : Context) (o : Observation) (r : Roles) (i : Input) :=
  !o.v.isSet && o.v.ty == r.sort && Refute.vertex ctx o.out (.app o.left []) &&
  Refute.stated ctx o.out (.un .neg o.out (.bin .conj o.out (.app o.left []) (.app o.right []))) &&
  match i with
  | .swap x y =>
    typed ctx r.sort x && typed ctx r.sort y && chunk ctx r.sort x && chunk ctx r.sort y &&
    profile ctx r.concat [r.sort,r.sort] r.sort &&
    ctx.statedAt o.out (image o (.app r.concat [x,y]) o.left) &&
    ctx.statedAt o.out (image o (.app r.concat [y,x]) o.right)
  | .cover a y w =>
    !y.isSet && y != o.v && y.ty == r.sort && !w.isSet && w.ty == r.sort &&
    Refute.vertex ctx item (.app a []) &&
    profile ctx r.unit [] r.sort && profile ctx r.elem [item] r.sort &&
    profile ctx r.concat [r.sort,r.sort] r.sort &&
    ctx.statedAt o.out (image o (.app r.unit []) o.left) &&
    ctx.statedAt o.out (image o (.app r.concat [.app r.elem [.app a []],.var y]) o.left) &&
    Refute.stated ctx o.out (.bind .ex o.out w
      (.cmp .eq o.out o.out (.app o.op [.var w]) (.app o.right [])))

def candidate (f g : Formula) : Option (Observation × Input) := do
  let .bin .imp _ (.bin .conj _ _ (.bin .conj _ (.cmp .mem _ _ (.var v) (.app _ [x,y])) _))
    (.cmp .eq s _ (.app h _) (.bin .conj _ (.app b []) _)) := f.body | none
  match g.body with
  | .bin .imp _ _ (.cmp .eq _ _ (.app k _) (.bin .conj _ (.app c []) _)) =>
    guard (k == h && c != b)
    return (⟨v,h,s,b,c⟩,.swap x y)
  | .bind .ex _ w (.cmp .eq _ _ (.app k _) (.app c [])) =>
    guard (k == h && c != b)
    let .app _ [.app a []] := x | none
    let .var t := y | none
    return (⟨v,h,s,b,c⟩,.cover a t w)
  | _ => none

def conflict (ctx : Context) :=
  (ctx.sig.axioms.filterMap fun f => Refute.limit? f.body).any fun bound =>
    bound.check ctx item && ctx.sig.axioms.any fun f => ctx.sig.axioms.any fun g =>
      (candidate f g).any fun (o,i) =>
        (roles? ctx.sig .list o.v.ty).any fun r => check ctx o r i

def citations (ctx : Context) : Option (List Entry) :=
  if ctx.sig.axioms.length ≤ 64 && Entry.collectionValues.bears ctx.sig && conflict ctx
  then some [.collectionValues,.writtenFacts] else none

end KoreLean.Rulings.ListImages
