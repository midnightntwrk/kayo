import KoreLean.Builtins.Equality
import KoreLean.Interpreter.Refute

namespace KoreLean.Rulings.CollectionClash

open Exec Builtin Collections

/-- A list equation can lose an entry or change the first item. For a set
    or map, compare cardinalities only when one side is certainly valid. -/
def different (k : Kind) (cmp : Pat → Pat → Option Bool) (xs ys : Rows Pat) : Bool :=
  (k == .list || ys.length ≤ 1) &&
    (xs.length != ys.length || (k == .list && match xs, ys with
      | a :: _, b :: _ => cmp a.1 b.1 == some false
      | _, _ => false))

def fails (ctx : Context) (reader : Reader) (k : Kind) (r : Roles) (p q : Pat) : Bool :=
  let accept := reader.accept ctx.sig ctx.readings
  let cmp := reader.compare ctx.sig ctx.readings
  let rows := fun a => read k r accept a <|> read k r accept (ctx.normalize a)
  (rows p).any fun xs => (rows q).any fun ys => different k cmp xs ys

def check (ctx : Context) (reader : Reader) (i : Refute.Instance) :=
  match i.pattern with
  | .cmp .eq s _ p q =>
    [Kind.list,.set,.map].any (fun k =>
      (roles? ctx.sig k s).any (fun r => fails ctx reader k r p q)) &&
    (ctx.sig.axioms.any fun f => decide (f = i.law)) && i.valid ctx
  | _ => false

/-- A small pool of singleton lists and the unit also probes ternary
    equations, for which using every written subterm can exceed the bound. -/
def probes (ctx : Context) (x : Request) : List Refute.Instance := Id.run do
  let some t := ctx.sig.result? x.start | return []
  let atoms := (Refute.written x ++ Refute.constants ctx.sig).eraseDups.filter fun
    | .app _ [] | .app _ [_] => true
    | _ => false
  let pool := fun s => atoms.filter fun p => ctx.sig.result? p == some s && ctx.singleton p
  if atoms.length > 24 || ctx.sig.axioms.length > 48 then return []
  return ctx.sig.axioms.flatMap fun f => Id.run do
    let .cmp .eq s _ _ _ := f.body | return []
    if ![Kind.list,.set,.map].any (fun k => (roles? ctx.sig k s).isSome) then
      return []
    let body := f.body.instantiate fun _ => t
    if Refute.demand pool body > 32 then return []
    return (Refute.assignments pool body.freeVars.eraseDups).map fun a => ⟨f,t,a,none⟩

/-- With a singleton item carrier, a list is determined by its length.
    Thus exchanging two chunks cannot change the result of any application. -/
structure Swap where
  bound : Refute.Limit
  sort : KSort
  x : Pat
  y : Pat
  first : Head
  second : Head
  out : KSort

def typed (ctx : Context) (s : KSort) (p : Pat) :=
  P1.patternOK ctx.sig [] p && ctx.sig.result? p == some s

def separatesCalls (ctx : Context) (s : KSort) (f g : Head) (p q : Pat) : Bool :=
  let a := Pat.app f [p]
  let b := Pat.app g [q]
  let c := Pat.app g [p]
  typed ctx s a && typed ctx s b && typed ctx s c &&
    ((f == g && Conflict.incompatible ctx (ctx.normalize a) (ctx.normalize b)) ||
     (Conflict.disjoint ctx a c && ctx.normalize a == ctx.normalize b &&
      ctx.inhabited (ctx.normalize a)))

/-- A left inverse supplies an image even when the input operation has
    no written functionality or totality mark. -/
def chunk (ctx : Context) (s : KSort) : Pat → Bool
  | p@(.app _ []) => Refute.vertex ctx s p
  | .app h [p@(.app _ [])] => ctx.sig.axioms.any fun f =>
    match f.body with
    | .cmp .eq _ _ (.app g [_]) (.var v) =>
      !v.isSet && Refute.vertex ctx v.ty p &&
      Refute.stated ctx v.ty (.cmp .eq v.ty v.ty (.app g [.app h [.var v]]) (.var v))
    | _ => false
  | _ => false

def images (d : Swap) (r : Roles) (v : Var) (g : Head) (p : Pat) (b : Head) :=
  let s := d.out
  Pat.bin .imp s (.bin .conj s (.top s)
    (.bin .conj s (.cmp .mem r.sort s (.var v) p) (.top s)))
    (.cmp .eq s s (.app g [.var v]) (.bin .conj s (.app b []) (.top s)))

def shared (ctx : Context) (d : Swap) (r : Roles) :=
  let p := Pat.app r.concat [d.x,d.y]
  let q := Pat.app r.concat [d.y,d.x]
  ctx.sig.axioms.any fun f => match f.body with
    | .bin .imp _ _ (.cmp .eq _ _ (.app h [.var v]) (.bin .conj _ (.app b []) _)) =>
      h == d.first && !v.isSet && v.ty == r.sort && typed ctx r.sort p &&
        Refute.vertex ctx d.out (.app b []) &&
        Refute.stated ctx d.out (.un .neg d.out (.bin .conj d.out
          (.app d.first [.var v]) (.app d.second [.var v]))) &&
        Refute.stated ctx d.out (images d r v d.first p b) &&
        Refute.stated ctx d.out (images d r v d.second q b) &&
        chunk ctx r.sort d.x && chunk ctx r.sort d.y
    | _ => false

def Swap.check (ctx : Context) (d : Swap) :=
  d.bound.check ctx item && (roles? ctx.sig .list d.sort).any fun r =>
    typed ctx r.sort d.x && typed ctx r.sort d.y &&
      (separatesCalls ctx d.out d.first d.second (.app r.concat [d.x,d.y]) (.app r.concat [d.y,d.x]) || shared ctx d r)

def swap? (ctx : Context) (x : Request) : Option Swap := do
  let bound ← (ctx.sig.axioms.filterMap fun f => Refute.limit? f.body).find? (Refute.Limit.check ctx item)
  let terms := Refute.written x
  guard (terms.length ≤ 64 && ctx.sig.declarations.length ≤ 48)
  terms.findSome? fun
    | p@(.app h [a,b]) => do
      guard (a != b && terms.contains (.app h [b,a]))
      let s ← ctx.sig.result? p
      let r ← roles? ctx.sig .list s
      guard (h == r.concat)
      let ops := ctx.sig.declarations.filter fun d => d.args == [s] && d.params.isEmpty
      ops.findSome? fun f => ops.findSome? fun g => do
        let w := Swap.mk bound s a b ⟨f.name,[]⟩ ⟨g.name,[]⟩ f.result
        guard (w.check ctx)
        return w
    | _ => none

/-- A nonempty list over a singleton item sort contains its sole item. -/
def absent (ctx : Context) (bound : Refute.Limit) (s : KSort) (r : Roles)
    (h a k : Head) :=
  bound.check ctx item && Refute.vertex ctx item (.app a []) &&
    Refute.vertex ctx r.sort (.app k []) && ctx.sig.sortOK [] s &&
    domainName? ctx.sig s == some booleans.hook &&
    named ctx.sig h [item,r.sort] s "LIST.in" &&
    Refute.stated ctx r.sort (.un .neg r.sort (.bin .conj r.sort (.app k []) (.app r.unit []))) &&
    Refute.stated ctx s (.cmp .eq s s (.app h [.app a [],.app k []]) (.dv s "false"))

def missingItem (ctx : Context) : Bool :=
  ctx.sig.axioms.any fun f => match f.body with
    | .cmp .eq s _ (.app h [.app a [],.app k []]) (.dv _ "false") =>
      (ctx.sig.result? (.app k [])).any fun t =>
        (roles? ctx.sig .list t).any fun r =>
          (ctx.sig.axioms.filterMap fun g => Refute.limit? g.body).any fun bound =>
            absent ctx bound s r h a k
    | _ => false

def citations (ctx : Context) (cache : Equality.Cache) (x : Request) : Option (List Entry) :=
  match (probes ctx x).find? (check ctx (Equality.reader cache)) with
  | some i => some (if bare i.law.attrs "unit" then [.collectionValues,.writtenFacts]
    else [.collectionValues,.hookAttribute,.writtenFacts])
  | none => if missingItem ctx then some [.collectionValues,.hookAttribute,.writtenFacts]
    else (swap? ctx x).map fun _ => [.collectionValues,.writtenFacts]

def detect (cache : Equality.Cache) (host : Host) (x : Request) : Option End := do
  guard (Entry.collectionValues.bears x.signature)
  let ctx := Context.make x host
  let es ← citations ctx cache x
  let ids ← Refute.citing ctx es
  return .noModel ids

end KoreLean.Rulings.CollectionClash
