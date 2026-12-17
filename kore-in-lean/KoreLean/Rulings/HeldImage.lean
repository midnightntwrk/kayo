import KoreLean.Rulings.SetImage

namespace KoreLean.Rulings.HeldImage
open Exec Builtin

/-- A closed binary image with a fixed first coordinate. The second
    coordinate can denote an arbitrary subset of its sort. -/
structure Image where
  s : KSort
  l : KSort
  n : KSort
  seed : String
  h : Head
  fixed : Pat
  text : String
  attrs : Attrs

def Image.start (q : Image) := Pat.app ⟨q.seed,[]⟩ []
def Image.token (q : Image) := Pat.dv q.n q.text
def Image.wrap (q : Image) (v : Pat) := Pat.app q.h [q.fixed,v]
def Image.rule (q : Image) (v : Pat) : Rule :=
  ⟨[],q.s,q.start,q.wrap v,q.attrs,none,none⟩
def Image.guardBy (q : Image) (v : Pat) :=
  Pat.bin .conj q.s v (.test .ceil q.n q.s q.token)

def fixed (ctx : Context) (l : KSort) (p : Pat) :=
  ctx.sig.result? p == some l && p.every (P1.nodeOK ctx.sig []) && p.closed &&
    (ctx.singleton p || match p with
      | .app _ [.dv _ _,v] =>
        Refute.vertex ctx Collections.item v && Unwritten.emptyMake ctx.sig ctx.inhabited p == some l
      | _ => false)

def Image.check (q : Image) (ctx : Context) (x : Request) :=
  decide (x.start = q.start ∧ x.signature.result? x.start = some q.s ∧
    (Point.blocking.key,"applied-blocks") ∈ x.readings ∧
    Collapse.profile ctx ⟨q.seed,[]⟩ [] q.s = true ∧ ctx.total ⟨q.seed,[]⟩ = true ∧
    Collapse.profile ctx q.h [q.l,q.n] q.s = true ∧ ctx.separated ⟨q.seed,[]⟩ q.h = true ∧
    q.h.sorts = [] ∧ q.n.ground = true ∧ ctx.sig.sortOK [] q.l = true ∧ ctx.sig.sortOK [] q.n = true ∧
    HeldImage.fixed ctx q.l q.fixed = true)

def Image.remainder (q : Image) (g : Head) :=
  Pat.app g [q.token,.dv q.n "1"]

def Image.reduced (q : Image) := q.guardBy (q.wrap (.dv q.n "0"))

def Image.restrictTo (q : Image) (a b : Var) (v : Pat) :=
  Pat.bin .imp q.s (.test .ceil q.s q.s (.app q.h [.var a,.var b]))
    (.cmp .eq q.n q.s (.var b) v)

def Image.restricted (q : Image) (ctx : Context) (f : Formula) :=
  match f.body with
  | .bin .imp _ (.test .ceil _ _ (.app _ [.var a,.var b])) (.cmp .eq _ _ _ v) =>
    decide (a.isSet = false ∧ b.isSet = false ∧ a ≠ b ∧ a.ty = q.l ∧ b.ty = q.n ∧
      v.closed = true ∧ v.every (P1.nodeOK ctx.sig []) = true ∧ ctx.singleton v = true ∧
      Refute.stated ctx q.s (q.restrictTo a b v) = true)
  | _ => false

def Image.nextRule (q : Image) (a b : Var) (d : String) (attrs : Attrs) : Rule :=
  ⟨[],q.s,.app q.h [.var a,.var b],.app ⟨d,[]⟩ [],attrs,none,none⟩

def solve (q : Image) (ctx : Context) (x : Request) : Option Pat := do
  guard (q.check ctx x)
  match x.signature.rules with
  | [r] =>
    match r.rhs with
    | .app _ [_,.app g _] =>
      guard (decide (x.signature.rules = [q.rule (q.remainder g)] ∧
        g.sorts = [] ∧ domainName? ctx.sig q.n = some integers.hook ∧
        Collections.named ctx.sig g [q.n,q.n] q.n "INT.emod" = true ∧ ctx.functional q.h = true))
      return q.reduced
    | _ =>
      guard (decide (x.signature.rules = [q.rule q.token] ∧
        ctx.sig.declarations.any (fun d => bare d.attrs "function" &&
          Separation.opOK ctx.sig d ⟨q.h,[q.l,q.n],q.s⟩) = true ∧
        ctx.sig.axioms.any (q.restricted ctx) = true))
      return q.wrap q.token
  | [_,r] =>
    let .app _ [.var a,.var b] := r.writtenLeft | none
    let .app d [] := r.rhs | none
    guard (decide (x.signature.rules = [q.rule q.token,q.nextRule a b d.name r.attrs] ∧
      a.isSet = false ∧ b.isSet = false ∧ a ≠ b ∧ a.ty = q.l ∧ b.ty = q.n ∧
      ctx.total q.h = true ∧ Collapse.profile ctx ⟨d.name,[]⟩ [] q.s = true ∧
      ctx.functional ⟨d.name,[]⟩ = true ∧ ctx.separated ⟨q.seed,[]⟩ ⟨d.name,[]⟩ = true ∧
      ctx.separated ⟨d.name,[]⟩ q.h = true))
    return q.guardBy (.app ⟨d.name,[]⟩ [])
  | _ => none

def binary (host : Host) (x : Request) : Option End := do
  let r :: _ := x.signature.rules | none
  let .app seed [] := x.start | none
  let .app h [p,w] := r.rhs | none
  let .dv n t := (match w with | .app _ [v,_] => v | _ => w) | none
  let l ← x.signature.result? p
  let y ← solve ⟨r.ty,l,n,seed.name,h,p,t,r.attrs⟩ (Context.make x host) x
  guard (writable x [y])
  return .finals [y]

structure Drop where
  s : KSort
  l : KSort
  n : KSort
  seed : String
  wrap : Head
  range : Head
  elem : Head
  input : Pat
  attrs : Attrs

def Drop.slice (q : Drop) := Pat.app q.range [.app q.elem [q.input],.dv q.n "1",.dv q.n "0"]
def Drop.out (q : Drop) := Pat.app q.wrap [q.slice]
def Drop.start (q : Drop) := Pat.app ⟨q.seed,[]⟩ []
def Drop.rule (q : Drop) : Rule := ⟨[],q.s,q.start,q.out,q.attrs,none,none⟩

def Drop.check (q : Drop) (ctx : Context) (x : Request) :=
  decide (x.start = q.start ∧ x.signature.result? x.start = some q.s ∧
    x.signature.rules = [q.rule] ∧ (Point.blocking.key,"applied-blocks") ∈ x.readings ∧
    Collapse.profile ctx ⟨q.seed,[]⟩ [] q.s = true ∧ ctx.total ⟨q.seed,[]⟩ = true ∧
    Collapse.profile ctx q.wrap [q.l] q.s = true ∧ ctx.separated ⟨q.seed,[]⟩ q.wrap = true ∧
    ctx.functional q.wrap = true ∧ q.out.closed = true ∧ q.out.every (P1.nodeOK ctx.sig []) = true ∧
    ctx.sig.result? q.input = some Collections.item ∧ q.input.every (P1.nodeOK ctx.sig []) = true ∧
    ctx.sig.result? q.slice = some q.l ∧ q.slice.every (P1.nodeOK ctx.sig []) = true ∧
    ctx.sig.sortOK [] q.n = true ∧ domainName? ctx.sig q.n = some integers.hook ∧
    domainName? ctx.sig q.l = some "LIST.List" ∧ Collections.element? ctx.sig q.l = some q.elem ∧
    Collections.named ctx.sig q.elem [Collections.item] q.l "LIST.element" = true ∧
    Collections.named ctx.sig q.range [q.l,q.n,q.n] q.l "LIST.range" = true ∧
    ctx.sig.declarations.all (fun d => !hasHook d.attrs "LIST.unit") = true ∧ ctx.inhabited q.input = false)

def drop? (x : Request) : Option Drop := do
  let [r] := x.signature.rules | none
  let .app a [] := x.start | none
  let .app h [p@(.app g [.app e [v],.dv n _,_])] := r.rhs | none
  let l ← x.signature.result? p
  return ⟨r.ty,l,n,a.name,h,g,e,v,r.attrs⟩

def dropped (host : Host) (x : Request) : Option End := do
  let q ← drop? x
  guard (q.check (Context.make x host) x && writable x [q.out])
  return .finals [q.out]

def detect (host : Host) (x : Request) := binary host x <|> dropped host x

end KoreLean.Rulings.HeldImage
