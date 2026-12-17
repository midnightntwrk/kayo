import KoreLean.Rulings.Collapse

namespace KoreLean.Rulings.SetImage
open Exec Builtin

structure Pair where
  s : KSort
  v : Var
  left : String
  right : String
  seed : String
  guarded : Bool
  attrs : Attrs

def call (n : String) (p : Pat) := Pat.app ⟨n,[]⟩ [p]

def Pair.start (q : Pair) := call q.left (.app ⟨q.seed,[]⟩ [])

def Pair.rule (q : Pair) : Rule :=
  let l := call q.left (.var q.v)
  ⟨[],q.s,if q.guarded then .bin .conj q.s (.top q.s) l else l,
    call q.right (.var q.v),q.attrs,none,none⟩

def Pair.result (q : Pair) : Pat :=
  let x := Var.mk "X" q.v.ty false
  let y := Var.mk "Y" q.v.ty false
  .bind .ex q.s x (.bin .conj q.s (call q.right (.var x))
    (.un .neg q.s (.bind .ex q.s y (call q.left (.var y)))))

def pair? (x : Request) : Option Pair := do
  let [r] := x.signature.rules | none
  let .app a [.app z []] := x.start | none
  let .app b [.var v] := r.rhs | none
  return ⟨r.ty,v,a.name,b.name,z.name,
    (r.writtenLeft matches .bin .conj ..),r.attrs⟩

def Pair.check (q : Pair) (ctx : Context) (x : Request) :=
  decide (q.v.isSet = true ∧ q.s.ground = true ∧ q.v.ty.ground = true ∧
    x.start = q.start ∧ x.signature.rules = [q.rule] ∧
    x.signature.result? x.start = some q.s ∧ x.signature.sortOK [] q.v.ty = true ∧
    ("rewrite-free-set-variable","model-condition") ∈ x.readings ∧
    (Point.blocking.key,"applied-blocks") ∈ x.readings ∧
    Collapse.profile ctx ⟨q.seed,[]⟩ [] q.v.ty = true ∧ ctx.total ⟨q.seed,[]⟩ = true ∧
    Collapse.profile ctx ⟨q.left,[]⟩ [q.v.ty] q.s = true ∧ ctx.total ⟨q.left,[]⟩ = true ∧
    Collapse.profile ctx ⟨q.right,[]⟩ [q.v.ty] q.s = true ∧ ctx.functional ⟨q.right,[]⟩ = true)

def small (ctx : Context) (s : KSort) :=
  ctx.sig.sortOK [] s && domainName? ctx.sig s == some booleans.hook

def packed (ctx : Context) (s : KSort) :=
  ctx.sig.declarations.any fun d =>
    let h : Head := ⟨d.name,[]⟩
    small ctx d.result && Collapse.profile ctx h [s,s] d.result && ctx.total h && ctx.injective h

def covered (ctx : Context) (s : KSort) :=
  (ctx.coversAt s).any fun
    | (t,[h]) => t == s && Collapse.profile ctx h [] s && ctx.functional h
    | _ => false

def solve (ctx : Context) (x : Request) (q : Pair) : Option (List Pat) := do
  guard (q.check ctx x)
  if small ctx q.s then return [q.result]
  guard (packed ctx q.s || covered ctx q.s)
  return []

def detect (host : Host) (x : Request) : Option End := do
  let q ← pair? x
  let fs ← solve (Context.make x host) x q
  guard (writable x fs)
  return .finals fs

end KoreLean.Rulings.SetImage

namespace KoreLean.Rulings.SetImage
open Exec Builtin

structure Slice where
  s : KSort
  input : KSort
  text : String
  seed : String
  wrap : String
  varName : Option String
  attrs : Attrs

def Slice.start (q : Slice) := Pat.app ⟨q.seed,[]⟩ []
def Slice.result (q : Slice) := call q.wrap (.dv q.input q.text)
def Slice.var (q : Slice) := Var.mk (q.varName.getD "X") q.s true

def Slice.rule (q : Slice) : Rule :=
  ⟨[],q.s,q.start,if q.varName.isSome then .bin .conj q.s (.var q.var) q.result else q.result,
    q.attrs,none,none⟩

def slice? (x : Request) : Option Slice := do
  let [r] := x.signature.rules | none
  let .app a [] := x.start | none
  let (v,p) := match r.rhs with
    | .bin .conj _ (.var v) p => (some v.name,p)
    | p => (none,p)
  let .app b [.dv t text] := p | none
  return ⟨r.ty,t,text,a.name,b.name,v,r.attrs⟩

def Slice.check (q : Slice) (ctx : Context) (x : Request) :=
  decide (q.s.ground = true ∧ q.input.ground = true ∧
    x.start = q.start ∧ x.signature.rules = [q.rule] ∧
    x.signature.result? x.start = some q.s ∧ x.signature.sortOK [] q.input = true ∧
    ("rewrite-free-set-variable","model-condition") ∈ x.readings ∧
    (Point.blocking.key,"applied-blocks") ∈ x.readings ∧
    Collapse.profile ctx ⟨q.seed,[]⟩ [] q.s = true ∧ ctx.total ⟨q.seed,[]⟩ = true ∧
    Collapse.profile ctx ⟨q.wrap,[]⟩ [q.input] q.s = true ∧
    ctx.separated ⟨q.seed,[]⟩ ⟨q.wrap,[]⟩ = true ∧
    (q.varName.isSome = true ∨ small ctx q.s = true))

def sliced (host : Host) (x : Request) : Option End := do
  let q ← slice? x
  guard (q.check (Context.make x host) x && writable x [q.result])
  return .finals [q.result]

end KoreLean.Rulings.SetImage
