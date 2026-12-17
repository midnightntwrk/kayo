import KoreLean.Rulings.Separation

/-! t836 clause (i), the membership form. A written no-junk sentence puts
    every element of its sort in a listed generator's set. A term with an
    element apart from every listed generator's terms has no denotation. -/

namespace KoreLean.Rulings.Membership
open Exec Exec.Refute

def variables (args : List KSort) : List Var :=
  args.zipIdx.map fun (t,i) => ⟨s!"V{i}",t,false⟩

def generic (h : Head) (args : List KSort) : Pat :=
  .app h ((variables args).map Pat.var)

/-- The term shares no element with any term of the head. -/
def outside (ctx : Context) (s : KSort) (q : Pat) (h : Head) : Bool :=
  (ctx.sig.profile? h).any fun (args,_) =>
    decide (variables args).Nodup && (variables args).all (fun v => !v.isSet) &&
      (variables args).map Var.ty == args &&
      checkedAt ctx s (generic h args) && Conflict.disjoint ctx q (generic h args)

/-- t407 at a two-member unary family. The general member's term at an
    argument apart from the lower image shares no element with a term of
    the least member. -/
def uncovered (ctx : Context) (s : KSort) (q : Pat) (h : Head) : Bool :=
  match q with
  | .app g [y] => ctx.info.subsorts.any fun (a,t) =>
      t == s && a != s && Separation.edge ctx a s &&
      (injection a s).head.sorts.all (ctx.sig.sortOK []) &&
      checkedAt ctx s y && y.closed && outside ctx s y (injection a s).head &&
      ctx.sig.declarations.any fun p => ctx.sig.declarations.any fun general =>
        h == (Separation.unary p a s).head && g == (Separation.unary general s s).head &&
        ctx.sig.profile? (Separation.unary p a s).head == some ([a],s) &&
        Separation.leaf ctx p && Separation.opOK ctx.sig p (Separation.unary p a s) &&
        Separation.twoMembers ctx.sig p general &&
        Separation.opOK ctx.sig general (Separation.unary general s s)
  | _ => false

/-- t407 at an anywhere member no overload equation covers. Its constant
    shares no element with a constructor outside every family. -/
def loose (ctx : Context) (s : KSort) (q : Pat) (h : Head) : Bool :=
  match q with
  | .app m [] => (ctx.sig.profile? h).any fun (args,out) =>
      out == s && ctx.sig.declarations.any fun d => ctx.sig.declarations.any fun e =>
        Separation.opOK ctx.sig d ⟨m,[],s⟩ && Separation.looseAt ctx d &&
          Separation.opOK ctx.sig e ⟨h,args,out⟩ && Separation.eligible228 ctx.sig e &&
          bare e.attrs "constructor" && Separation.unequated ctx.sig e.name
  | _ => false

def apart (ctx : Context) (s : KSort) (q : Pat) (h : Head) : Bool :=
  outside ctx s q h || uncovered ctx s q h || loose ctx s q h

def lost (ctx : Context) (s : KSort) (hs : List Head) (q : Pat) : Bool :=
  q.closed && vertex ctx s q && hs.all (apart ctx s q)

/-- A constructor whose result is a sort variable has a term at the sort. -/
def parametric (sig : Signature) (s : KSort) : List Pat :=
  sig.declarations.filterMap fun d =>
    if d.params.length == 1 && d.args.isEmpty && d.result == .var (d.params.headD "") &&
        bare d.attrs "constructor" then
      some (.app ⟨d.name,[s]⟩ [])
    else none

structure Bounds where
  covers : Nat := 4
  terms : Nat := 96
  heads : Nat := 12

def pool (x : Request) (s : KSort) : List Pat :=
  ((queries x).filter Pat.closed ++ parametric x.signature s).eraseDups

structure Found where
  sort : KSort
  heads : List Head
  term : Pat
  deriving Inhabited, Repr, DecidableEq

def Found.check (ctx : Context) (w : Found) : Bool :=
  ctx.info.covers.contains (w.sort,w.heads) && lost ctx w.sort w.heads w.term

def find? (ctx : Context) (x : Request) (b : Bounds := {}) : Option Found :=
  if ctx.info.covers.length ≤ b.covers then
    ctx.info.covers.findSome? fun (s,hs) =>
      let terms := pool x s
      if hs.length ≤ b.heads && terms.length ≤ b.terms then
        (terms.find? (lost ctx s hs)).map fun q => ⟨s,hs,q⟩
      else none
  else none

/-- The conventions an apartness is lost without. A family member stands
    apart from an outside constructor by t407, whatever t396 reads. -/
def rests (others : List (Convention × Context)) (s : KSort) (q : Pat) (h : Head) :
    List Convention :=
  let found := (others.filter fun (_,ctx) => !apart ctx s q h).map Prod.fst
  if found.contains .overloadApart then found.filter (· != .constructorApart) else found

def citations (host : Builtin.Host) (x : Request) : Option (List Entry) := do
  let ctx := Context.make x host
  let w ← find? ctx x
  guard (w.check ctx)
  let others := (Convention.all.filter fun c => c.entry.bears x.signature).map fun c =>
    (c,Context.make (c.without x) host)
  let alive := (others.filter fun (_,other) => !vertex other w.sort w.term).map Prod.fst
  let needed := (alive ++ w.heads.flatMap (rests others w.sort w.term)).eraseDups
  return needed.map Convention.entry ++ [.writtenFacts]

end KoreLean.Rulings.Membership
