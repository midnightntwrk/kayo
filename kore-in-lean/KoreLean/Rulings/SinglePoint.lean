import KoreLean.Rulings.Apartness
import KoreLean.Rulings.Separation

/-! t836 (a). A written no-junk sentence leaves a sort one element. Two
    written equations whose premises hold there state a function's value
    at that element to be two apart terms. -/

namespace KoreLean.Rulings.SinglePoint
open Exec Exec.Refute OneElement

/-- One equation at its membership premise. -/
structure Arm where
  law : Formula
  point : Var
  place : Pat
  value : Pat
  deriving Inhabited, Repr, DecidableEq

structure Found where
  sort : KSort
  bound : Head
  function : Head
  out : KSort
  first : Arm
  second : Arm
  deriving Inhabited, Repr, DecidableEq

namespace Arm

def shape (a : Arm) (r out : KSort) (f : Head) : Pat :=
  .bin .imp r (premise r a.point a.place)
    (.cmp .eq out r (.app f [.var a.point]) (.bin .conj out a.value (.top out)))

def check (ctx : Context) (r k out : KSort) (f : Head) (a : Arm) :=
  read ctx r a.law && a.law.body.instantiate (fun _ => r) == a.shape r out f &&
    !a.point.isSet && a.point.ty == k && checkedAt ctx k a.place && a.place.closed &&
    ctx.inhabited a.place && vertex ctx out a.value && a.value.closed

end Arm

def Found.check (ctx : Context) (w : Found) :=
  (Limit.cover w.bound).check ctx w.first.point.ty &&
    w.first.check ctx w.sort w.first.point.ty w.out w.function &&
    w.second.check ctx w.sort w.first.point.ty w.out w.function &&
    (Apartness.evidence ctx w.first.value w.second.value).isSome

def arms (ctx : Context) (r : KSort) : List (Head × KSort × Arm) :=
  ctx.sig.axioms.filterMap fun f =>
    match f.body.instantiate (fun _ => r) with
    | .bin .imp _ (.bin .conj _ (.top _) (.bin .conj _ (.cmp .mem _ _ (.var x) c) (.top _)))
        (.cmp .eq out _ (.app g [.var _]) (.bin .conj _ v (.top _))) =>
      if c.closed && v.closed then some (g,out,⟨f,x,c,v⟩) else none
    | _ => none

def candidates (ctx : Context) (r : KSort) : List Found :=
  let found := arms ctx r
  found.flatMap fun (g,out,a) => found.filterMap fun (h,_,b) =>
    if g == h && a.value != b.value then
      (ctx.info.covers.findSome? fun (k,hs) =>
        if k == a.point.ty then hs.head? else none).map fun bound => ⟨r,bound,g,out,a,b⟩
    else none

def find? (ctx : Context) (r : KSort) : Option Found :=
  (candidates ctx r).find? (Found.check ctx)

def citations (host : Builtin.Host) (x : Request) : Option (List Entry) := do
  let ctx := Context.make x host
  let r ← ctx.sig.result? x.start
  let w ← find? ctx r
  let proof ← Apartness.evidence ctx w.first.value w.second.value
  return (proof ++ OneElement.resting host x w.check ++ [Entry.writtenFacts]).eraseDups

end KoreLean.Rulings.SinglePoint
