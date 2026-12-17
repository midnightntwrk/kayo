import KoreLean.Rulings.Separation

/-! t745 (3) beside t836 (e). A written no-junk sentence leaves a sort only
    its generators' elements. Where one written equation at each generator
    states a function's value there, an existential over the sort that asks
    the function for another value is the empty set. -/

namespace KoreLean.Rulings.Exhaustion
open Exec Exec.Refute OneElement

/-- One generator's equation, at its membership premise. -/
structure Case where
  law : Formula
  point : Var
  args : List Var
  value : Pat
  deriving Inhabited, Repr, DecidableEq

structure Found where
  law : Formula
  sort : KSort
  binder : Var
  function : Head
  out : KSort
  denied : Pat
  consequence : Option Pat
  generators : List Head
  cases : List Case
  deriving Inhabited, Repr, DecidableEq

namespace Case

def shape (c : Case) (s a out : KSort) (g f : Head) : Pat :=
  .bin .imp s
    (.bin .conj s (.top s)
      (.bin .conj s (.cmp .mem a s (.var c.point) (.app g (c.args.map Pat.var))) (.top s)))
    (.cmp .eq out s (.app f [.var c.point]) (.bin .conj out c.value (.top out)))

def check (ctx : Context) (s a out : KSort) (f : Head) (denied : Pat) (g : Head) (c : Case) :=
  read ctx s c.law && c.law.body.instantiate (fun _ => s) == c.shape s a out g f &&
    decide (c.point :: c.args).Nodup && !c.point.isSet && c.point.ty == a &&
    c.args.all (fun v => !v.isSet) &&
    vertex ctx out c.value && c.value.closed && Conflict.disjoint ctx c.value denied

end Case

namespace Found

def body (w : Found) : Pat :=
  .bind .ex w.sort w.binder
    (.cmp .eq w.out w.sort (.app w.function [.var w.binder]) w.denied)

def shape (w : Found) : Pat :=
  match w.consequence with
  | none => .bin .imp w.sort (.top w.sort) w.body
  | some d => .bin .imp w.sort (.un .neg w.sort w.body) d

def check (ctx : Context) (w : Found) :=
  read ctx w.sort w.law && w.law.body.instantiate (fun _ => w.sort) == w.shape &&
    !w.binder.isSet && ctx.info.covers.contains (w.binder.ty,w.generators) &&
    checkedAt ctx w.out w.denied && w.denied.closed &&
    w.generators.all (fun g => w.cases.any fun c =>
      (ctx.sig.profile? g).any (fun (args,_) => args == c.args.map Var.ty) &&
        c.check ctx w.sort w.binder.ty w.out w.function w.denied g) &&
    w.consequence.all (Quantified.empty ctx w.sort)

end Found

def case? (ctx : Context) (s : KSort) (g : Head) : Option Case :=
  ctx.sig.axioms.findSome? fun f =>
    match f.body.instantiate (fun _ => s) with
    | .bin .imp _ (.bin .conj _ (.top _) (.bin .conj _ (.cmp .mem _ _ (.var x) (.app k ps)) (.top _)))
        (.cmp .eq _ _ _ (.bin .conj _ v (.top _))) =>
      if k == g then (variables? ps).map fun vs => ⟨f,x,vs,v⟩ else none
    | _ => none

def candidates (ctx : Context) (s : KSort) : List Found :=
  ctx.sig.axioms.filterMap fun f => do
    let (v,body,rhs) ← match f.body.instantiate (fun _ => s) with
      | .bin .imp _ (.top _) (.bind .ex _ v p) => some (v,p,none)
      | .bin .imp _ (.un .neg _ (.bind .ex _ v p)) d => some (v,p,some d)
      | _ => none
    let .cmp .eq out _ (.app h [.var _]) denied := body | none
    let (_,hs) ← ctx.info.covers.find? fun (t,_) => t == v.ty
    return Found.mk f s v h out denied rhs hs (hs.filterMap (case? ctx s))

def find? (ctx : Context) (s : KSort) : Option Found :=
  (candidates ctx s).find? (Found.check ctx)

def citations (host : Builtin.Host) (x : Request) : Option (List Entry) := do
  let ctx := Context.make x host
  let s ← ctx.sig.result? x.start
  let w ← find? ctx s
  return (Entry.connectives :: resting host x w.check ++ [Entry.writtenFacts]).eraseDups

end KoreLean.Rulings.Exhaustion
