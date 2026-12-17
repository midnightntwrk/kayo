import KoreLean.Rulings.Apartness
import KoreLean.Rulings.Separation

/-! t836 (g). Written sentences make two terms one set while the text
    keeps the two terms apart, and one of them has an element. -/

namespace KoreLean.Rulings.SharedValue
open Exec Exec.Refute

structure Found where
  sort : KSort
  left : Pat
  right : Pat
  first : Pat
  second : Pat
  deriving Inhabited, Repr, DecidableEq

def Found.check (ctx : Context) (w : Found) :=
  (Apartness.evidence ctx w.left w.right).isSome && vertex ctx w.sort w.left && checkedAt ctx w.sort w.right &&
    checkedAt ctx w.sort w.first && checkedAt ctx w.sort w.second &&
    ctx.normalize w.left == ctx.normalize w.first && ctx.normalize w.right == ctx.normalize w.second &&
    stated ctx w.sort (.cmp .eq w.sort w.sort w.first w.second)

/-- The term itself and the terms an overload axiom's other side writes
    for it. -/
def lifts (ctx : Context) (s : KSort) (p : Pat) : List Pat :=
  p :: match p with
    | .app h args => ctx.sig.axioms.filterMap fun f =>
      match f.body.instantiate (fun _ => s) with
      | .cmp .eq _ _ big (.app k vars) =>
        if hasOverload f.conventions && k == h then (OneElement.variables? vars).bind fun vs =>
          if vs.length == args.length then
            some (big.subst KSort.var fun v => (vs.zip args).lookup v)
          else none
        else none
      | _ => none
    | _ => []

def candidates (ctx : Context) : List Found :=
  ctx.sig.axioms.flatMap fun f =>
    match f.body with
    | .cmp .eq s _ l r =>
      if l.closed && r.closed && l != r && stated ctx s (.cmp .eq s s l r) then
        (lifts ctx s l).flatMap fun p => (lifts ctx s r).map fun q => ⟨s,p,q,l,r⟩
      else []
    | _ => []

def find? (ctx : Context) : Option Found :=
  (candidates ctx).find? (Found.check ctx)

def citations (host : Builtin.Host) (x : Request) : Option (List Entry) := do
  let ctx := Context.make x host
  let w ← find? ctx
  let proof ← Apartness.evidence ctx w.left w.right
  return (proof ++ OneElement.resting host x w.check ++ [Entry.writtenFacts]).eraseDups

end KoreLean.Rulings.SharedValue
