import KoreLean.Rulings.Cut
import KoreLean.Rulings.SetImage

namespace KoreLean.Rulings.SetCut
open Exec Builtin.Collections

def tiny (ctx : Context) (t : KSort) :=
  SetImage.small ctx t || ((roles? ctx.sig .set t).isSome && SetImage.covered ctx item)

def apart (ctx : Context) (t : KSort) (p q : Pat) :=
  ctx.statedAt t (.un .neg t (.bin .conj t p q))

/-- Two nonempty regions avoiding a common point in a carrier of size ≤ 2 coincide. -/
def same (ctx : Context) (t : KSort) (p q : Pat) :=
  ctx.sig.axioms.any fun f => match f.body with
  | .un .neg _ (.bin .conj _ _ z) =>
    Refute.vertex ctx t z && apart ctx t p z && apart ctx t q z
  | _ => false

/-- A left inverse at two apart inputs witnesses two distinct image points.
    The forward relation need not be functional. -/
def spans (ctx : Context) (t : KSort) : Pat → Pat → Bool
  | .app i [p], .app j [q] => ctx.sig.axioms.any fun f => match f.body with
    | .cmp .eq u _ (.app g [_]) (.var x) =>
      decide (i = j ∧ x.isSet = false ∧ x.ty = u ∧ Collapse.profile ctx i [u] t = true ∧
        Refute.vertex ctx u p = true ∧ Refute.vertex ctx u q = true ∧ apart ctx u p q = true ∧
        ctx.statedAt u (.cmp .eq u u (.app g [.app i [.var x]]) (.var x)) = true)
    | _ => false
  | _,_ => false

def reduce (ctx : Context) (fs : List Pat) : Option Pat := do
  match fs with
  | [.bin .conj s a@(.app h [p]) (.un .neg _ b@(.app g [q])),.bin .conj _ u _] =>
    let t ← ctx.sig.result? p
    guard (decide (h = g ∧ tiny ctx t = true ∧ Refute.vertex ctx t p = true ∧
      Refute.vertex ctx t q = true ∧ same ctx t p q = true ∧ Refute.vertex ctx s a = true ∧
      Refute.vertex ctx s u = true ∧ fs = [.bin .conj s a (.un .neg s b),
        .bin .conj s u (Cut.overlap s a b)]))
    return u
  | .bin .conj s a@(.app h [p]) (.bin .conj _ (.un .neg _ b@(.app g [q]))
      (.un .neg _ c@(.app k [r]))) :: .bin .conj _ u _ :: _ =>
    let t ← ctx.sig.result? p
    guard (decide (h = g ∧ h = k ∧ tiny ctx t = true ∧ Refute.vertex ctx t p = true ∧
      spans ctx t q r = true ∧ Refute.vertex ctx s a = true ∧ Refute.vertex ctx s u = true ∧
      fs = Cut.partition s a b c u))
    return u
  | _ => none

end KoreLean.Rulings.SetCut
