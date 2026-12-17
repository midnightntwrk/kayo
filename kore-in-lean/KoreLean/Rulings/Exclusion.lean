import KoreLean.Rulings.Cut

namespace KoreLean.Rulings.Exclusion
open Exec

def assignment (s t : KSort) (cond val rhs : Pat) :=
  Pat.bin .imp s cond (.cmp .eq t s val (.bin .conj t rhs (.top t)))

/-- Two simultaneously applicable, directly asserted equations give
    disjoint values. Their simultaneous premise therefore cannot hold. -/
def denied (ctx : Context) (s : KSort) (cond : Pat) :=
  ctx.sig.axioms.any fun f => match f.body.instantiate (fun _ => s) with
  | .bin .imp _ _ (.cmp .eq t _ v (.bin .conj _ a _)) =>
    ctx.sig.axioms.any fun g => match g.body.instantiate (fun _ => s) with
    | .bin .imp _ _ (.cmp .eq _ _ _ (.bin .conj _ b _)) =>
      decide (ctx.statedAt s (assignment s t (.top s) v a) = true ∧
        ctx.statedAt s (assignment s t cond v b) = true ∧
        Refute.vertex ctx t a = true ∧ Refute.checkedAt ctx t b = true ∧ ctx.apart b a = true)
    | _ => false
  | _ => false

def outside (s : KSort) (x : Var) (a c : Pat) :=
  let mem := Pat.cmp .mem s s (.var x)
  Pat.bind .ex s x (.bin .conj s (mem (.var x))
    (.bin .conj s (.un .neg s (mem a)) (.un .neg s (mem c))))

def third (ctx : Context) (s : KSort) (a c : Pat) :=
  ctx.sig.axioms.any fun f => match f.body.instantiate (fun _ => s) with
  | .bin .imp _ (.un .neg _ (.bind .ex _ x _)) _ =>
    decide (x.ty = s ∧ x.isSet = false ∧ a.closed = true ∧ c.closed = true ∧
      a.binderKinds = true ∧ c.binderKinds = true ∧
      denied ctx s (.un .neg s (outside s x a c)) = true)
  | .bin .imp _ (.un .neg _ (.test .ceil _ _ p)) _ =>
    decide (Refute.checkedAt ctx s p = true ∧ denied ctx s (.un .neg s (.test .ceil s s p)) = true ∧
      denied ctx s (Cut.overlap s p a) = true ∧ denied ctx s (Cut.overlap s p c) = true)
  | _ => false

def reduce (ctx : Context) : Pat → Pat → Option Pat
  | .bin .conj _ a (.un .neg s b), .bin .conj _ c test =>
    if test = Cut.overlap s a b ∧ Refute.vertex ctx s a = true ∧
        Refute.vertex ctx s b = true ∧ ctx.singleton b = true ∧
        ctx.statedAt s (.bin .disj s a (.bin .disj s b (.bin .disj s c (.bot s)))) = true ∧
        third ctx s a c = true then some a else none
  | _,_ => none

end KoreLean.Rulings.Exclusion
