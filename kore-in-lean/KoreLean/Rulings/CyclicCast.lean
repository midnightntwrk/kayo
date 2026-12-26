import KoreLean.Interpreter.Step
import KoreLean.Rulings.Stationary

namespace KoreLean.Rulings.CyclicCast
open Exec

/-- t399 also applies to chains returning to their source sort.
    Neither an off-relation self-cast nor an arbitrary injection is identified. -/
def Laws (sig : Signature) (M : Model) : Prop :=
  ∀ a b, Below sig a b → Below sig b a → uniqueInjection sig = true →
    ∀ x z, M.carrier a x → (M.rel (injection a a).head [x] z ↔
      ∃ y, M.rel (injection a b).head [x] y ∧ M.rel (injection b a).head [y] z)

def full (ctx : Context) (s a b : KSort) :=
  ctx.sig.axioms.any fun f => match f.body.instantiate (fun _ => s) with
    | .bind .ex _ v (.cmp .eq _ _ _ (.app _ [.var x])) =>
      decide (v ≠ x ∧ v.isSet = false ∧ x.isSet = false ∧ v.ty = b ∧ x.ty = a ∧
        ctx.statedAt s (.bind .ex s v (.cmp .eq b s (.var v)
          (.app (injection a b).head [.var x]))) = true)
    | _ => false

def erase (ctx : Context) : List Pat → Bool
  | [.bin .conj _ _ (.un .neg s (.bind .ex _ x p))] =>
    let t := x.ty
    decide (p = .app (injection t s).head [.var x] ∧ x.isSet = false ∧
      ctx.sig.sortOK [] s = true ∧ Context.edgeAt ctx.sig s s t = true ∧
      Context.edgeAt ctx.sig s t s = true ∧ uniqueInjection ctx.sig = true ∧
      full ctx s s t = true ∧ full ctx s t s = true)
  | _ => false

end KoreLean.Rulings.CyclicCast
