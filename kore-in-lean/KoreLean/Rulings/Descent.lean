import KoreLean.Rulings.Collapse

namespace KoreLean.Rulings.Descent
open Exec Builtin Collections

def equation (t a : KSort) (x : Var) (lhs : Head) (arg rhs : Pat) :=
  Pat.bin .imp t (.bin .conj t (.top t) (.bin .conj t (.cmp .mem a t (.var x) arg) (.top t)))
    (.cmp .eq t t (.app lhs [.var x]) (.bin .conj t rhs (.top t)))

def cover (ctx : Context) (a b : KSort) (h : Head) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bin .disj _ (.bind .ex _ x _) _ => decide (x.ty = b ∧ x.isSet = false ∧
      ctx.statedAt a (.bin .disj a (.bind .ex a x (.app h [.var x])) (.bot a)) = true)
    | _ => false

/-- Every point at a has a predecessor at b. The measure at that
    predecessor is one less by the written equation and INT.add. -/
def step (ctx : Context) (t a b : KSort) (d e : Head) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bin .imp _ (.bin .conj _ _ (.bin .conj _ (.cmp .mem _ _ (.var x) (.app h [.var y])) _))
        (.cmp .eq _ _ _ (.bin .conj _ (.app op _) _)) =>
      decide (x.ty = a ∧ y.ty = b ∧ x ≠ y ∧ x.isSet = false ∧ y.isSet = false ∧
        Collapse.profile ctx e [b] t = true ∧ named ctx.sig op [t,t] t "INT.add" = true ∧
        cover ctx a b h = true ∧ ctx.statedAt t (equation t a x d (.app h [.var y])
          (.app op [.app e [.var y],.dv t "1"])) = true)
    | _ => false

def positive (ctx : Context) (t u : KSort) (pos : Head) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bin .imp _ (.bin .conj _ _ (.bin .conj _ (.cmp .mem _ _ (.var x) (.var y)) _))
        (.cmp .eq _ _ _ (.bin .conj _ (.app op _) _)) =>
      decide (x.ty = t ∧ y.ty = t ∧ x.isSet = false ∧ y.isSet = false ∧
        named ctx.sig op [t,t] u "INT.ge" = true ∧
        ctx.statedAt u (equation u t x pos (.var y) (.app op [.var y,.dv t "0"])) = true)
    | _ => false

def forces (ctx : Context) (p q : Head) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bin .imp _ (.un .neg _ (.cmp .eq r _ _ _))
        (.cmp .eq u _ (.app pos [.app d [.var v]]) _) =>
      decide (v.isSet = false ∧ ctx.sig.sortOK [] v.ty = true ∧ ctx.sig.sortOK [] u = true ∧
        domainName? ctx.sig u = some booleans.hook ∧ ctx.statedAt u
          (.bin .imp u (.un .neg u (.cmp .eq r u (.app p []) (.app q [])))
            (.cmp .eq u u (.app pos [.app d [.var v]]) (.dv u "true"))) = true ∧
        ctx.sig.declarations.any (fun e => match e.args with
          | [b] =>
            let t := e.result
            let h := Head.mk e.name []
            decide (ctx.sig.sortOK [] t = true ∧ domainName? ctx.sig t = some integers.hook ∧
              positive ctx t u pos = true ∧ step ctx t v.ty b d h = true ∧ step ctx t b v.ty h d = true)
          | _ => false) = true)
    | _ => false

def reduce (ctx : Context) : Pat → Pat → Option Pat
  | .bin .conj s l@(.app h [.app p []]) (.un .neg _ r@(.app k [.app q []])),
    .bin .conj _ out guardPat =>
    if h = k ∧ guardPat = .test .ceil s s (.bin .conj s l r) ∧ Refute.vertex ctx s out = true ∧
      Refute.vertex ctx s l = true ∧ forces ctx p q = true then some out else none
  | _,_ => none

end KoreLean.Rulings.Descent
