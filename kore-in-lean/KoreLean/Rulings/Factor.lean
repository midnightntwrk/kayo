import KoreLean.Rulings.Collapse
import KoreLean.Rulings.Cut

namespace KoreLean.Rulings.Factor
open Exec Builtin Builtin.Collections

def iterate (ctx : Context) (s t : KSort) (h : Head) :=
  decide (ctx.strictlyBelow t s = true ∧ domainName? ctx.sig t = some integers.hook ∧
    (UnaryTerms.point.key,"terms-only") ∈ ctx.readings ∧
    (Point.finiteTerms.key,"generated") ∈ ctx.readings ∧
    (Point.constructorMeaning.key,"constructors-unless-equated") ∈ ctx.readings ∧
    UnaryTerms.site ctx.sig s t h = true)

def lift (ctx : Context) (s t : KSort) (h j g : Head) :=
  ctx.sig.axioms.any fun f => match f.body with
  | .cmp .eq _ _ (.app _ [.app _ [.var x]]) _ =>
    decide (x.ty = t ∧ x.isSet = false ∧ Collapse.profile ctx j [t] s = true ∧
      Collapse.profile ctx g [t] t = true ∧ ctx.sig.sortOK [] s = true ∧
      ctx.statedAt s (.cmp .eq s s (.app h [.app j [.var x]]) (.app j [.app g [.var x]])) = true)
  | _ => false

def equation (t : KSort) (g m : Head) (x y : Var) (a : String) (rev : Bool) :=
  let bind := if rev then Pat.cmp .mem t t (.var y) (.var x) else .cmp .mem t t (.var x) (.var y)
  Pat.bin .imp t (.bin .conj t (.top t) (.bin .conj t bind (.top t)))
    (.cmp .eq t t (.app g [.var x]) (.bin .conj t (.app m [.dv t a,.var y]) (.top t)))

def scales (ctx : Context) (t : KSort) (g : Head) (k : Int) :=
  ctx.sig.axioms.any fun f => match f.body with
  | .bin .imp _ (.bin .conj _ _ (.bin .conj _ (.cmp .mem _ _ (.var u) (.var v)) _))
      (.cmp .eq _ _ (.app _ [.var x]) (.bin .conj _ (.app m [.dv _ a,.var y]) _)) =>
    decide (x.ty = t ∧ y.ty = t ∧ x.isSet = false ∧ y.isSet = false ∧
      intToken? a = some k ∧ named ctx.sig m [t,t] t "INT.mul" = true ∧
      ctx.statedAt t (equation t g m x y a (u == y && v == x)) = true)
  | _ => false

def lifted (ctx : Context) (s t : KSort) (h j : Head) (k : Int) :=
  ctx.sig.declarations.any fun d =>
    let g : Head := ⟨d.name,[]⟩
    lift ctx s t h j g && scales ctx t g k

def misses (ctx : Context) (s : KSort) (h : Head) : Pat → Bool
  | .app j [.dv t n] => ctx.sig.axioms.any fun f => match f.body with
    | .bin .imp _ _ (.cmp .eq _ _ _ (.bin .conj _ (.app _ [.dv _ a,_]) _)) =>
      match intToken? a, intToken? n with
      | some k, some l => decide (¬ k ∣ l ∧ j = (injection t s).head ∧
          ctx.sig.sortOK [] t = true ∧ ctx.injective j = true ∧
          iterate ctx s t h = true ∧ lifted ctx s t h j k = true)
      | _,_ => false
    | _ => false
  | _ => false

def onto (ctx : Context) (s t : KSort) (j : Head) :=
  ctx.sig.declarations.any fun d =>
    let h : Head := ⟨d.name,[]⟩
    j == (injection t s).head && iterate ctx s t h &&
      ctx.sig.declarations.any fun e => lift ctx s t h j ⟨e.name,[]⟩

/-- Zero is fixed by multiplication by any integer. An auxiliary map
    commuting with that multiplication therefore gives a preimage. -/
def fixed (ctx : Context) (s : KSort) (h : Head) (p : Pat) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bin .imp _ _ (.cmp .eq _ _ w@(.app j [.dv t "0"]) _) =>
      decide (Refute.vertex ctx s p = true ∧ ctx.statedAt s (.bin .imp s (.top s)
        (.cmp .eq s s w p)) = true ∧ domainName? ctx.sig t = some integers.hook ∧
        ctx.sig.sortOK [] t = true ∧ ctx.sig.axioms.any (fun eqn => match eqn.body with
          | .bin .imp _ _ (.cmp .eq _ _ _ (.bin .conj _ (.app _ [.dv _ a,_]) _)) =>
            (intToken? a).any (lifted ctx s t h j)
          | _ => false) = true)
    | _ => false

def unit (ctx : Context) (s : KSort) (h : Head) : Pat → Bool
  | .app j [p] => match ctx.sig.result? p with
    | some t => decide (Refute.vertex ctx t p = true ∧ domainName? ctx.sig t = some integers.hook ∧
        ctx.sig.sortOK [] t = true ∧ lifted ctx s t h j 1 = true)
    | _ => false
  | _ => false

def positive (ctx : Context) (s : KSort) (x : Var) (h : Head) (p : Pat) :=
  onto ctx s x.ty h || (x.ty == s && (unit ctx s h p || fixed ctx s h p))

def test (ctx : Context) (u : KSort) (a b : Pat) : Option Bool := do
  match a,b with
  | .app r [p], .bind .ex _ x (.app _ [.app h _]) =>
    let s ← ctx.sig.result? p
    guard (decide (b = .bind .ex u x (.app r [.app h [.var x]]) ∧
      x.isSet = false ∧ Refute.vertex ctx u a = true ∧ Refute.vertex ctx s p = true))
    if positive ctx s x h p then return true
    guard (decide (x.ty = s ∧ Collapse.profile ctx r [s] u = true ∧ ctx.injective r = true ∧
      Collapse.profile ctx h [s] s = true ∧ misses ctx s h p = true))
    return false
  | .app r [p,q], .bind .ex _ x (.app _ [.app h _,v]) =>
    let s := x.ty
    guard (decide (b = .bind .ex u x (.app r [.app h [.var x],v]) ∧
      x.isSet = false ∧ p = q ∧ Refute.vertex ctx s p = true ∧ ctx.singleton p = true ∧
      Refute.vertex ctx s v = true ∧ Collapse.profile ctx r [s,s] u = true ∧ ctx.injective r = true ∧
      Collapse.profile ctx h [s] s = true ∧ misses ctx s h v = true))
    return false
  | _,_ => none

def reduce (ctx : Context) (p q : Pat) : Option Pat := do
  let .bin .conj u l (.test .ceil _ _ (.bin .conj _ a b)) := p | none
  let .bin .conj _ r _ := q | none
  guard (decide (p = .bin .conj u l (Cut.overlap u a b) ∧
    q = .bin .conj u r (.un .neg u (Cut.overlap u a b)) ∧
    Refute.vertex ctx u l = true ∧ Refute.vertex ctx u r = true))
  return if ← test ctx u a b then l else r

end KoreLean.Rulings.Factor
