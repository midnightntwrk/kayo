import KoreLean.Rulings.Separation
import KoreLean.Rulings.Collapse

namespace KoreLean.Rulings.Family
open Exec

/-- Two ordinary productions at one result sort. The nullary profiles
    are tied. In the unary case the overload must write the lower cast. -/
def production (sig : Signature) (h : Head) (ts : List KSort) (s : KSort) :=
  sig.declarations.any fun d => Separation.opOK sig d ⟨h,ts,s⟩ && d.params.isEmpty &&
    !d.hooked && !hookForm d.attrs && !hasAttr d.attrs "function" && !lawForm d &&
    (constructorTerm d || bare d.attrs "anywhere") &&
    !["sortInjection","macro","macro-rec","alias'Kywd'","alias-rec"].any (bare d.attrs)

def site (sig : Signature) (a s : KSort) (p g : Head) (small large : List KSort) :=
  let pair := (p.name,g.name)
  p.name != g.name && s != .app "SortK" [] && production sig p small s &&
  production sig g large s && uniqueInjection sig &&
  if small.isEmpty then
    large.isEmpty && (OverloadPolicy.edges sig == [pair] || OverloadPolicy.edges sig == [pair.swap]) &&
      sig.axioms.all fun f => !hasOverload f.conventions || (f.body matches .top _)
  else
    small == [a] && large == [s] && OverloadPolicy.edges sig == [pair] &&
    sig.axioms.all fun f => !hasOverload f.conventions || match f.body with
      | .cmp .eq _ _ (.app h [.app j [.var x]]) (.app k [.var y]) =>
        h == g && j == (injection a s).head && k == p && x == y && !x.isSet && x.ty == a
      | _ => false

/-- t407. The smaller member is uncovered everywhere. A general
    production can overlap it only on arguments in the lower image.
    Both profiles are comparable, hence their meet belongs to the family. -/
def Laws (sig : Signature) (c : Choice) (M : Model) : Prop :=
  ∀ a s, Below sig a s → ¬ LeSort sig s a →
  c Point.overload.key = "overload-equal" →
  (c Point.uncovered.key = "overload-equal" ∨ c Point.uncovered.key = "meet-closed-family") →
  ∀ p g small large, site sig a s p g small large = true →
    M.Disjoint (injection a s) ⟨p,small,s⟩ ∧
    (small = [a] → large = [s] → ∀ i j z, M.carrier a i → M.carrier s j →
      M.rel p [i] z → M.rel g [j] z → ∃ k, M.carrier a k ∧ M.rel (injection a s).head [k] j)

def enabled (ctx : Context) (a s : KSort) :=
  Separation.edge ctx a s && selected ctx.readings Point.overload == some "overload-equal" &&
    (selected ctx.readings Point.uncovered == some "overload-equal" ||
     selected ctx.readings Point.uncovered == some "meet-closed-family")

def member (ctx : Context) (a s : KSort) (p : Head) (ts us : List KSort) :=
  enabled ctx a s && ctx.sig.declarations.any fun d => site ctx.sig a s p ⟨d.name,[]⟩ ts us

def outside (ctx : Context) (s : KSort) : Pat → Pat → Bool
  | .app p [],.app ⟨"inj",[a,t]⟩ [u] =>
    decide (t = s ∧ Refute.vertex ctx a u = true ∧ member ctx a s p [] [] = true)
  | .app ⟨"inj",[a,t]⟩ [u],.bind .ex _ x (.app p [.var y]) =>
    decide (t = s ∧ x = y ∧ x.ty = a ∧ x.isSet = false ∧ Refute.vertex ctx a u = true ∧
      member ctx a s p [a] [s] = true)
  | .app h [.app g [.app ⟨"inj",[b,t]⟩ [u]]],.bind .ex _ x (.app k [.app p [.var y]]) =>
    let a := x.ty
    decide (x = y ∧ x.isSet = false ∧ h = k ∧ Collapse.profile ctx h [t] s = true ∧
      ctx.injective h = true ∧ Refute.vertex ctx b u = true ∧
      Refute.vertex ctx t (.app (injection b t).head [u]) = true ∧
      Collapse.profile ctx g [t] t = true ∧ Collapse.profile ctx p [a] t = true ∧
      Collapse.profile ctx (injection b t).head [b] t = true ∧
      Collapse.profile ctx (injection a t).head [a] t = true ∧
      ctx.separated (injection b t).head (injection a t).head = true ∧
      enabled ctx a t = true ∧ site ctx.sig a t p g [a] [t] = true)
  | _,_ => false

def reduce (ctx : Context) : List Pat → Option Pat
  | [.bin .conj s p (.un .neg t q)] => if s == t && Refute.vertex ctx s p && outside ctx s p q then some p else none
  | [.bin .conj s p (.un .neg t q),.bin .conj _ _ extra] =>
    let hit := Pat.test .ceil s s (.bin .conj s p q)
    if s == t && Refute.vertex ctx s p && outside ctx s p q && (extra == hit || extra == .bin .conj s (.un .neg s q) hit)
    then some p else none
  | _ => none

end KoreLean.Rulings.Family
