import KoreLean.Rulings.Stationary

namespace KoreLean.Rulings.UnaryTerms
open Builtin Exec

def point : Point := ⟨"overloading-constructor-in-left-side","kk:t332-ovl-fun-lhs-int"⟩

def image (s : KSort) (x : Var) (g : Head) :=
  Pat.bind .ex s x (.app g [.var x])

def cover (s t : KSort) (h : Head) (x y : Var) :=
  Pat.bin .disj s (image s x h)
    (.bin .disj s (image s y (injection t s).head) (.bot s))

/-- Only the unary overload and the written subsort contribute generators.
    A constructor-marked injection can generate additional terms at
    instances outside the subsort relation, so it is excluded here. -/
def site (sig : Signature) (s t : KSort) (h : Head) :=
  s != t && s != .app "SortK" [] && s.ground && t.ground &&
  sig.sentences.any (fun | .sortDecl a => KSort.app a.name [] == s | _ => false) &&
  uniqueInjection sig && (sig.axioms.flatMap subPairs).eraseDups == [(t,s)] &&
  sig.sentences.all (fun
    | .sortDecl d => KSort.app d.name [] != s ||
        (d.params.isEmpty && !d.hooked && !hookForm d.attrs && !d.hasDomainValues)
    | .symbol d => (bare d.attrs "sortInjection" && !hasAttr d.attrs "constructor" &&
          !hookForm d.attrs && !bare d.attrs "anywhere" &&
          (sig.axioms.flatMap overloadPairs).all fun e => e.1 != d.name && e.2 != d.name) ||
        (!bare d.attrs "sortInjection" && d.params.isEmpty && (d.result != s ||
          (bare d.attrs "function" && !bare d.attrs "constructor" && !hookForm d.attrs) ||
          (h == ⟨d.name,[]⟩ && d.args == [s] &&
          bare d.attrs "anywhere" && !hasAttr d.attrs "function" && !hookForm d.attrs)))
    | .aliasDecl .. => false
    | _ => true) &&
  sig.declarations.any (fun d => d.result == s && h == ⟨d.name,[]⟩ &&
    !bare d.attrs "sortInjection" && !hasAttr d.attrs "function" && !d.hooked) &&
  sig.declarations.any (fun d => d.result == t && d.args == [t] && bare d.attrs "function" &&
    sig.axioms.any fun f => (overloadPairs f).contains (d.name,h.name) && match f.body with
      | .cmp .eq _ r (.app _ [.app _ [.var x]]) _ =>
        !x.isSet && x.ty == t && asserted f && !simplificationAttr f.attrs &&
          f.body == .cmp .eq s r (.app h [.app (injection t s).head [.var x]])
            (.app (injection t s).head [.app ⟨d.name,[]⟩ [.var x]])
      | _ => false) &&
  sig.axioms.any fun f => match f.body with
    | .bin .disj _ (.bind .ex _ x _) (.bin .disj _ (.bind .ex _ y _) _) =>
      f.params.isEmpty && !x.isSet && !y.isSet && x.ty == s && y.ty == t &&
        f.body == cover s t h x y && asserted f && !simplificationAttr f.attrs
    | _ => false

/-- t332 terms-only with t710 generated. Induction over finite Exp terms.
    This is stronger than the written one-layer cover. -/
def Laws (sig : Signature) (c : Choice) (M : Model) : Prop :=
  ∀ t s, Below sig t s → domainName? sig t = some integers.hook →
    c point.key = "terms-only" → c Point.finiteTerms.key = "generated" →
    c Point.constructorMeaning.key = "constructors-unless-equated" →
    ∀ h, site sig s t h = true → ∀ P : Region M.Val,
      (∀ i z, M.carrier t i → M.rel (injection t s).head [i] z → P z) →
      (∀ a z, M.carrier s a → P a → M.rel h [a] z → P z) →
      Included (M.carrier s) P

end KoreLean.Rulings.UnaryTerms
