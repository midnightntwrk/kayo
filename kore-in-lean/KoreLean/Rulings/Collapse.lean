import KoreLean.Rulings.Unwritten
import KoreLean.Rulings.HookImages
import KoreLean.Rulings.CyclicCast
import KoreLean.Rulings.UnaryTerms

namespace KoreLean.Rulings.Collapse
open Builtin Builtin.Collections Exec Exec.Refute

def profile (ctx : Context) (h : Head) (ts : List KSort) (s : KSort) :=
  ctx.sig.profile? h == some (ts,s) && h.sorts.all (ctx.sig.sortOK [])

def constantBound (ctx : Context) (s : KSort) (f : Formula) :=
  match f.body.instantiate (fun _ => s) with
  | .cmp .eq _ _ (.var x) (.app a []) =>
    elemVar s x && stated ctx s (.cmp .eq s s (.var x) (.app a []))
  | .bin .disj _ (.app a []) _ => (Limit.cover a).check ctx s
  | _ => false

/-- At length zero every item gives the same list. If the text also
    asserts injectivity at that profile, the items must all be equal. -/
def emptyBound (ctx : Context) (d : SymbolDecl) : Bool :=
  match d.args with
  | [n,_] =>
    let h : Head := ⟨d.name,[]⟩
    named ctx.sig h [n,item] d.result "LIST.make" &&
      domainName? ctx.sig n == some integers.hook && ctx.sig.sortOK [] n &&
      domainName? ctx.sig d.result == some Kind.list.hook && libraryElement ctx.sig .list d.result &&
      profile ctx h [n,item] d.result && ctx.injective h
  | _ => false

/-- t405 and t34. A singleton finite map binds any given item to any
    given value. Lookup at that key returns the value even in a signature
    with no unit or concatenation. No missing-key behavior is imposed. -/
def Lookup (sig : Signature) (M : Model) : Prop :=
  ∀ s, domainName? sig s = some Kind.map.hook → libraryElement sig .map s = true →
    ∀ h, Named sig h [s,item] item "MAP.lookup" →
      ∀ k v, M.carrier item k → M.carrier item v →
        ∃ m, M.carrier s m ∧ M.rel h [m,k] v

def lookupBound (ctx : Context) (d : SymbolDecl) : Bool :=
  match d.args with
  | [s,_] =>
    let h : Head := ⟨d.name,[]⟩
    domainName? ctx.sig s == some Kind.map.hook && libraryElement ctx.sig .map s &&
      named ctx.sig h [s,item] item "MAP.lookup" &&
      profile ctx h [s,item] item && ctx.injective h
  | _ => false

/-- t396 (14) on an ordinary data sort in a monomorphic signature.
    The nullary constructor is its only generator. Unmarked operations
    returning that sort do not contribute alternatives to the cover. -/
def sole (sig : Signature) (s : KSort) (d : SymbolDecl) :=
  stableConstructor d && d.result == s && d.args.isEmpty &&
    sig.rules.all (fun r => r.ty != s) &&
    sig.declarations.any (fun e => e.result == s && !stableConstructor e) &&
    sig.declarations.all (fun e => !stableConstructor e || e.args.isEmpty) &&
    sig.sentences.all fun
    | .symbol e => e.params.isEmpty && !lawForm e && !hasAttr e.attrs "sortInjection" &&
        !hasAttr e.attrs "anywhere" && !hasOverload e.attrs &&
        (e.result != s || ((!bare e.attrs "constructor" || e == d) && !hookForm e.attrs))
    | .sortDecl e => KSort.app e.name [] != s ||
        (!e.hooked && !hookForm e.attrs && !e.hasDomainValues)
    | .ax f => !hasAttr f.conventions "subsort" && !hasOverload f.conventions &&
        !hasAttr f.conventions "overload" && !hasAttr f.attrs "anywhere"
    | .aliasDecl .. => false
    | _ => true

def LocalCover (sig : Signature) (c : Choice) (M : Model) : Prop :=
  c Point.constructorMeaning.key = "constructors-unless-equated" →
    ∀ s d, d ∈ sig.declarations → sole sig s d = true →
      Included (M.carrier s) (M.rel ⟨d.name,[]⟩ [])

structure Extra (sig : Signature) (rs : Readings) (M : Model) : Prop where
  images : ∃ c, ExtendsReadings c rs ∧ HookImages.Laws sig c M
  cycle : CyclicCast.Laws sig M
  terms : ∃ c, ExtendsReadings c rs ∧ UnaryTerms.Laws sig c M
  lookup : Lookup sig M
  cover : ∃ c, ExtendsReadings c rs ∧ LocalCover sig c M

def localBound (ctx : Context) (s : KSort) (d : SymbolDecl) :=
  let p := Pat.app ⟨d.name,[]⟩ []
  ctx.readings.contains (Point.constructorMeaning.key,"constructors-unless-equated") &&
    sole ctx.sig s d && ctx.singleton p && p.every (P1.nodeOK ctx.sig [])

def universal (ctx : Context) (s : KSort) (f : Formula) :=
  match f.body with
  | .app h [.var x] =>
    !x.isSet && ctx.sig.sortOK [] x.ty && stated ctx s (.app h [.var x]) &&
    ctx.sig.declarations.any fun d =>
      bare d.attrs "function" && Separation.opOK ctx.sig d ⟨h,[x.ty],s⟩
  | _ => false

def direct (ctx : Context) (s : KSort) :=
  ctx.sig.axioms.any (universal ctx s) || ctx.info.oneSorts.contains s || ctx.sig.axioms.any (constantBound ctx s) ||
    (s == item && (ctx.sig.declarations.any (emptyBound ctx) || ctx.sig.declarations.any (lookupBound ctx))) ||
    ctx.sig.declarations.any (localBound ctx s)

def projection (ctx : Context) (s t : KSort) (h : Head) :=
  profile ctx h [s] t && ctx.total h && ctx.injective h

def through (ctx : Context) (s t : KSort) (h : Head) :=
  projection ctx s t h && direct ctx t

/-- Two disjoint total images in Bool leave each image at most one
    element. One injective projection then bounds the source. -/
def boolean (ctx : Context) (s t : KSort) (h g : Head) :=
  domainName? ctx.sig t == some booleans.hook && ctx.sig.sortOK [] t &&
  projection ctx s t h && profile ctx g [s] t && ctx.total g && ctx.separated h g

def singleton (ctx : Context) (s : KSort) :=
  direct ctx s || ctx.sig.declarations.any fun d =>
    through ctx s d.result ⟨d.name,[]⟩ || through ctx s d.result (injection s d.result).head ||
    (domainName? ctx.sig d.result == some booleans.hook &&
      ctx.sig.declarations.any fun e => boolean ctx s d.result ⟨d.name,[]⟩ ⟨e.name,[]⟩)

def constantImage (ctx : Context) (s l : KSort) (h a : Head) (f : Formula) :=
  match f.body.instantiate (fun _ => s) with
  | .cmp .eq _ _ _ (.app _ [.var x]) =>
    elemVar l x && stated ctx s (.cmp .eq s s (.bin .conj s (.app a []) (.top s))
      (.app h [.var x]))
  | _ => false

def replaceable (ctx : Context) (a : Head) : Pat → Bool
  | p@(.app h [q@(.app _ [.dv _ _,v])]) =>
    match ctx.sig.result? p,ctx.sig.result? q with
    | some s,some l =>
      profile ctx h [l] s && ctx.total h && vertex ctx s (.app a []) &&
      vertex ctx item v && Unwritten.emptyMake ctx.sig ctx.inhabited q == some l &&
      (singleton ctx s || ctx.sig.axioms.any (constantImage ctx s l h a))
    | _,_ => false
  | _ => false

def rewrite (ctx : Context) (p : Pat) : Option Pat :=
  ctx.sig.declarations.findSome? fun d =>
    let a : Head := ⟨d.name,[]⟩
    if d.args.isEmpty && d.params.isEmpty && replaceable ctx a p then some (.app a []) else none

def under (ctx : Context) (p : Pat) : Option Pat :=
  match p with
    | .app h [q] => (rewrite ctx q).map fun r => .app h [r]
    | _ => none

def inside (ctx : Context) (p : Pat) := rewrite ctx p <|> under ctx p

end KoreLean.Rulings.Collapse
