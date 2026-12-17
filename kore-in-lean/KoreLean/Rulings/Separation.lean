import KoreLean.Rulings.OneElement

namespace KoreLean.Rulings.Separation
open Exec Exec.Refute

def ordinary (sig : Signature) (d : SymbolDecl) :=
  d.params.isEmpty && constructorTerm d && !hasUnit d.attrs &&
    !bare d.attrs "alias" && !bare d.attrs "idem" &&
    !(sig.axioms.flatMap overloadPairs).any fun e => e.1 == d.name || e.2 == d.name

def eligible228 (sig : Signature) (d : SymbolDecl) :=
  ordinary sig d && !lawForm d

def unary (d : SymbolDecl) (a s : KSort) : Operation := ⟨⟨d.name,[]⟩,[a],s⟩

def twoMembers (sig : Signature) (p g : SymbolDecl) :=
  (sig.axioms.flatMap overloadPairs).eraseDups == [(p.name,g.name)] &&
    bare p.attrs "constructor" && bare g.attrs "constructor" && constructorTerm g

def heads (name : String) : Pat → Bool
  | .app h _ => h.name == name
  | _ => false

/-- Members of different arities have no signature below both. Members
    of one arity are closed where their meet is a member's signature. -/
def meetClosed (sig : Signature) (ds : List SymbolDecl) : Bool :=
  let edges := (sig.axioms.flatMap subPairs).eraseDups
  edges.all (fun e => e.1.ground && e.2.ground) && ds.all fun a => ds.all fun b =>
    a.args.length != b.args.length || OverloadPolicy.pairClosed? edges ds a b == some true

/-- The symbol heads neither side of a written equation. -/
def unequated (sig : Signature) (name : String) : Bool :=
  sig.axioms.all fun f => f.body.every fun
    | .cmp .eq _ _ (.var _) _ => true
    | .cmp .eq _ _ a b => !heads name a && !heads name b
    | _ => true

/-- A family whose overload attribute no equation carries covers no
    argument of a member, and the member heads no written equation. -/
def looseMember (sig : Signature) (name reading : String) : Bool :=
  (sig.axioms.any fun f => hasOverload f.conventions) &&
    (sig.axioms.all fun f => !hasOverload f.conventions || match f.body with
      | .top _ => true
      | _ => false) && unequated sig name &&
    match OverloadPolicy.family? sig name with
    | some ds =>
      (reading == "overload-equal" || (reading == "meet-closed-family" && meetClosed sig ds)) &&
        ds.all fun d => ds.all fun o => o.result == d.result
    | none => false

/-- t401 at ordinary productions, t407 at a least family member.
    Both separate the entire image from a strictly lower sort's image. -/
structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  apart : uniqueInjection sig = true → ∀ a s, Below sig a s → ¬ LeSort sig s a → s ≠ .app "SortK" [] →
    ∀ d f, Declared sig d f → f.result = s →
    (ordinary sig d = true ∨ (bare d.attrs "constructor" = true ∧ UncoveredConstructor sig c f)) →
    M.Disjoint (injection a s) f
  /-- For a two-member unary family, a shared result requires the
      general argument to be covered by the specific member (t407). -/
  covered : ∀ a s, Below sig a s → ∀ p g, twoMembers sig p g = true →
    Declared sig p (unary p a s) → Declared sig g (unary g s s) →
    UncoveredConstructor sig c (unary p a s) → ∀ i j z, M.carrier a i → M.carrier s j →
    M.rel (unary p a s).head [i] z → M.rel (unary g s s).head [j] z →
    ∃ k, M.carrier a k ∧ M.Cast a s k j
  /-- t407 at an anywhere member no overload equation covers: its terms
      share no element with a constructor outside every family. -/
  loose : ∀ d f e g, Declared sig d f → Declared sig e g → bare d.attrs "anywhere" = true →
    c Point.overload.key = "overload-equal" →
    looseMember sig d.name (c Point.uncovered.key) = true →
    c Point.constructorMeaning.key = "constructors-unless-equated" →
    eligible228 sig e = true → bare e.attrs "constructor" = true → unequated sig e.name = true →
    f.result = g.result → M.Disjoint f g

def edge (ctx : Context) (a s : KSort) :=
  uniqueInjection ctx.sig && ctx.strictlyBelow a s && !(lower ctx.info.subsorts a).contains s &&
    s != .app "SortK" [] && ctx.sig.profile? (injection a s).head == some ([a],s)

def leaf (ctx : Context) (d : SymbolDecl) :=
  bare d.attrs "constructor" &&
    selected ctx.readings Point.overload == some "overload-equal" &&
    (selected ctx.readings Point.uncovered).any (OverloadPolicy.leaf ctx.sig d.name)

def looseAt (ctx : Context) (d : SymbolDecl) :=
  bare d.attrs "anywhere" && selected ctx.readings Point.overload == some "overload-equal" &&
    selected ctx.readings Point.constructorMeaning == some "constructors-unless-equated" &&
    (selected ctx.readings Point.uncovered).any (looseMember ctx.sig d.name)

def onto (ctx : Context) (a s : KSort) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bin .disj _ (.bind .ex _ v _) _ =>
      elemVar a v && stated ctx s (.bin .disj s
        (.bind .ex s v (.app (injection a s).head [.var v])) (.bot s))
    | _ => false

def namesCast (ctx : Context) (a s : KSort) (p : Pat) :=
  (constants ctx.sig).any fun z =>
    let cast := Pat.app (injection a s).head [z]
    vertex ctx s cast && ctx.normalize p == ctx.normalize cast

def ordinaryClash (ctx : Context) (a s : KSort) (d : SymbolDecl) :=
  let p := Pat.app ⟨d.name,[]⟩ []
  ordinary ctx.sig d && opOK ctx.sig d ⟨⟨d.name,[]⟩,[],s⟩ && vertex ctx s p &&
    (onto ctx a s || namesCast ctx a s p)

def whole (s : KSort) : Pat → Bool
  | .top t | .un .neg t (.bot _) => t == s
  | .bind .ex _ v (.var w) => v == w && elemVar s v
  | _ => false

def universal (ctx : Context) (s : KSort) :=
  (ctx.sig.axioms.any fun f => match f.body.instantiate (fun _ => s) with
    | .cmp .eq _ _ p q =>
      whole s q && checkedAt ctx s p && ctx.atMostOne p && stated ctx s (.cmp .eq s s p q)
    | _ => false) || OneElement.collapses ctx s

def samples (ctx : Context) (s t : KSort) (a b : Pat) : List Instance :=
  ctx.sig.axioms.flatMap fun f => [s,t].eraseDups.flatMap fun sort => Id.run do
    let p := f.body.instantiate fun _ => sort
    let .cmp _ ty _ _ _ := p | return []
    if ty != t then return []
    let vars := p.freeVars.eraseDups
    if vars.length > 2 then return []
    let pool := fun u => [a,b].filter fun q => ctx.sig.result? q == some u
    let choices := vars.flatMap fun v => (pool v.ty).map fun q => [(v,q)]
    return ([] :: choices ++ assignments pool vars).map fun env => ⟨f,sort,env,none⟩

def grounded (ctx : Context) (i : Instance) :=
  (ctx.sig.axioms.any fun f => decide (f = i.law)) && i.valid ctx

/-- A written equation can identify a binary application with a cast even
    when the symbol itself has no one-value or existence declaration. -/
def binaryClash (ctx : Context) (a s : KSort) (d : SymbolDecl) :=
  ordinary ctx.sig d && opOK ctx.sig d ⟨⟨d.name,[]⟩,[s,s],s⟩ &&
    (constants ctx.sig).any fun z =>
      let r := Pat.app (injection a s).head [z]
      vertex ctx a z && vertex ctx s r &&
        (samples ctx a s z r).any fun i => match i.pattern with
        | .cmp .eq _ _ (.app g [x,y]) rhs =>
          g == ⟨d.name,[]⟩ && rhs == r && checkedAt ctx s x && checkedAt ctx s y && grounded ctx i
        | _ => false

def side (s : KSort) (a p : Pat) := p == a || p == .bin .conj s a (.top s)

def sameSide (ctx : Context) (s : KSort) (a p : Pat) (i : Instance) :=
  (match i.pattern with
  | .cmp .eq t _ l r => t == s && l == p && side s a r
  | _ => false) && grounded ctx i

def joined (ctx : Context) (s : KSort) (a b : Pat) (is : List Instance) :=
  is.any fun i => match i.pattern with
    | .cmp _ t _ l r => t == s && ((side s a l && side s b r && grounded ctx i) ||
        (sameSide ctx s a l i && is.any (sameSide ctx s b l)))
    | _ => false

def meet (ctx : Context) (s t : KSort) (a b x y : Pat) :=
  vertex ctx t x && vertex ctx t y && (universal ctx t ||
    joined ctx t x y (samples ctx s t a b ++ samples ctx t t x y))

def via (ctx : Context) (s : KSort) (a b : Pat) (g : Head) (t : KSort) :=
  ctx.sig.profile? g == some ([s],t) && g.sorts.all (ctx.sig.sortOK []) &&
    ctx.injective g && meet ctx s t a b (.app g [a]) (.app g [b])

def through (ctx : Context) (s : KSort) (a b : Pat) (entry : Entry) :=
  ctx.sig.declarations.any fun d =>
    let f := d.operation (List.replicate d.params.length s)
    let written := ctx.info.injections.contains f.head
    let cause := if written || ctx.directInjection f.head then Entry.writtenFacts
      else if ctx.injectiveMark f.head then Entry.injectivity d else .constructorAlone
    entry == cause && f.args == [s] && via ctx s a b f.head f.result

def clash (ctx : Context) (a s : KSort) (d : SymbolDecl) (z : Pat) (entry : Entry) :=
  let p := Pat.app ⟨d.name,[]⟩ [z]
  let r := Pat.app (injection a s).head [z]
  opOK ctx.sig d ⟨⟨d.name,[]⟩,[a],s⟩ && leaf ctx d && vertex ctx a z &&
    vertex ctx s p && vertex ctx s r &&
    ((entry == .writtenFacts && meet ctx s s p r p r) || through ctx s p r entry)

def outside (ctx : Context) (a s : KSort) (p : SymbolDecl) :=
  leaf ctx p && opOK ctx.sig p (unary p a s) && ctx.sig.declarations.any fun g =>
    twoMembers ctx.sig p g && opOK ctx.sig g (unary g s s) &&
    ctx.info.subsorts.any fun (t,_) =>
      t != s && ctx.strictlyBelow t s && ctx.commonLower a t == some [] &&
      (constants ctx.sig).any fun x => vertex ctx a x &&
        (constants ctx.sig).any fun y =>
          let cast := Pat.app (injection t s).head [y]
          vertex ctx t y && vertex ctx s cast &&
            meet ctx a s x cast (.app (unary p a s).head [x]) (.app (unary g s s).head [cast])

/-- A written complement between two one-value terms leaves the sort
    their two elements. -/
def halves (ctx : Context) (s : KSort) :=
  ctx.sig.axioms.any fun f => match f.body.instantiate (fun _ => s) with
    | .cmp .eq _ _ h (.un .neg _ c) =>
      value ctx s h && value ctx s c && stated ctx s (.cmp .eq s s h (.un .neg s c))
    | _ => false

/-- Two apart terms of the least member fill a two-element sort, so a
    cast's element is one of theirs. -/
def filled (ctx : Context) (a s : KSort) (d : SymbolDecl) :=
  leaf ctx d && opOK ctx.sig d (unary d a s) && halves ctx s &&
    (constants ctx.sig).any fun x => (constants ctx.sig).any fun y => (constants ctx.sig).any fun z =>
      vertex ctx a x && vertex ctx a y && vertex ctx a z &&
        vertex ctx s (.app (unary d a s).head [x]) && vertex ctx s (.app (unary d a s).head [y]) &&
        vertex ctx s (.app (injection a s).head [z]) &&
        Conflict.disjoint ctx (.app (unary d a s).head [x]) (.app (unary d a s).head [y])

def candidates (ctx : Context) (test : KSort → KSort → SymbolDecl → Bool) :=
  ctx.info.subsorts.any fun (a,s) => edge ctx a s && ctx.sig.declarations.any (test a s)

def citations (ctx : Context) : Option (List Entry) := do
  guard (!ctx.info.subsorts.isEmpty && ctx.sig.declarations.length ≤ 48 && ctx.sig.axioms.length ≤ 64)
  if candidates ctx (fun a s d => ordinaryClash ctx a s d || binaryClash ctx a s d) then
    return [.castApart,.writtenFacts]
  guard (!ctx.info.overloads.isEmpty)
  if candidates ctx (outside ctx) then return [.castApart,.overloadUncovered,.writtenFacts]
  let entry ← [Entry.writtenFacts,.injectiveAlone,.injectiveFunction,.rangeElement,.constructorAlone].find? fun entry =>
    candidates ctx fun a s d => (constants ctx.sig).any fun z => clash ctx a s d z entry
  return [.overloadUncovered,entry]

def packed (ctx : Context) :=
  !ctx.info.subsorts.isEmpty && ctx.sig.declarations.length ≤ 48 && ctx.sig.axioms.length ≤ 64 &&
    !ctx.info.overloads.isEmpty && candidates ctx (filled ctx)

def packedCitations (host : Builtin.Host) (x : Request) : Option (List Entry) :=
  if packed (Context.make x host) then
    some (Entry.overloadUncovered :: OneElement.resting host x packed ++ [Entry.writtenFacts]).eraseDups
  else none

end KoreLean.Rulings.Separation
