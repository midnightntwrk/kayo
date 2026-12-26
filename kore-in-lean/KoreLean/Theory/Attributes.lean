import KoreLean.Theory.Presentation
import KoreLean.Theory.Algebra

namespace KoreLean

def Point.functionForm : Point :=
  ⟨"function-attribute-with-arguments", "kk:t811-function-attribute-arguments"⟩

def Point.total : Point :=
  ⟨"total-attribute-meaning", "kk:t464-total-attribute-alone"⟩

/-- t244 and t811. The ordinary spelling needs no choice. Only the
    by-name reading extends the law to arguments and sort parameters. -/
def FunctionAt (c : Choice) (d : SymbolDecl) : Prop :=
  bare d.attrs "function" = true ∨
    (c Point.functionForm.key = "by-name" ∧ hasAttr d.attrs "function" = true)

def isConstructor (sig : Signature) (f : Operation) : Prop :=
  ∃ d, Declared sig d f ∧ bare d.attrs "constructor" = true

def ConstructorAt (sig : Signature) (c : Choice) (f : Operation) : Prop :=
  ∃ d, Declared sig d f ∧ bare d.attrs "constructor" = true ∧ ¬ FunctionAt c d

theorem ConstructorAt.raw {sig c f} (h : ConstructorAt sig c f) : isConstructor sig f := by
  obtain ⟨d,decl,mark,_⟩ := h
  exact ⟨d,decl,mark⟩

def stableConstructor (d : SymbolDecl) :=
  bare d.attrs "constructor" && !hasAttr d.attrs "function"

theorem stableConstructor.sound {d : SymbolDecl} (h : stableConstructor d = true) (c : Choice) :
    bare d.attrs "constructor" = true ∧ ¬ FunctionAt c d := by
  obtain ⟨mark,no⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨mark,fun yes => ?_⟩
  have hit : hasAttr d.attrs "function" = true := by
    rcases yes with bareMark|⟨_,named⟩
    · exact List.any_eq_true.mpr ⟨_,List.contains_iff_mem.mp bareMark,by simp⟩
    · exact named
  simp [hit] at no

def isGenerator (sig : Signature) (c : Choice) (f : Operation) : Prop :=
  ConstructorAt sig c f ∨ ∃ a b, Below sig a b ∧ f = injection a b

def tokenBase (sig : Signature) (M : Model) (s : KSort) : Region M.Val :=
  fun z => ∃ d ∈ sig.sentences, ∃ decl : SortDecl, d = .sortDecl decl ∧ decl.hooked = true ∧
    (∃ ts, s = .app decl.name ts) ∧ ∃ text, M.token s text z

def plainRule (f : Formula) : Bool :=
  match f.body with
  | .bin .rewrites .. => !simplificationAttr f.attrs
  | _ => false

/-- A conservative sufficient condition for no equation, alias or algebraic cell
    to defeat a constructor comparison. Check the entire selected closure. -/
def unopposed (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .ax f => plainRule f && !hasAttr f.conventions "subsort"
      && !(hasAttr f.conventions "overload" || hasOverload f.conventions)
    | .aliasDecl .. => false
    | .symbol d => !lawForm d && !d.hooked && (!hasAttr d.attrs "sortInjection" &&
      (!bare d.attrs "constructor" || stableConstructor d))
    | _ => true

/-- A declaration at which t493's injectivity-unless-equated states the
    no confusion of the symbol with itself. -/
def injectiveSite (d : SymbolDecl) : Bool :=
  constructorTerm d && !lawForm d

def Point.injectiveFunction : Point :=
  ⟨"injective-function-symbol-meaning", "kk:t801-injective-function-symbol"⟩

def Point.rangeElement : Point :=
  ⟨"rangemap-element-injective", "kk:t469-rangemap-element-choice-writings"⟩

/-- t469 (3) reads the attribute at the range map element by its own point. -/
def rangeElement (d : SymbolDecl) : Bool :=
  (Builtin.hookStrings d.attrs).contains "RANGEMAP.elementRng"

/-- t801 (2). Determine ownership from the written declaration before
    testing the reading or any exception for a law cell. -/
def injectivePoint (d : SymbolDecl) : Point :=
  if bare d.attrs "function" && !bare d.attrs "anywhere" then
    if rangeElement d then Point.rangeElement else Point.injectiveFunction
  else Point.injectivity

def namesHead (name : String) (f : Formula) : Bool :=
  !f.body.every fun
    | .app h _ => h.name != name
    | _ => true

/-- t493 rule 5 (b). The attribute yields at an anywhere symbol only where
    one of its anywhere equations equates its terms. An axiom without the
    axiom attribute is a written sentence beside the fact. -/
def anywhereSite (sig : Signature) (d : SymbolDecl) : Bool :=
  bare d.attrs "anywhere" && !lawForm d &&
    sig.axioms.all fun f => !hasAttr f.attrs "anywhere" || !namesHead d.name f

def rigidAt (sig : Signature) (c : Choice) : Prop :=
  unopposed sig = true ∨ c Point.constructorMeaning.key = "no-confusion" ∨
  c Point.constructorMeaning.key = "constructors-for-sort"

def subPairs (f : Formula) : List (KSort × KSort) :=
  f.conventions.filterMap fun
    | .app ⟨"subsort", [a,b]⟩ [] => some (a,b)
    | _ => none

def subSorts : KSort → List KSort
  | s@(.var _) => [s]
  | s@(.app _ ts) => s :: ts.flatMap subSorts

mutual
def matchSort (params : List String) :
    KSort → KSort → List (String × KSort) → Option (List (String × KSort))
  | .var x, t, env =>
    if !params.contains x || !t.ground then none
    else match env.lookup x with
      | some prev => if prev == t then some env else none
      | none => some ((x, t) :: env)
  | .app n ps, .app m ts, env =>
    if n == m then matchSortList params ps ts env else none
  | _, _, _ => none

def matchSortList (params : List String) :
    List KSort → List KSort → List (String × KSort) → Option (List (String × KSort))
  | [], [], env => some env
  | p :: ps, t :: ts, env =>
    match matchSort params p t env with
    | some env' => matchSortList params ps ts env'
    | none => none
  | _, _, _ => none
end

/-- Ground subsort edges plus schema-instantiated ground edges reachable from
    ground sorts occurring in declarations and axioms (t100). -/
def subsortEdges (sig : Signature) : List (KSort × KSort) :=
  let raw := sig.axioms.flatMap fun f => (subPairs f).map (f.params, ·)
  let ground := raw.filterMap fun (_, a, b) => if a.ground && b.ground then some (a, b) else none
  let schemas := raw.filter fun (_, a, b) => !(a.ground && b.ground)
  if schemas.isEmpty then ground.eraseDups
  else
    let declSorts := sig.declarations.flatMap fun d => d.result :: d.args
    let nullary := sig.sentences.filterMap fun
      | .sortDecl d => if d.params.isEmpty then some (KSort.app d.name []) else none
      | _ => none
    let seed := (declSorts ++ nullary ++ ground.flatMap fun (a, b) => [a, b]).filter KSort.ground
    let pool0 := (seed.flatMap subSorts).eraseDups
    let applyEnv (env : List (String × KSort)) : SortEnv :=
      fun x => (env.lookup x).getD (.var x)
    let instantiate (pool : List KSort) (params : List String) (a b : KSort) :
        List (KSort × KSort) :=
      let tryEnv (env : List (String × KSort)) : Option (KSort × KSort) :=
        if env.all (fun (_, s) => sig.sortOK [] s) then
          let σ := applyEnv env
          let a' := a.subst σ
          let b' := b.subst σ
          if a'.ground && b'.ground then some (a', b') else none
        else none
      let fromB := pool.flatMap fun t =>
        match matchSort params b t [] with
        | none => []
        | some env =>
          match tryEnv env with
          | some e => [e]
          | none => pool.filterMap fun s => (matchSort params a s env).bind tryEnv
      let fromA := pool.flatMap fun s =>
        match matchSort params a s [] with
        | none => []
        | some env =>
          match tryEnv env with
          | some e => [e]
          | none => pool.filterMap fun t => (matchSort params b t env).bind tryEnv
      fromB ++ fromA
    let rec go (fuel : Nat) (pool : List KSort) (acc : List (KSort × KSort)) :
        List (KSort × KSort) :=
      match fuel with
      | 0 => acc.eraseDups
      | fuel + 1 =>
        let extra := schemas.flatMap fun (ps, a, b) => instantiate pool ps a b
        let acc' := (acc ++ extra).eraseDups
        let added := extra.flatMap fun (a, b) => [a, b]
        let pool' := (pool ++ added.flatMap subSorts).eraseDups
        if acc'.length == acc.length && pool'.length == pool.length then acc'
        else go fuel pool' acc'
    go 4 pool0 ground.eraseDups

/-- Each nonstationary scan adds a node. Stop as soon as the reverse
    reachability set stabilizes, even on densely connected signatures. -/
def saturate {α : Type} [BEq α] (scan : List α → List α) (seen : List α) :
    List (α × α) → List α
  | [] => seen
  | _ :: ticks =>
    let next := scan seen
    if next == seen then seen else saturate scan next ticks

def lower {α : Type} [BEq α] (edges : List (α × α)) (s : α) : List α :=
  saturate (fun seen => edges.foldl (fun (acc : List α) e =>
    if acc.contains e.2 && !acc.contains e.1 then e.1 :: acc else acc) seen) [s] edges

def Point.uncovered : Point :=
  ⟨"overload-uncovered-arguments", "kk:t407-overload-uncovered"⟩

namespace OverloadPolicy

/-- Follow both orientations to include siblings sharing a general
    production. Only ground, monomorphic constructor families qualify. -/
def family? (sig : Signature) (name : String) : Option (List SymbolDecl) := do
  let edges := (sig.axioms.flatMap overloadPairs).eraseDups
  let names := lower (edges ++ edges.map Prod.swap) name
  guard (names.length > 1)
  let ds ← names.mapM fun n => sig.symbols[n]?
  guard (ds.all fun d => d.params.isEmpty && !d.hooked && !hasLaw d &&
    !hasAttr d.attrs "function" && (constructorTerm d || bare d.attrs "anywhere"))
  return ds

def indexedFamily? (sig : Signature) (name : String) : Option (List SymbolDecl) := do
  let edges := sig.catalog.val.overloads
  let names := lower (edges ++ edges.map Prod.swap) name
  guard (names.length > 1)
  let ds ← names.mapM fun n => sig.symbols[n]?
  guard (ds.all fun d => d.params.isEmpty && !d.hooked && !hasLaw d &&
    !hasAttr d.attrs "function" && (constructorTerm d || bare d.attrs "anywhere"))
  return ds

@[csimp] theorem family_eq_indexed : @family? = @indexedFamily? := by
  funext sig n
  unfold indexedFamily?
  rw [sig.catalog.property]
  rfl

/-- At comparable sorts the meet is the smaller sort. At incomparable
    sorts use a unique greatest common lower bound, if there is one.
    Disjoint components impose no closure requirement on the family. -/
def coordinate? (edges : List (KSort × KSort)) (a b : KSort) :
    Option (Option KSort) := do
  let below := lower edges
  let common := (below a).filter (below b).contains
  if common.isEmpty then return none
  let [meet] := common.filter (fun m => common.all (below m).contains) | none
  return some meet

def pairClosed? (edges : List (KSort × KSort)) (ds : List SymbolDecl)
    (a b : SymbolDecl) : Option Bool := do
  guard (a.args.length == b.args.length)
  let coords ← (a.args.zip b.args).mapM fun (s,t) => coordinate? edges s t
  if coords.any Option.isNone then return true
  return ds.any fun d => d.args.map some == coords

/-- t407 picks by the argument profiles of the whole family. The second
    result identifies a unique least member. Only there can the interpreter
    apply the uncovered law without first inspecting the actual arguments. -/
def classify? (sig : Signature) (name : String) : Option (String × Bool) := do
  let ds ← family? sig name
  let d ← sig.symbols[name]?
  let edges := (sig.axioms.flatMap subPairs).eraseDups
  guard (edges.all fun e => e.1.ground && e.2.ground)
  let checks ← ds.mapM fun a => ds.mapM (pairClosed? edges ds a)
  let least := constructorTerm d && ds.all fun other =>
    other.name == name || (d.args != other.args && d.result == other.result &&
      (d.args.zip other.args).all fun (s,t) => (lower edges t).contains s &&
        (s == t || !(lower edges s).contains t))
  return (if checks.flatten.all id then "overload-equal" else "overload-equal-covered-only", least)

def resolve? (sig : Signature) (name reading : String) : Option String :=
  if reading == "meet-closed-family" then (classify? sig name).map Prod.fst else some reading

def leaf (sig : Signature) (name reading : String) : Bool :=
  match classify? sig name with
  | some (pick, true) =>
    reading == "overload-equal" || (reading == "meet-closed-family" && pick == "overload-equal")
  | _ => false

def edges (sig : Signature) : List (String × String) :=
  (sig.axioms.flatMap overloadPairs).eraseDups

/-- The family reads as distinct at uncovered arguments, its members share
    one result sort, and no member restricts itself. The member itself is a
    constructor term. Another member may be an anywhere production, as
    t407 (1) reads K's own family. -/
def distinct (sig : Signature) (name reading : String) : Bool :=
  match classify? sig name, family? sig name with
  | some (pick, _), some ds =>
    (reading == "overload-equal" || (reading == "meet-closed-family" && pick == "overload-equal")) &&
    ds.all (fun d => (d.name != name || constructorTerm d) &&
      ds.all fun o => o.result == d.result) &&
    (edges sig).all fun e => !(lower (edges sig) e.1).contains e.2
  | _, _ => false

/-- No overload axiom restricts the member, so each argument is uncovered. -/
def minimal (sig : Signature) (name reading : String) : Bool :=
  distinct sig name reading && (edges sig).all fun e => e.2 != name

/-- Two members of one family with no member below both and disjoint argument
    lower cones under ground subsort edges. A term of either is the term of a
    member below it at uncovered arguments. -/
def branches (sig : Signature) (a b : String) : Bool :=
  let rawSubs := sig.axioms.flatMap subPairs
  let subs := subsortEdges sig
  (lower (edges sig ++ (edges sig).map Prod.swap) a).contains b &&
    (lower (edges sig) a).all (fun n => !(lower (edges sig) b).contains n) &&
    rawSubs.all (fun e => e.1.ground && e.2.ground) &&
    match sig.symbols[a]?, sig.symbols[b]? with
    | some da, some db =>
      da.args.length == db.args.length &&
        (da.args.zip db.args).any fun (s, t) =>
          (lower subs s).all fun x => !(lower subs t).contains x
    | _, _ => false

end OverloadPolicy

def inheritedLaw (sig : Signature) (name : String) : Bool :=
  let es := OverloadPolicy.edges sig
  if es.isEmpty then false else
    let family := lower (es ++ es.map Prod.swap) name
    family.any fun n => n != name && (sig.symbols[n]?).any lawForm

def statesInjectivity (sig : Signature) (clean : Bool) (d : SymbolDecl) (reading : String) : Bool :=
  if reading == "injectivity-unless-equated" && inheritedLaw sig d.name then false
  else if injectivePoint d == Point.injectivity then
    reading == "injectivity-axiom" ||
      (reading == "injectivity-unless-equated" && (clean || injectiveSite d || anywhereSite sig d))
  else
    reading == "injective-word" || (reading == "injectivity-unless-equated" && !lawForm d)

/-- A least constructor in a family has no strictly narrower argument
    tuple in that family. The t407 law is local to these members. -/
def UncoveredConstructor (sig : Signature) (c : Choice) (f : Operation) : Prop :=
  c Point.overload.key = "overload-equal" ∧
    OverloadPolicy.leaf sig f.head.name (c Point.uncovered.key) = true

/-- t407 overload-equal at a member whose every argument is uncovered. -/
def UncoveredMember (sig : Signature) (c : Choice) (f : Operation) : Prop :=
  c Point.overload.key = "overload-equal" ∧
    OverloadPolicy.minimal sig f.head.name (c Point.uncovered.key) = true

/-- t407 overload-equal at any member. A covered argument gives the term
    of a more specific member, and the chain ends at uncovered arguments. -/
def FamilyMember (sig : Signature) (c : Choice) (f : Operation) : Prop :=
  c Point.overload.key = "overload-equal" ∧
    OverloadPolicy.distinct sig f.head.name (c Point.uncovered.key) = true

/-- t407 (5). The image of a strictly lower sort, at a sort other than K,
    where one symbol carries the injection mark (t841). -/
def StrictCast (sig : Signature) (f : Operation) : Prop :=
  uniqueInjection sig = true ∧
    ∃ a b, Below sig a b ∧ ¬ LeSort sig b a ∧ b ≠ .app "SortK" [] ∧ f = injection a b

def ApartSite (sig : Signature) (c : Choice) (f : Operation) : Prop :=
  ConstructorAt sig c f ∨ StrictCast sig f

/-- t401 [ruling.kore] (4). A production of the text's own with a symbol of
    its own: it is no function, injection, anywhere symbol, macro or alias,
    carries neither idem nor unit, and no overload attribute names it. -/
def castScope (edges : List (String × String)) (d : SymbolDecl) : Bool :=
  d.params.isEmpty && constructorTerm d && !hasAttr d.attrs "idem" && !hasAttr d.attrs "unit" &&
    !hasUnit d.attrs && !bare d.attrs "alias" &&
    edges.all fun e => e.1 != d.name && e.2 != d.name

/-- t401 (1). No term of a scoped production lies in the image of a
    strictly lower sort. The law reads no constructor mark and no reading. -/
def PlainCast (sig : Signature) (f g : Operation) : Prop :=
  (∃ d, Declared sig d f ∧ castScope (OverloadPolicy.edges sig) d = true) ∧ StrictCast sig g

def outsideFamily (edges : List (String × String)) (name : String) :=
  edges.all fun e => e.1 != name && e.2 != name

namespace Exec

def simpleVars? (ps : List Pat) : Option (List Var) := do
  let xs ← ps.mapM fun
    | .var x => if x.isSet then none else some x
    | _ => none
  guard (xs.eraseDups.length == xs.length)
  return xs

def writtenFunction? (p : Pat) : Option Head := do
  let .bind .ex _ x (.cmp .eq _ _ (.var y) (.app h args)) := p | none
  guard (x == y && !x.isSet && h.sorts.all KSort.ground)
  let xs ← simpleVars? args
  guard (!xs.contains x && xs.all fun v => v.ty.ground)
  return h

def writtenApart? (p : Pat) : Option (Head × Head) := do
  let .un .neg _ (.bin .conj _ (.app h xs) (.app g ys)) := p | none
  guard (h.sorts.all KSort.ground && g.sorts.all KSort.ground)
  let vs ← simpleVars? (xs ++ ys)
  guard (vs.all fun v => v.ty.ground)
  return (h, g)

end Exec

/-- t396 (4), a sufficient whole-closure test for no confusion under
    every reading. One-value witnesses and negative intersections assert
    no constructor equality. An unconditional equation defining a function
    has a non-constructor head on one side. Keep the term fragment small,
    and reject aliases, overloads, injections and implicit algebraic laws.
    This test supplies neither totality nor a no-junk assumption. -/
def uncontested (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .aliasDecl .. => false
    | .symbol d => !lawForm d && !hasAttr d.attrs "sortInjection" &&
      !hasAttr d.attrs "anywhere" && !hasAttr d.attrs "unit" &&
      (if hasAttr d.attrs "constructor" then stableConstructor d && constructorTerm d
       else bare d.attrs "function")
    | .ax f =>
      !hasAttr f.conventions "subsort" && !hasAttr f.conventions "overload" &&
      !hasOverload f.conventions &&
      (plainRule f || (Exec.writtenFunction? f.body).isSome || (Exec.writtenApart? f.body).isSome ||
        match f.body with
        | .bin .imp _ (.top _) (.cmp .eq _ _ (.app h xs) (.app _ ys)) =>
          (sig.symbols[h.name]?).any (fun d =>
            bare d.attrs "function" && !hasAttr d.attrs "constructor") &&
          (xs ++ ys).all fun p => p.every fun
            | .var .. | .app .. => true
            | _ => false
        | _ => false)
    | _ => true

def RigidConstructor (sig : Signature) (c : Choice) (f : Operation) : Prop :=
  unopposed sig = true ∨ ((rigidAt sig c ∨ uncontested sig = true) ∧ outsideFamily (OverloadPolicy.edges sig) f.head.name = true)

/-- No confusion is separate from existence, the upper bound on value
    count, no junk and finite generation. A default reading must be
    supplied by the interpretation. Missing input never selects it. -/
def NoConfusionAt (sig : Signature) (c : Choice) (f : Operation) : Prop :=
  RigidConstructor sig c f ∨ (c Point.constructorMeaning.key = "constructors-unless-equated" ∧
    OrdinaryConstructor sig f) ∨ UncoveredConstructor sig c f

/-- What t407 states of a member against a symbol outside the members
    below it: a constructor of t228's scope outside every family, a strictly
    lower image, or a member of its family on another branch. -/
def Beyond (sig : Signature) (c : Choice) (f g : Operation) : Prop :=
  (c Point.constructorMeaning.key = "constructors-unless-equated" ∧ OrdinaryConstructor sig g) ∨
  StrictCast sig g ∨ OverloadPolicy.branches sig f.head.name g.head.name = true

def SeparatedFrom (sig : Signature) (c : Choice) (f g : Operation) : Prop :=
  NoConfusionAt sig c f ∨ (FamilyMember sig c f ∧ Beyond sig c f g)

theorem Rulings.Algebra.of_clear {sig : Signature} {M : Model}
    (clear : unopposed sig = true) : Rulings.Algebra.Laws sig M := by
  apply Rulings.Algebra.absent
  intro d mem
  obtain ⟨sent,source,eq⟩ := List.mem_filterMap.mp mem
  cases sent with
  | symbol a =>
    have same : a = d := Option.some.inj eq
    subst a
    have ok := List.all_eq_true.mp clear _ source
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  | _ => contradiction

def Model.InjectiveOn (M : Model) (f : Operation) (ps qs : List Pat) :=
  ∀ (σ : SortEnv) (η ξ : Valuation M) xs ys, M.denoteArgs σ η ps xs → M.denoteArgs σ ξ qs ys →
    M.TypedArgs f.args xs → M.TypedArgs f.args ys → ∀ z, M.rel f.head xs z → M.rel f.head ys z → xs = ys

namespace Presentation

def plainSorts (sig : Signature) :=
  sig.sentences.all fun
    | .sortDecl d => !hookForm d.attrs && !d.hasDomainValues
    | .aliasDecl .. => false
    | _ => true

def active (sig : Signature) :=
  !unopposed sig && sig.axioms.any plainRule && plainSorts sig

def edges (sig : Signature) := (sig.axioms.flatMap subPairs).eraseDups

abbrev generator := stableConstructor

def proper (sig : Signature) :=
  let es := edges sig
  es.isEmpty || (uniqueInjection sig && es.all fun e =>
    e.1.ground && e.2.ground && !(lower es e.1).contains e.2 && e.2 != .app "SortK" [])

/-- A unit name with no operand of its sort cannot contract a constructor. -/
def inertUnit (sig : Signature) (d : SymbolDecl) :=
  (d.attrs.filterMap unitForm).all fun n =>
    sig.declarations.any fun e => e.name == n && e.params.isEmpty && e.args.isEmpty &&
      !d.args.contains e.result && (edges sig).isEmpty

def freeShape (sig : Signature) (d : SymbolDecl) :=
  d.params.isEmpty && !hookForm d.attrs &&
    !["comm","assoc","idem","anywhere","macro","macro-rec","alias'Kywd'","alias-rec",
      "sortInjection"].any (bare d.attrs) && inertUnit sig d &&
    (!(edges sig).any (fun e => e.2 == d.result) || castScope [] d)

/-- The only non-constructor member admitted here is an anywhere
    generalization in the first argument. Its covered calls preserve the
    second argument verbatim. The least member is uncovered everywhere. -/
def memberShape (sig : Signature) (small general : String) :=
  OverloadPolicy.leaf sig small "meet-closed-family" &&
  sig.declarations.any fun d => d.name == small && generator d && match d.args with
    | [a,t] => d.result == t && a != t && (edges sig) == [(a,t)] &&
      sig.declarations.any (fun g => g.name == general && bare g.attrs "anywhere" &&
        !bare g.attrs "constructor" && !hasAttr g.attrs "function" && !lawForm g &&
        !hookForm g.attrs && g.params.isEmpty && g.args == [t,t] && g.result == t) &&
      sig.axioms.all fun f => !hasOverload f.conventions || match f.body with
        | .top _ => true
        | .cmp .eq _ _ (.app h [.app cast [.var x],.var y]) (.app k [.var z,.var w]) =>
          h == ⟨general,[]⟩ && k == ⟨small,[]⟩ && cast == (injection a t).head &&
          x == z && y == w && !x.isSet && !y.isSet
        | _ => false
    | _ => false

/-- A malformed function mark can change whether a constructor counts
    as a generator under t811. Use only an unambiguous generator list. -/
def unambiguous (sig : Signature) :=
  sig.declarations.all fun d => !bare d.attrs "constructor" ||
    !hasAttr d.attrs "function" || bare d.attrs "function"

/-- t396 (14). A bare function mark excludes a family member from the
    generators even when that member also carries anywhere. -/
def functionFamilies (sig : Signature) :=
  let fn := fun n => sig.declarations.any fun d =>
    d.name == n && bare d.attrs "function" && !bare d.attrs "constructor"
  (OverloadPolicy.edges sig).all fun e => fn e.1 && fn e.2

/-- t100. With no subsort edges and no operand of the named sort, a
    unit contributes no equations. Other law forms still block this test. -/
def inertConstructor (sig : Signature) (d : SymbolDecl) :=
  hasUnit d.attrs && stableConstructor d && constructorTerm d && freeShape sig d &&
    !hasAttr d.attrs "overload" && !hasOverload d.attrs &&
    outsideFamily (OverloadPolicy.edges sig) d.name

def free (sig : Signature) :=
  unambiguous sig && proper sig && (sig.declarations.all fun d => !generator d || freeShape sig d) &&
    (functionFamilies sig || match OverloadPolicy.edges sig with
    | [] => true
    | [(p,g)] => memberShape sig p g
    | _ => false)

def policy (sig : Signature) (c : Choice) : Prop :=
  (OverloadPolicy.edges sig).isEmpty = true ∨
  (c Point.overload.key = "overload-equal" ∧ c Point.uncovered.key = "meet-closed-family")

/-- In a free presentation, least finite construction height increases
    strictly at constructors and does not decrease on inclusion. -/
structure Height (sig : Signature) (c : Choice) (M : Model) where
  rank : KSort → M.Val → Nat
  node : ∀ d ∈ sig.declarations, generator d = true → ∀ xs z,
    M.TypedArgs d.args xs → M.rel ⟨d.name,[]⟩ xs z →
    ∀ e ∈ d.args.zip xs, rank e.1 e.2 < rank d.result z
  cast : c Point.cycleInjection.key = "injection-inclusion" →
    ∀ a b, Below sig a b → ∀ x z, M.carrier a x → M.rel (injection a b).head [x] z →
      rank a x ≤ rank b z

def produces (sig : Signature) (op : Operation) :=
  ∃ d ∈ sig.declarations, generator d = true ∧ op = ⟨⟨d.name,[]⟩,d.args,d.result⟩

def covered (sig : Signature) (s : KSort) :=
  Anywhere.completeAt sig s && unambiguous sig && (edges sig).isEmpty && (OverloadPolicy.edges sig).isEmpty &&
  sig.declarations.all (fun d => !generator d || d.params.isEmpty) &&
  sig.declarations.any (fun d => generator d && d.result == s)

structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  height : c Point.constructorMeaning.key = "constructors-unless-equated" →
    c Point.finiteTerms.key = "generated" → free sig = true → policy sig c → Nonempty (Height sig c M)
  finite : c Point.constructorMeaning.key = "constructors-unless-equated" →
    c Point.finiteTerms.key = "generated" → ∀ s, covered sig s = true →
    Included (M.carrier s) (M.Generated (produces sig) (fun t _ => covered sig t ≠ true) s)
  /-- t818 for the identity congruence. Equal ground terms have a unique
      denotation, and applications from distinct classes are disjoint. -/
  trivialClass : c Point.anywhereApart.key = "congruence-apart" →
    ∀ d f, Declared sig d f → Anywhere.trivialClass sig d = true →
    ∀ ps qs, Anywhere.groundArgs sig f.head ps = true → Anywhere.groundArgs sig f.head qs = true →
    ∀ σ (η ξ : Valuation M) xs ys, M.denoteArgs σ η ps xs → M.denoteArgs σ ξ qs ys →
    M.TypedArgs f.args xs → M.TypedArgs f.args ys →
      (ps = qs → xs = ys) ∧ (∀ z, M.rel f.head xs z → M.rel f.head ys z →
        Pat.app f.head ps = Pat.app f.head qs)
  roots : c Point.anywhereApart.key = "congruence-apart" →
    ∀ a b : Operation, Anywhere.apart sig a.head.name b.head.name = true →
    sig.profile? a.head = some (a.args,a.result) → sig.profile? b.head = some (b.args,b.result) →
    a.result = b.result → M.Disjoint a b

def Holds (sig : Signature) (c : Choice) (M : Model) :=
  active sig = true → ∀ f, ConstructorAt sig c f → Laws sig c M

theorem of_clear {sig : Signature} {c : Choice} {M : Model}
    (clear : unopposed sig = true) : Holds sig c M := by
  simp [Holds,active,clear]

end Presentation

def InjectiveAt (sig : Signature) (c : Choice) (f : Operation) : Prop :=
  NoConfusionAt sig c f ∨ UncoveredMember sig c f ∨
    (c Point.constructorMeaning.key = "constructors-unless-equated" ∧
     ∃ d, Declared sig d f ∧ Presentation.inertConstructor sig d = true)

structure AttributeLaws (sig : Signature) (c : Choice) (M : Model) : Prop where
  presentation : Presentation.Holds sig c M
  algebraic : Rulings.Algebra.Laws sig M
  functionBoundAt : ∀ d f, Declared sig d f → FunctionAt c d → M.SingleValued f
  /-- t465 requires existence for a total function at every typed tuple.
      Under t464's at-least-one choice the same lower bound also holds
      without function. The other choice adds no law of its own. -/
  totalBound : ∀ d f, Declared sig d f → bare d.attrs "total" = true →
    (FunctionAt c d ∨ c Point.total.key = "at-least-one") → M.Total f
  ctorTotal : ∀ d f, Declared sig d f → constructorTerm d = true → M.Total f
  ctorCount : ∀ d f, Declared sig d f → constructorTerm d = true →
    c Point.cardinality.key = "one-value" → M.Functional f
  functional : ∀ d f, Declared sig d f → bare d.attrs "functional" = true →
    c Point.functional.key = "functional-axiom" → M.Functional f
  uniqueOutput : ∀ d f, Declared sig d f → bare d.attrs "injective" = true →
    c (injectivePoint d).key = "unique-output" → M.Functional f
  injective : ∀ d f, Declared sig d f → bare d.attrs "injective" = true →
    statesInjectivity sig (unopposed sig) d (c (injectivePoint d).key) = true → M.Injective f
  constructorTotal : rigidAt sig c → ∀ f, ConstructorAt sig c f → M.Total f
  monoAt : ∀ f, ConstructorAt sig c f → InjectiveAt sig c f → M.Injective f
  /-- The second symbol is a constructor or, against a family member
      (t407 (5)) or a scoped production (t401 (1)), the image of a strictly
      lower sort. -/
  apartAt : ∀ f g, (ConstructorAt sig c f ∨ PlainCast sig f g) → ApartSite sig c g →
    (SeparatedFrom sig c f g ∨ PlainCast sig f g) →
    ((StrictCast sig g ∧ FamilyMember sig c f) ∨ (ConstructorAt sig c g ∧ SeparatedFrom sig c g f) ∨
      PlainCast sig f g) →
    f.head.name ≠ g.head.name → f.result = g.result → M.Disjoint f g
  cover : ∀ f, ConstructorAt sig c f →
    (c Point.constructorMeaning.key = "constructors-for-sort" ∨
     (c Point.constructorMeaning.key = "constructors-unless-equated" ∧ unopposed sig = true)) →
    (unopposed sig = true ∨ Anywhere.completeAt sig f.result = true) →
    M.NoJunk f.result (isGenerator sig c) (tokenBase sig M f.result)
  finite : ∀ f, ConstructorAt sig c f →
    c Point.constructorMeaning.key = "constructors-for-sort" →
    c Point.finiteTerms.key = "generated" →
    (unopposed sig = true ∨ Anywhere.completeAt sig f.result = true) →
    Included (M.carrier f.result) (M.Generated (isGenerator sig c) (tokenBase sig M) f.result)

theorem Presentation.Laws.identity_injective {sig c M} (laws : Presentation.Laws sig c M)
    (mode : c Point.anywhereApart.key = "congruence-apart")
    {d f} (decl : Declared sig d f) (site : Anywhere.trivialClass sig d = true) :
    ∀ ps qs, Anywhere.groundArgs sig f.head ps = true → Anywhere.groundArgs sig f.head qs = true →
      M.InjectiveOn f ps qs := by
  intro ps qs lp rq σ η ξ xs ys lx ry tx ty z l r
  obtain ⟨one,reflect⟩ := laws.trivialClass mode d f decl site ps qs lp rq σ η ξ xs ys lx ry tx ty
  exact one (Pat.app.inj (reflect z l r)).2

theorem AttributeLaws.functionBound {sig : Signature} {c : Choice} {M : Model}
    (laws : AttributeLaws sig c M) (d : SymbolDecl) (f : Operation)
    (decl : Declared sig d f) (mark : bare d.attrs "function" = true) : M.SingleValued f :=
  laws.functionBoundAt d f decl (.inl mark)

/-- t465. The two marks suffice even in the absence of an equation
    or a functional attribute. Other sentences still apply. -/
theorem AttributeLaws.totalFunction {sig : Signature} {c : Choice} {M : Model}
    (laws : AttributeLaws sig c M) {d : SymbolDecl} {f : Operation}
    (decl : Declared sig d f) (fn : FunctionAt c d)
    (total : bare d.attrs "total" = true) : M.Functional f :=
  ⟨laws.totalBound d f decl total (.inl fn), laws.functionBoundAt d f decl fn⟩

/-- Retain the whole-signature API for clients with global evidence. -/
theorem AttributeLaws.constructorMono {sig : Signature} {c : Choice} {M : Model}
    (laws : AttributeLaws sig c M) (rigid : unopposed sig = true) (f : Operation)
    (ctor : ConstructorAt sig c f) : M.Injective f :=
  laws.monoAt f ctor (.inl (.inl (.inl rigid)))

theorem AttributeLaws.separation {sig : Signature} {c : Choice} {M : Model}
    (laws : AttributeLaws sig c M) (f g : Operation)
    (left : RigidConstructor sig c f) (right : RigidConstructor sig c g)
    (hf : ConstructorAt sig c f) (hg : ConstructorAt sig c g)
    (ne : f.head.name ≠ g.head.name) (same : f.result = g.result) : M.Disjoint f g :=
  laws.apartAt f g (.inl hf) (.inl hg) (.inl (.inl (.inl left)))
    (.inr (.inl ⟨hg, .inl (.inl right)⟩)) ne same

theorem castScope_term {edges : List (String × String)} {d : SymbolDecl}
    (scope : castScope edges d = true) : constructorTerm d = true := by
  simp only [castScope, Bool.and_eq_true] at scope
  exact scope.1.1.1.1.1.2

/-- Without a subsort edge the first symbol is a constructor. -/
theorem constructor_of_flat {sig : Signature} {c : Choice} {f g : Operation}
    (none : ∀ a b, ¬ Below sig a b) (site : ConstructorAt sig c f ∨ PlainCast sig f g) :
    isConstructor sig f := by
  rcases site with ctor | ⟨_, _, a, b, edge, _⟩
  · exact ctor.raw
  · exact False.elim (none a b edge)

/-- Without a subsort edge the second symbol is a constructor. -/
theorem ApartSite.constructor {sig : Signature} {c : Choice} {g : Operation}
    (none : ∀ a b, ¬ Below sig a b) (site : ApartSite sig c g) : isConstructor sig g := by
  rcases site with ctor | ⟨_, a, b, edge, _⟩
  · exact ctor.raw
  · exact False.elim (none a b edge)

theorem unopposed_apart {sig : Signature} {c : Choice} {M : Model}
    (laws : AttributeLaws sig c M) (clear : unopposed sig = true)
    {f g : Operation} (hf : ConstructorAt sig c f) (hg : ConstructorAt sig c g)
    (hn : f.head.name ≠ g.head.name) (hs : f.result = g.result) : M.Disjoint f g :=
  laws.separation f g (.inl clear) (.inl clear) hf hg hn hs

end KoreLean
