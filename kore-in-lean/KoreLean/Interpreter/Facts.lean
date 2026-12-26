import KoreLean.Rewriting
import KoreLean.Interpreter.Equations
import KoreLean.Interpreter.Reach
import KoreLean.Builtins
import KoreLean.Builtins.MInt.Width

namespace KoreLean.Exec

def writtenInjection? (p : Pat) : Option Head := do
  let .bin .imp _ (.bin .conj _ (.app a xs) (.app b ys)) (.app c zs) := p | none
  guard (a == b && b == c && a.sorts.all KSort.ground)
  let vs ← simpleVars? (xs ++ ys)
  guard (vs.all fun v => v.ty.ground)
  let expected := (xs.zip ys).map fun pair =>
    match pair.1 with
    | .var x => Pat.bin .conj x.ty pair.1 pair.2
    | _ => pair.1
  guard (zs == expected)
  return a

/-- Recognize a complete cover only if every disjunct is accounted for. -/
def cover? (bound : List Var) : Pat → Option (List Head)
  | .bot _ => some []
  | .bin .disj _ p q => do return (← cover? bound p) ++ (← cover? bound q)
  | .bind .ex _ x p => cover? (x :: bound) p
  | .app h ps => do
    guard (h.sorts.all KSort.ground)
    let vs ← simpleVars? ps
    guard (vs.all bound.contains)
    return [h]
  | _ => none

/-- `\equals{s, s}(X, Y)` of two distinct element variables of the ground
    sort `s`: that sort has at most one element. -/
def writtenOneSort? : Pat → Option KSort
  | .cmp .eq a t (.var x) (.var y) =>
    if !x.isSet && !y.isSet && x != y && x.ty == a && y.ty == a && t == a && a.ground then some a
    else none
  | _ => none

def writtenCover? (p : Pat) : Option (KSort × List Head) := do
  let s ← p.annotatedSort?
  guard s.ground
  let hs ← cover? [] p
  return (s, hs)

abbrev OverloadIndex := Std.HashMap String (List (String × Equation))

def overloadTarget (eqn : Equation) : Option String :=
  match eqn.rhs with
  | .app ⟨"inj", _⟩ [.app h _] => some h.name
  | .app h _ => some h.name
  | _ => none

def overloadStep (sig : Signature) (q : Priority.Consult) (m : OverloadIndex) (f : Formula) :
    OverloadIndex :=
  match overloadPairs f with
  | [(small, big)] =>
    let options := (Equation.candidate? q (.ax f)).toList ++ Equation.derived sig q f ++
      Equation.mirrored sig q f
    match options.find? fun eqn => eqn.head.name == big && overloadTarget eqn == some small with
    | some eqn => m.insert big ((small, eqn) :: m.getD big [])
    | none => m
  | _ => m

/-- Retain the equation as well as the order edge. Only the instantiated
    equality licenses changing the head of an actual term. -/
def buildOverloads (sig : Signature) (rs : Readings) (groups : EquationOrder.Families) :
    OverloadIndex :=
  let p := CellErratum.plan sig
  (sig.axioms.filter fun f => p.retained f && EquationOrder.direct rs groups f).foldl
    (overloadStep sig (selected rs)) {}

private def overloadIf (sig : Signature) (q : Priority.Consult) (keep : Formula → Bool)
    (m : OverloadIndex) (f : Formula) : OverloadIndex :=
  match overloadPairs f with
  | [(small, big)] =>
    if !keep f then m else
    let options := (Equation.candidate? q (.ax f)).toList ++ Equation.derived sig q f ++
      Equation.mirrored sig q f
    match options.find? fun eqn => eqn.head.name == big && overloadTarget eqn == some small with
    | some eqn => m.insert big ((small, eqn) :: m.getD big [])
    | none => m
  | _ => m

private theorem overloadIf_eq (sig : Signature) (q : Priority.Consult) (keep : Formula → Bool)
    (m : OverloadIndex) (f : Formula) :
    overloadIf sig q keep m f = if keep f then overloadStep sig q m f else m := by
  unfold overloadIf overloadStep
  split <;> cases keep f <;> rfl

private def buildOverloadsFast (sig : Signature) (rs : Readings) (groups : EquationOrder.Families) :
    OverloadIndex :=
  let p := CellErratum.plan sig
  sig.axioms.foldl (overloadIf sig (selected rs) fun f =>
    p.retained f && EquationOrder.direct rs groups f) {}

@[csimp] theorem buildOverloads_eq_fast : @buildOverloads = @buildOverloadsFast := by
  funext sig rs groups
  unfold buildOverloads buildOverloadsFast
  dsimp only
  generalize sig.axioms = fs
  generalize ({} : OverloadIndex) = m
  induction fs generalizing m with
  | nil => rfl
  | cons f fs ih =>
    rw [List.filter_cons, List.foldl_cons, overloadIf_eq]
    split <;> simp [ih]

def overloadIndex (sig : Signature) (rs : Readings) : OverloadIndex :=
  buildOverloads sig rs (EquationOrder.families sig)

/-- Each closed equality of application terms a usable sentence states. -/
def writtenTies (sig : Signature) (rs : Readings) (groups : EquationOrder.Families) :
    List (Pat × Pat) :=
  let p := CellErratum.plan sig
  (sig.axioms.filter fun f =>
    f.body.closed && p.retained f && EquationOrder.usable rs groups (.ax f)).flatMap fun f =>
      ((Equation.candidate? (selected rs) (.ax f)).toList ++ Equation.derived sig (selected rs) f ++
        Equation.mirrored sig (selected rs) f).filterMap Tie.sides?

/-- The written closed equalities as a rewriting system: every term of a
    class they generate is rewritten to one term of that class. -/
def tieRules (sig : Signature) (rs : Readings) (groups : EquationOrder.Families) :
    List (Pat × Pat) :=
  let raw := (writtenTies sig rs groups).eraseDups
  Tie.complete sig (2 * raw.length + 8) raw

namespace Equation

def retain (plan : CellErratum.Plan) : Sentence → Bool
  | .ax f => plan.retained f
  | _ => true

/-- Filter before preparation. Unit laws are ambient, so never compete
    in an ordered equation family. Keep overload dispatch separate. An
    anywhere equation is a sentence of the theory like any other. -/
def semanticIndex (sig : Signature) (rs : Readings) (groups : EquationOrder.Families) : Index :=
  let plan := CellErratum.plan sig
  let source := sig.sentences.filter (retain plan)
  let skip := source.foldl (fun (set : Std.HashSet String) s => match s with
    | .ax f =>
      if hasOverload f.conventions then
        (overloadPairs f).foldl (fun set pair => set.insert pair.2) set
      else set
    | _ => set) {}
  let units := (Units.laws sig).filter fun f => P1.patternOK sig f.params f.body
  let written := source.filter fun s => match s with
    | .ax f => !reversed sig f.body && !flipped sig f.body && !unheld sig f.body &&
      !hasOverload f.conventions
    | _ => true
  (units.map Sentence.ax ++ written.filterMap (EquationOrder.prepare? sig rs groups)).foldr
    (indexStep (selected rs) skip) (source.foldr (derivedStep sig rs groups skip) {})

end Equation

abbrev Declarations := Std.HashMap String SymbolDecl

def declarationIndex (sig : Signature) : Declarations :=
  sig.declarations.foldl (fun m d => m.insert d.name d) {}

def familyIndex (sig : Signature) : List (String × String) :=
  (sig.axioms.flatMap overloadPairs).eraseDups

def indexedFamilies (sig : Signature) := sig.catalog.val.overloads

@[csimp] theorem familyIndex_eq_indexed : @familyIndex = @indexedFamilies := by
  funext sig
  unfold indexedFamilies
  rw [sig.catalog.property]
  rfl

def constructorMark (rs : Readings) (d : SymbolDecl) : Bool :=
  stableConstructor d || (bare d.attrs "constructor" && !bare d.attrs "function" &&
    selected rs Point.functionForm == some "exact-pattern")

/-- Check both ends of every overload edge. The presence of an unrelated
    family, rewrite or equation does not disable an ordinary constructor. -/
def ordinary (rs : Readings) (decls : Declarations) (families : List (String × String)) (name : String) : Bool :=
  (decls[name]?).any (fun d => constructorMark rs d && !lawForm d) &&
    families.all (fun edge => edge.1 != name && edge.2 != name)

instance : Hashable KSort where
  hash := KSort.fold hash fun n hs => hs.foldl mixHash (hash n)

instance : Hashable Head where
  hash h := mixHash (hash h.name) (hash h.sorts)

/-- Store the finite table itself. Every lookup has the original test
    as a fallback, including symbols outside the indexed set. -/
structure Memo {α β : Type} [BEq α] [Hashable α] (f : α → β) where
  table : Std.HashMap α β
  valid : ∀ x, (table[x]?).getD (f x) = f x

namespace Memo
variable {α β : Type} [BEq α] [Hashable α] {f : α → β}

def get (m : Memo f) (x : α) : β :=
  match m.table[x]? with
  | some y => y
  | none => f x

theorem get_eq (m : Memo f) : m.get = f := by
  funext x
  have ok := m.valid x
  unfold get
  cases h : m.table[x]? <;> rw [h] at ok <;> exact ok

def build [LawfulBEq α] (xs : List α) (f : α → β) : Memo f where
  table := xs.foldr (fun a (m : Std.HashMap α β) => m.insert a (f a)) {}
  valid := by
    intro x
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.foldr_cons, Std.HashMap.getElem?_insert]
      by_cases eq : a == x
      · rw [ite_eq_left eq, eq_of_beq eq]; rfl
      · rw [ite_eq_right eq]; exact ih

end Memo

def closure (edges : List (KSort × KSort)) : Reach.ReachTable edges :=
  Reach.ReachTable.build edges

structure Facts where
  evalMode : EvalMode := .auto
  functions : Std.HashSet Head
  injections : Std.HashSet Head
  apart : Std.HashSet (Head × Head)
  covers : List (KSort × List Head)
  subsorts : List (KSort × KSort)
  belowTable : Reach.ReachTable subsorts := closure subsorts
  direct : Std.HashSet (KSort × KSort)
  groundEdges : Bool
  uniqueCast : Bool
  overloads : List (String × String)
  rigid : Bool
  uncontested : Bool
  clean : Bool
  plain : Std.HashMap String SymbolDecl
  equationTable : Thunk Equation.Index
  dispatch : Thunk (Std.HashMap String (Thunk Equation.Family)) := .mk fun _ => {}
  overloadTable : Thunk OverloadIndex
  unsettled : List KSort := []
  /-- A refutation is traced once without t401's scoped productions, to
      tell whether its route rests on them. -/
  scopedCasts : Bool := true
  oneSorts : List KSort := []
  tieTable : Thunk (List (Pat × Pat)) := .mk fun _ => []
  /-- Whether any sentence can bound a carrier to one element. Only a
      gate on the search for such a bound, never evidence of one. -/
  collapsible : Bool := false
  /-- Gate for finite construction with a single generator. -/
  checkGeneration : Bool := false
  /-- Whether any sentence is an equality with several sort parameters.
      Only a gate on reading two instances of one, never evidence. -/
  twinned : Bool := false
  deriving Inhabited

def Facts.equations (f : Facts) := f.equationTable.get
def Facts.coercions (f : Facts) := f.overloadTable.get
def Facts.ties (f : Facts) := f.tieTable.get

/-- Keep the erratum plan shared, including when a text has aliases. -/
def factBodies (sig : Signature) : List Pat :=
  let plan := CellErratum.plan sig
  (sig.axioms.filter plan.fact).map Formula.body

theorem factBodies_eq (sig : Signature) :
    factBodies sig = (sig.axioms.filter (factAxiom sig)).map Formula.body := rfl

/-- `\equals(X, c)` of an element variable and a closed pattern or a
    second variable. -/
def collapseForm : Pat → Bool
  | .cmp .eq _ _ (.var x) c => !x.isSet && (c.closed || c matches .var _)
  | .cmp .eq _ _ l (.app _ [.var x]) => !x.isSet && l.closed
  | .app _ ps => (simpleVars? ps).isSome
  | _ => false

def functionalFact? : Pat → Option Head
  | .bin .disj _ a b => if a == b then writtenFunction? a else none
  | .bin .conj _ a b => writtenFunction? a <|> writtenFunction? b
  | .bin .imp _ (.top _) b => writtenFunction? b
  | p => writtenFunction? p

def facts (sig : Signature) (readings : Readings) : Facts :=
  let axioms := sig.axioms
  let groups := Thunk.mk fun _ => EquationOrder.families sig
  let bodies := factBodies sig
  let clean := unopposed sig
  let mode := selected readings Point.constructorMeaning
  let edges := (axioms.flatMap subPairs).eraseDups
  let equations := Thunk.mk fun _ => Equation.semanticIndex sig readings groups.get
  let covers := bodies.filterMap writtenCover?
  { functions := .ofList (bodies.filterMap functionalFact?)
    injections := .ofList (bodies.filterMap writtenInjection?)
    apart := .ofList (bodies.filterMap writtenApart?)
    covers := covers
    checkGeneration := (sig.declarations.any (fun d => bare d.attrs "constructor" && hasAttr d.attrs "function") ||
      ((sig.sentences.any (fun
        | .symbol d => hasUnit d.attrs
        | .ax f => match f.body with | .app _ [] => asserted f | _ => false
        | _ => false)) && (!covers.isEmpty || !equations.get.isEmpty)))
    oneSorts := bodies.filterMap writtenOneSort?
    collapsible := axioms.any (fun f => collapseForm f.body) ||
      (bodies.any fun p => (writtenOneSort? p).isSome || (writtenCover? p).any fun c =>
        match c.2 with
        | [] => false
        | h :: hs => hs.all (· == h) && sig.profile? h == some ([], c.1))
    twinned := axioms.any fun f => f.params.length ≥ 2 && f.body matches .cmp .eq ..
    tieTable := .mk fun _ => tieRules sig readings groups.get
    subsorts := edges
    direct := .ofList edges
    groundEdges := edges.all fun e => e.1.ground && e.2.ground
    uniqueCast := uniqueInjection sig
    overloads := familyIndex sig
    uncontested := uncontested sig
    rigid := clean || mode == some "no-confusion" || mode == some "constructors-for-sort"
    clean := clean
    equationTable := equations
    dispatch := .mk fun _ => equations.get.map fun _ es => .mk fun _ => Equation.family es
    overloadTable := .mk fun _ => buildOverloads sig readings groups.get
    plain := declarationIndex sig }

structure Context where
  sig : Signature
  readings : Readings
  host : Builtin.Host
  info : Facts

namespace Arrange

mutual
  /-- A sort variable before an application, then by name, then the
      arguments left to right, then their number. -/
  def sortOrder : KSort → KSort → Ordering
    | .var a, .var b => compare a b
    | .var _, .app .. => .lt
    | .app .., .var _ => .gt
    | .app a xs, .app b ys => (compare a b).then (sortsOrder xs ys)

  def sortsOrder : List KSort → List KSort → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys => (sortOrder x y).then (sortsOrder xs ys)
end

def headsOrder : List Head → List Head → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    (compare x.name y.name).then ((sortsOrder x.sorts y.sorts).then (headsOrder xs ys))

end Arrange

namespace Context

def make (x : Request) (host : Builtin.Host) : Context :=
  let sig := x.signature
  ⟨sig, x.readings, host, { facts sig x.readings with evalMode := x.evalMode, unsettled := Builtin.MInt.unsettled x }⟩

def wordWidth? (ctx : Context) : KSort → Option Nat :=
  Builtin.MInt.agreedWidth? ctx.info.unsettled ctx.sig ctx.readings

def marked (ctx : Context) (h : Head) (attr : String) : Bool :=
  match ctx.info.plain[h.name]? with
  | some d => bare d.attrs attr
  | none => false

/-- An unspecified t811 choice permits only the common bare spelling. -/
def functionMark (rs : Readings) (d : SymbolDecl) : Bool :=
  bare d.attrs "function" || (selected rs Point.functionForm == some "by-name" &&
    hasAttr d.attrs "function")

def constructorHead (ctx : Context) (h : Head) :=
  (ctx.info.plain[h.name]?).any (constructorMark ctx.readings)

def isFunction (ctx : Context) (h : Head) : Bool :=
  (ctx.info.plain[h.name]?).any (functionMark ctx.readings)

/-- Require both bounds on the very same declaration. -/
def paired (ctx : Context) (h : Head) : Bool :=
  (ctx.info.plain[h.name]?).any fun d => bare d.attrs "total" && functionMark ctx.readings d

def descendants (ctx : Context) := lower ctx.info.subsorts

def isDescendant (ctx : Context) (t s : KSort) : Bool := (ctx.descendants t).contains s

def indexedIsDescendant (ctx : Context) (t s : KSort) : Bool := ctx.info.belowTable.contains t s

@[csimp] theorem isDescendant_eq_indexed : @isDescendant = @indexedIsDescendant := by
  funext ctx t s
  exact (ctx.info.belowTable.contains_eq_lower t s).symm

def strictlyBelow (ctx : Context) (s t : KSort) : Bool :=
  ctx.info.groundEdges && (ctx.info.direct.contains (s,t) ||
    (s != t && ctx.isDescendant t s))

/-- A ground subsort edge fixes both the arity and the head instance.
    An unrelated symbol with the same name supplies no evidence. -/
def directInjection (ctx : Context) : Head → Bool
  | ⟨"inj", [s,t]⟩ =>
    ctx.strictlyBelow s t &&
    ctx.sig.profile? (injection s t).head == some ([s],t) && ctx.info.uniqueCast
  | _ => false

/-- A triangle can transfer one-value evidence along a path. Only
    profile-checked legs with a written one-value sentence enter the path. -/
def functionalEdges (ctx : Context) : List (KSort × KSort) :=
  ctx.info.subsorts.filter fun (a,b) =>
    let h := (injection a b).head
    a != b && ctx.info.functions.contains h &&
      ctx.sig.profile? h == some ([a],b) && h.sorts.all (ctx.sig.sortOK [])

def composite (ctx : Context) : Head → Bool
  | ⟨"inj", [a,c]⟩ => ctx.info.groundEdges && ctx.info.uniqueCast && a != c &&
      ctx.sig.profile? (injection a c).head == some ([a],c) &&
      (lower ctx.functionalEdges c).contains a
  | _ => false

def uniqueOutput (ctx : Context) (h : Head) : Bool :=
  (ctx.info.plain[h.name]?).any fun d => bare d.attrs "injective" &&
    selected ctx.readings (injectivePoint d) == some "unique-output"

def otherFunctional (ctx : Context) (h : Head) : Bool :=
  ctx.info.functions.contains h || ctx.composite h ||
    (ctx.marked h "functional" && selected ctx.readings Point.functional == some "functional-axiom") ||
    ctx.uniqueOutput h ||
    (selected ctx.readings Point.cardinality == some "one-value" &&
      (ctx.info.plain[h.name]?).any constructorTerm)

def functional (ctx : Context) (h : Head) : Bool :=
  ctx.paired h || ctx.otherFunctional h

/-- t465 establishes totality directly on a paired declaration.
    t464 only supplies an existence test. A written or independent
    constructor law still applies if the total attribute states nothing. -/
def total (ctx : Context) (h : Head) : Bool :=
  (ctx.paired h || ctx.otherFunctional h) || (ctx.info.plain[h.name]?).any constructorTerm ||
    (ctx.info.rigid && ctx.constructorHead h) ||
    (selected ctx.readings Point.total == some "at-least-one" && ctx.marked h "total")

def defaultConstructor (ctx : Context) (h : Head) : Bool :=
  selected ctx.readings Point.constructorMeaning == some "constructors-unless-equated" &&
    ordinary ctx.readings ctx.info.plain ctx.info.overloads h.name

/-- Uncovered arguments are automatic only at the least family member.
    Never separate a general production from its own restrictions. -/
def freeConstructor (ctx : Context) (h : Head) : Bool :=
  ctx.defaultConstructor h ||
    (ctx.info.overloads.any (fun e => e.1 == h.name) &&
      ctx.constructorHead h &&
      selected ctx.readings Point.overload == some "overload-equal" &&
      (selected ctx.readings Point.uncovered).any (OverloadPolicy.leaf ctx.sig h.name))

/-- t407 at any member of a family read as distinct. The equality cache
    reads the same head tests, so none of them may use a prepared index. -/
def familyMember (ctx : Context) (h : Head) : Bool :=
  ctx.info.overloads.any (fun e => e.1 == h.name || e.2 == h.name) &&
    ctx.constructorHead h && selected ctx.readings Point.overload == some "overload-equal" &&
    (selected ctx.readings Point.uncovered).any (OverloadPolicy.distinct ctx.sig h.name)

def coveredOnly (ctx : Context) (h : Head) : Bool :=
  ctx.info.overloads.any (fun e => e.1 == h.name || e.2 == h.name) &&
    (selected ctx.readings Point.uncovered).any fun reading =>
      OverloadPolicy.resolve? ctx.sig h.name reading == some "overload-equal-covered-only"

def uncoveredMember (ctx : Context) (h : Head) : Bool :=
  ctx.info.overloads.any (fun e => e.1 == h.name) &&
    ctx.constructorHead h && selected ctx.readings Point.overload == some "overload-equal" &&
    (selected ctx.readings Point.uncovered).any (OverloadPolicy.minimal ctx.sig h.name)

/-- t764. The constructor is identified by its declared profile. A name
    like arr alone has no bearing on decomposition of a match. -/
def arrayIdentity : Point := ⟨"array-value-identity", "kk:t764-array-sort"⟩

def arrayConstructor (ctx : Context) (h : Head) : Bool :=
  h.sorts.isEmpty && (ctx.sig.symbols[h.name]?).any fun d =>
    d.params.isEmpty && d.result == .app "SortArray" [] && bare d.attrs "constructor" &&
      match d.args with
      | [l,n,k] => k == .app "SortKItem" [] &&
        Builtin.domainName? ctx.sig l == some "LIST.List" &&
        Builtin.domainName? ctx.sig n == some "INT.Int"
      | _ => false

/-- The declaration of the head satisfies the test. -/
def declaredWith (ctx : Context) (h : Head) (test : SymbolDecl → Bool) : Bool :=
  (ctx.info.plain[h.name]?).any test

def injectiveMark (ctx : Context) (h : Head) : Bool :=
  ctx.declaredWith h fun d => bare d.attrs "injective" &&
    (selected ctx.readings (injectivePoint d)).any (statesInjectivity ctx.sig ctx.info.clean d)

def rigidMono (ctx : Context) (h : Head) :=
  (ctx.info.rigid || ctx.info.uncontested) && ctx.constructorHead h && outsideFamily ctx.info.overloads h.name

def identityMono (ctx : Context) (h : Head) :=
  ctx.marked h "anywhere" && selected ctx.readings Point.anywhereApart == some "congruence-apart" &&
  Presentation.active ctx.sig && ctx.sig.declarations.any (fun d => stableConstructor d && d.params.isEmpty) &&
  ctx.declaredWith h (Anywhere.trivialClass ctx.sig)

def injectiveEvidence (ctx : Context) (h : Head) : Bool :=
  ctx.directInjection h || ctx.info.injections.contains h || ctx.rigidMono h ||
    ctx.freeConstructor h || ctx.injectiveMark h || ctx.uncoveredMember h ||
    (selected ctx.readings Point.constructorMeaning == some "constructors-unless-equated" &&
      ctx.declaredWith h (Presentation.inertConstructor ctx.sig))

def injectiveOn (ctx : Context) (h : Head) (ps qs : List Pat) :=
  ctx.injectiveEvidence h || (ctx.identityMono h && Anywhere.groundArgs ctx.sig h ps &&
    Anywhere.groundArgs ctx.sig h qs)

/-- A general match requires injectivity at *every* pair. At rest only
    comparisons with evidence of a distinguishing observation can proceed. -/
def unrestricted (ctx : Context) (h : Head) : Bool :=
  selected ctx.readings arrayIdentity == some "representations" || !ctx.arrayConstructor h

/-- Injections are never array constructors. Short-circuit before
    scanning the request's readings on ordinary key comparisons. -/
def unrestrictedFast (ctx : Context) (h : Head) : Bool :=
  !ctx.arrayConstructor h || selected ctx.readings arrayIdentity == some "representations"

@[csimp] theorem unrestricted_eq_fast : @unrestricted = @unrestrictedFast := by
  funext ctx h
  exact Bool.or_comm _ _

def injective (ctx : Context) (h : Head) : Bool :=
  ctx.injectiveEvidence h && ctx.unrestricted h

/-- A proposed overload meet must itself be reachable below every applicable
    head, and every common lower bound must reach it. Reject ambiguous cycles. -/
def overloadMeet? (ctx : Context) (heads : List String) : Option String := do
  let first :: rest := heads | none
  let below := lower ctx.info.overloads
  let common := (below first).filter fun n => rest.all fun h => (below h).contains n
  let [meet] := common.filter (fun n => common.all (below n).contains) | none
  guard (heads.contains meet)
  return meet

def commonLower (ctx : Context) (a b : KSort) : Option (List KSort) := do
  guard ctx.info.groundEdges
  return (ctx.info.belowTable.list a).filter (ctx.isDescendant b)

/-- Injection laws govern the unary operation from the first head sort
    to the second. A matching symbol name alone does not fix that profile.
    With several marked symbols the convention is unstated (t841 (4)). -/
def injectionApart (ctx : Context) (a b : Head) : Bool :=
  match a, b with
  | ⟨"inj", [s,t]⟩, ⟨"inj", [u,v]⟩ =>
    ctx.info.uniqueCast && t == v && s != t && u != t &&
      ctx.sig.profile? a == some ([s], t) && ctx.sig.profile? b == some ([u], v) &&
      ctx.isDescendant t s && ctx.isDescendant t u &&
      ctx.commonLower s u == some []
  | _, _ => false

def castConstructor (ctx : Context) (a b : Head) : Bool :=
  match a with
  | ⟨"inj", [s,t]⟩ =>
    ctx.directInjection a && ctx.defaultConstructor b &&
      (ctx.info.plain[b.name]?).any constructorTerm &&
      !ctx.isDescendant s t
  | _ => false

/-- t407 (5). No term of a family member lies in a strictly lower image. -/
def castMember (ctx : Context) (a b : Head) : Bool :=
  match a with
  | ⟨"inj", [s,t]⟩ =>
    ctx.directInjection a && ctx.familyMember b &&
      t != .app "SortK" [] && !ctx.isDescendant s t
  | _ => false

/-- t401 (1). No term of a scoped production lies in a strictly lower image. -/
def castScoped (ctx : Context) (a b : Head) : Bool :=
  match a with
  | ⟨"inj", [s,t]⟩ =>
    ctx.directInjection a && ctx.info.scopedCasts &&
      t != .app "SortK" [] && !ctx.isDescendant s t &&
      ctx.declaredWith b (castScope ctx.info.overloads)
  | _ => false

/-- A family member against a constructor outside every family, or
    against a member of its family on another branch. -/
def memberApart (ctx : Context) (a b : Head) : Bool :=
  ctx.familyMember a && (ctx.defaultConstructor b ||
    (ctx.familyMember b && OverloadPolicy.branches ctx.sig a.name b.name &&
      OverloadPolicy.branches ctx.sig b.name a.name))

def outsideRoot (ctx : Context) (a b : Head) :=
  ctx.marked a "anywhere" && ctx.constructorHead b &&
    selected ctx.readings Point.anywhereApart == some "congruence-apart" &&
    Presentation.active ctx.sig && Anywhere.apart ctx.sig a.name b.name

def separated (ctx : Context) (a b : Head) : Bool :=
  if ctx.info.apart.contains (a,b) || ctx.info.apart.contains (b,a) then true
  else if ctx.castConstructor a b || ctx.castConstructor b a then true
  else if ctx.injectionApart a b then true
  else a.name != b.name &&
    ((ctx.rigidMono a && ctx.rigidMono b) ||
      (ctx.freeConstructor a && ctx.freeConstructor b) ||
      ctx.memberApart a b || ctx.memberApart b a || ctx.castMember a b || ctx.castMember b a ||
      ctx.castScoped a b || ctx.castScoped b a || ctx.outsideRoot a b || ctx.outsideRoot b a)

/-- Finite enumeration is possible for a written no-junk cover of nullary heads. -/
def enumerate? (ctx : Context) (s : KSort) : Option (List Pat) := do
  let candidates := ctx.info.covers.filter fun (t, hs) =>
    t == s && hs.all fun h => ctx.sig.profile? h == some ([], s)
  let best ← (candidates.mergeSort fun a b =>
    ((compare a.2.length b.2.length).then (Arrange.headsOrder a.2 b.2)) != .gt).head?
  return best.2.map (fun h => .app h [])

/-- A written cover naming one nullary head, possibly repeated. -/
def onlyValue? (ctx : Context) (s : KSort) : Option Pat := do
  let ps ← ctx.enumerate? s
  let c ← ps.head?
  guard (ps.all (· == c))
  return c

/-- A universal negative equality rules out any guard equating an
    element variable to this unary application at a singleton argument. -/
def denies (sig : Signature) (s : KSort) (h : Head) (p : Pat) (f : Formula) : Bool :=
  match f.params, f.body with
  | [], .un .neg t (.cmp .eq a r (.var u) (.app g [.var v])) =>
    decide (s = t ∧ s = a ∧ s = r ∧ h = g ∧ u ≠ v ∧ u.isSet = false ∧ v.isSet = false ∧
      u.ty = s ∧ sig.result? p = some v.ty) && factAxiom sig f
  | _, _ => false

def refutedGuard (ctx : Context) (single : Pat → Bool) (lhs : Pat) : Bool :=
  match lhs with
  | .bin .conj _ _ (.cmp .eq a _ (.var x) (.app h [p])) =>
    decide (x.isSet = false ∧ x.ty = a ∧ ctx.sig.sortOK [] a = true ∧
      p.every (P1.nodeOK ctx.sig []) = true ∧ single p = true) &&
    ctx.sig.axioms.any (denies ctx.sig a h p)
  | _ => false

end Context
end KoreLean.Exec
