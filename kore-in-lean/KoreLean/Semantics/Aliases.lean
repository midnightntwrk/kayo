import KoreLean.BoundaryAliases
import KoreLean.Obligations

namespace KoreLean.Alias

/-! t419/t480. Recognize a chain of aliases forwarding their formals, in
    either order, into a rewrite. Arguments are resolved first, and all
    resolved actuals are closed constants. Thus simultaneous substitution
    cannot capture a variable, duplicate a term, or remove a written
    literal from the width census. A rule-bearing application outside
    this fragment stops the request with a ticket. -/

def constant : Pat → Bool
  | .app _ [] => true
  | _ => false

def forwards (xs : List Pat) : Pat → Bool
  | .bin .rewrites _ p q | .app _ [p,q] => xs == [p,q] || xs == [q,p]
  | .var x => xs == [.var x]
  | _ => false

def elementFormals (xs : List Pat) : Bool :=
  xs.all fun
    | .var x => !x.isSet
    | _ => false

/-- A symbol interpretation is a union over the members of each
    argument. A rewrite is not such a union in its source, so no model
    defines a rewrite alias at a set formal assigned the empty set. -/
def hasConnective (rhs : Pat) : Bool :=
  !rhs.every fun
    | .top .. | .bot .. | .un .. | .bin .. | .bind .. | .test .. | .cmp .. => false
    | _ => true

mutual
  def forcesEmpty (x : Var) : Pat → Bool
    | .var y => y == x
    | .bot _ => true
    | .app _ ps => forcesEmptyArgs x ps
    | .bin .conj _ p q | .cmp .mem _ _ p q => forcesEmpty x p || forcesEmpty x q
    | .bin .disj _ p q => forcesEmpty x p && forcesEmpty x q
    | .un .next _ p | .test .ceil _ _ p => forcesEmpty x p
    | _ => false

  def forcesEmptyArgs (x : Var) : List Pat → Bool
    | [] => false
    | p :: ps => forcesEmpty x p || forcesEmptyArgs x ps
end

/-- Count uses on a single branch of a union. Two dependent inputs
    to the same application or intersection need not preserve unions. -/
def multiplicity (x : Var) : Pat → Nat := Pat.fold fun p ns =>
  match p with
  | .var y => if y == x then 1 else 0
  | .bin .disj .. => ns.foldl max 0
  | .app .. | .bin .conj .. | .cmp .mem .. | .un .next .. | .test .ceil .. => ns.sum
  | _ => if ns.sum == 0 then 0 else 2

def additive (xs : List Pat) (rhs : Pat) : Bool :=
  xs.all fun
    | .var x => forcesEmpty x rhs && multiplicity x rhs ≤ 1
    | _ => false

def apply? (h : Head) (args : List Pat) : Sentence → Option Pat
  | .aliasDecl d (.app g xs) rhs => do
    guard (d.name == h.name && d.params.length == h.sorts.length &&
      g == ⟨d.name,d.params.map KSort.var⟩ && xs.length == args.length &&
      forwards xs rhs && (elementFormals xs || additive xs rhs) && args.all constant && h.sorts.all KSort.ground)
    let σ := KSort.inst d.params h.sorts
    return rhs.subst σ (fun v => (xs.zip args).lookup (.var v))
  | _ => none

def all (f : Pat → Option Pat) : List Pat → Option (List Pat)
  | [] => some []
  | p :: ps => do
    let q ← f p
    let qs ← all f ps
    return q :: qs

/-- None reports exhausted fuel. A result is a normal form: no supported
    declaration applies at its head. -/
def expand (ss : List Sentence) : Nat → Pat → Option Pat
  | 0, _ => none
  | n+1, .app h args => do
    let resolved ← all (expand ss n) args
    match ss.findSome? (apply? h resolved) with
    | some q => expand ss n q
    | none => some (.app h resolved)
  | _+1, p => some p

def depth : Pat → Nat := Pat.fold fun _ ds => ds.foldl max 0 + 1

def resolve (ss : List Sentence) (fuel : Nat) (p : Pat) : Option Pat :=
  expand ss (fuel + depth p + 1) p

def initial (ss : List Sentence) (fuel : Nat) (p : Pat) : Pat :=
  match resolve ss fuel p with
  | some q => if constant q then q else p
  | none => p

def writesRewrite (p : Pat) : Bool :=
  !p.every fun
    | .bin .rewrites .. => false
    | _ => true

def aliases (ss : List Sentence) : List String :=
  ss.filterMap fun
    | .aliasDecl d .. => some d.name
    | _ => none

def acyclic (ss : List Sentence) : Bool :=
  let ds := P1.aliasDependencies ss
  (P1.survivors ds ds.length).isEmpty

def hot (ss : List Sentence) : List String :=
  P1.aliasClosure ss (fun _ => writesRewrite) (aliases ss).length

def diagonal : List Pat → Pat → Bool
  | [.var a,.var b], body@(.bind .ex t v _) => decide (Boundary.diagonalBody a b v t body)
  | _, _ => false

def sentencePatterns : Sentence → List Pat
  | .imports _ attrs => attrs
  | .sortDecl d => d.attrs
  | .symbol d => d.attrs
  | .aliasDecl d lhs rhs => lhs :: rhs :: d.attrs
  | .ax f | .claim f => f.body :: f.attrs

def elementUse (name : String) : Pat → Bool
  | .app h args => h.name != name || (args.length == 2 && elementFormals args)
  | _ => true

def diagonalPatterns (x : Request) : List Pat :=
  x.start :: x.definition.attrs ++ x.definition.modules.flatMap fun m =>
    m.attrs ++ m.sentences.flatMap sentencePatterns

def diagonalUses (ss : List Sentence) (x : Request) (name : String) : Bool :=
  (diagonalPatterns x).all (·.every (elementUse name)) &&
    ss.all fun
      | sent@(.aliasDecl d ..) => d.name == name ||
          (sentencePatterns sent).all fun p => !(P1.references p).contains name
      | _ => true

def pointwise (ss : List Sentence) (x : Request) (name : String) (xs : List Pat) (rhs : Pat) : Bool :=
  (additive xs rhs && !hasConnective rhs) ||
    (elementFormals xs && diagonal xs rhs && diagonalUses ss x name)

def mentions (names : List String) (p : Pat) : Bool :=
  !names.isEmpty && (P1.references p).any names.contains

def macros (ss : List Sentence) (x : Request) (rules : List String) : List String :=
  P1.aliasClosure ss (fun lhs rhs => match lhs with
    | .app h xs => !writesRewrite rhs && !mentions rules rhs && !pointwise ss x h.name xs rhs
    | _ => false) (aliases ss).length

def declarationOK (ss : List Sentence) (x : Request) (rules removed : List String) : Sentence → Bool
  | .aliasDecl d (.app _ xs) rhs =>
    !mentions removed rhs &&
      (if writesRewrite rhs || mentions rules rhs then elementFormals xs && forwards xs rhs
       else pointwise ss x d.name xs rhs)
  | .aliasDecl .. => false
  | _ => true

def isolated (rules : List String) : Sentence → Bool
  | .ax ⟨_,.app _ args,_⟩ => !(args.any (mentions rules))
  | .ax f | .claim f => !mentions rules f.body
  | _ => true

def contained (x : Request) : Bool :=
  let ss := x.definition.modules.flatMap KModule.sentences
  let rules := hot ss
  let removedNames := macros ss x rules
  ss.all (declarationOK ss x rules removedNames) && ss.all (isolated rules) && !mentions rules x.start

def bears (ss : List Sentence) : Sentence → Bool
  | .ax ⟨_,p@(.app h _),_⟩ =>
    (aliases ss).contains h.name &&
      (writesRewrite p || mentions (hot ss) p)
  | .ax ⟨_,.bin .rewrites _ l r,attrs⟩ =>
    !simplificationAttr attrs && (mentions (aliases ss) l || mentions (aliases ss) r)
  | _ => false

/-- Resolve inner aliases before substituting an actual. A discarded
    argument must not hide an unresolved alias or a written literal. -/
def valueArgument (names : List String) : Pat → Bool := Pat.every fun
  | .var _ => true
  | .app h _ => !names.contains h.name
  | _ => false

def valueNode (ss : List Sentence) (p : Pat) (cs : List Pat) : Pat :=
  let rebuilt := p.withChildren cs
  match rebuilt with
  | .app h args =>
    (ss.findSome? fun
      | .aliasDecl d lhs rhs =>
        if d.name == h.name && !writesRewrite rhs &&
            args.all (valueArgument (aliases ss)) then
          Boundary.instantiateAlias? d lhs rhs h args
        else none
      | _ => none).getD rebuilt
  | _ => rebuilt

def valueStep (ss : List Sentence) : Pat → Pat := Pat.fold (valueNode ss)

def values (ss : List Sentence) : Nat → Pat → Option Pat
  | 0, p => if mentions (aliases ss) p then none else some p
  | n+1, p =>
    if mentions (aliases ss) p then values ss n (valueStep ss p) else some p

def rule? (ss : List Sentence) (fuel : Nat) : Sentence → Option Sentence
  | s@(.ax ⟨ps,p,attrs⟩) =>
    if bears ss s then
      let result := if writesRewrite p then values ss fuel p else resolve ss fuel p
      match result with
      | some q@(.bin .rewrites ..) =>
        if mentions (aliases ss) q then none else some (.ax ⟨ps,q,attrs⟩)
      | _ => none
    else none
  | _ => none

def startBears (ss : List Sentence) (p : Pat) : Bool :=
  (P1.references p).any (hot ss).contains

def preserve (x : Request) : List Pat :=
  if x.writtenCensus.isEmpty then x.start :: x.signature.writtenBodies
  else x.writtenCensus

def removable (ss : List Sentence) (x : Request) (rules removedNames : List String) : Sentence → Bool
  | s@(.aliasDecl _ (.app _ _) rhs) =>
    !writesRewrite rhs && !mentions rules rhs && !declarationOK ss x rules removedNames s
  | _ => false

/-- Check the written nesting before an unused argument can disappear. -/
def protectedRules (x : Request) : Bool :=
  let ss := x.definition.modules.flatMap KModule.sentences
  let rules := hot ss
  let removedNames := macros ss x rules
  acyclic ss && ss.all (fun s => declarationOK ss x rules removedNames s || removable ss x rules removedNames s) &&
    ss.all (isolated rules) && !mentions rules x.start

/-- Direct element-variable calls on a written rewrite side use the
    usual freshening of a vacuous existential. Nested macro calls still
    undergo the strict capture check. -/
private def directSide (table : Boundary.AliasTable) (p : Pat) : Option Pat := do
  let .app h [.var a] := p | return p
  let some (d,lhs@(.app _ [.var x]),rhs@(.bind .ex _ v (.var y))) := table.lookup h.name | return p
  if !a.isSet && !x.isSet && x == y && !v.sameName x then
    Boundary.instantiateAlias? d lhs rhs h [.var a]
  else return p

private def expandAxiom (kept : List Sentence) (table : Boundary.AliasTable) (p : Pat) : Option Pat := do
  let .bin .rewrites t l r := p | Boundary.expandMacros? table p
  let fuel := (aliases kept).length
  Boundary.expandMacros? table (.bin .rewrites t (← directSide table l) (← directSide table r))
    (fun arg => (values kept fuel arg).isSome)

def expandSentence (kept : List Sentence) (table : Boundary.AliasTable) : Sentence → Option Sentence
  | .ax f => return .ax {f with body := ← expandAxiom kept table f.body}
  | .claim f => return .claim {f with body := ← Boundary.expandMacros? table f.body}
  | .aliasDecl d lhs rhs => return .aliasDecl d lhs (← Boundary.expandMacros? table rhs)
  | s => some s

def macroTable (removed : List Sentence) : Boundary.AliasTable :=
  removed.filterMap fun
    | .aliasDecl d lhs rhs => some (d.name,d,lhs,rhs)
    | _ => none

def eliminate? (x : Request) : Option Request := do
  let [m] := x.definition.modules | return x
  let ss := m.sentences
  let rules := hot ss
  let removedNames := macros ss x rules
  let (removed,kept) := ss.partition (removable ss x rules removedNames)
  if removed.isEmpty then return x
  guard (P1.refusal x).isNone
  let table := macroTable removed
  let names := table.map Prod.fst
  let start ← Boundary.expandMacros? table x.start
  let sentences ← kept.mapM (expandSentence kept table)
  guard (!((start :: x.definition.attrs ++ m.attrs).any (mentions names)) &&
    sentences.all fun s => !(sentencePatterns s).any (mentions names))
  return {x with
    start, writtenCensus := preserve x
    definition := {x.definition with modules := [{m with sentences}]}}

def candidate (x : Request) (m : KModule) (n : Nat) : Request :=
  let ss := m.sentences
  let m' := {m with sentences := ss.map fun s => (rule? ss n s).getD s}
  {x with
    definition := {x.definition with modules := [m']}
    start := initial ss n x.start
    writtenCensus := preserve x}

def expandRules? (x : Request) : Option Request :=
  match x.definition.modules with
  | [m] =>
    let ss := m.sentences
    let n := (aliases ss).length
    if ss.any (fun s => bears ss s && (rule? ss n s).isNone) then none
    else if !ss.any (fun s => (rule? ss n s).isSome) then
      if startBears ss x.start then none else some x
    else
      let y := candidate x m n
      if startBears ss y.start then none else some y
  | _ =>
    let ss := x.signature.sentences
    if ss.any (bears ss) || startBears ss x.start then none else some x

/-- t691 singleton folds have no application, and t217 simplifications
    are outside the theory. Discharge a reflexive declaration used only
    in these surface positions before reading the theory. Check the full
    graph first: every declaration that reaches a cycle must itself be
    one of these isolated reflexive declarations. -/
def active (singletons : Unit → Option (List String)) (x : Request) : Request := Id.run do
  let [m] := x.definition.modules | return x
  let ds := P1.aliasDependencies m.sentences
  let names := P1.survivors ds ds.length
  if names.isEmpty then return x
  if m.sentences.any (fun
      | .aliasDecl d lhs rhs => names.contains d.name && lhs != rhs
      | _ => false) then return x
  let some single := singletons () | return x
  let inactive := m.sentences.flatMap fun
    | .ax f => if simplificationAttr f.attrs then P1.references f.body else []
    | _ => []
  if !names.all (fun n => single.contains n || inactive.contains n) then return x
  let sentences := m.sentences.filter fun
    | .aliasDecl d .. => !names.contains d.name
    | .ax f => !(simplificationAttr f.attrs && mentions names f.body)
    | _ => true
  if (x.start :: x.definition.attrs ++ m.attrs ++ sentences.flatMap sentencePatterns).any
      (mentions names) then return x
  let y := {x with
    writtenCensus := preserve x
    definition := {x.definition with modules := [{m with sentences}]}}
  return if (P1.refusal y).isNone then y else x

end KoreLean.Alias

namespace KoreLean.Alias

/-- The environment of a written definition includes the names erased by
singleton associative notation. Only the syntax front end needs the spelling. -/
structure Written where
  request : Request
  singletons : Unit → Option (List String)

/-- Inline non-pointwise macros before collecting rule sentences.
The arguments of calls that introduce a rule are resolved before substitution.
Only surviving declarations contribute pointwise model laws. -/
def ruleImage (x : Request) : Request :=
  match x.definition.modules with
  | [m] =>
    let n := (aliases m.sentences).length
    if m.sentences.any (fun s => (rule? m.sentences n s).isSome) then candidate x m n else x
  | _ => x

def Written.meaning (w : Written) : Option Request :=
  (eliminate? (active w.singletons w.request)).map ruleImage

def Written.Realizes (w : Written) (std : Standard) (f : Frame) : Prop :=
  ∃ y, w.meaning = some y ∧ f.std = std ∧ f.sig = y.signature ∧
    ExtendsReadings f.choice y.readings ∧ f.Lawful

def Written.transition (w : Written) (std : Standard) (f : Frame)
    (s : KSort) (a b : f.M.Val) : Prop := w.Realizes std f ∧ f.Transition s a b

def Written.hasModel (w : Written) (std : Standard) : Prop :=
  ∃ f, w.Realizes std f

def Written.finals (w : Written) (std : Standard) (fs : List Pat) : Prop :=
  ∀ f, w.Realizes std f → ∀ y, w.meaning = some y →
    ∀ s, f.sig.result? y.start = some s →
    ∀ ρ : Valuation f.M, ρ.Sorted f.sig KSort.var →
      SameRegion (f.M.unionOf ρ fs) (f.Fin s (f.M.denotes ρ y.start))

variable {w : Written} {y : Request} {std : Standard}

theorem frames (h : w.meaning = some y) (f : Frame) :
    w.Realizes std f ↔ f.Realizes std y := by
  simp [Written.Realizes, h, Frame.Realizes]

theorem transitions (h : w.meaning = some y) (f : Frame) (s : KSort) (a b : f.M.Val) :
    w.transition std f s a b ↔ f.Realizes std y ∧ f.Transition s a b :=
  and_congr_left' (frames h f)

theorem models (h : w.meaning = some y) : w.hasModel std ↔ P3 std y := by
  constructor
  · rintro ⟨f,ok⟩
    obtain ⟨stdEq,sigEq,ext,law⟩ := (frames h f).mp ok
    cases f
    subst_vars
    exact ⟨_,_,_,ext,law⟩
  · rintro ⟨M,c,u,ext,law⟩
    exact ⟨⟨std,y.signature,c,M,u⟩, (frames h _).mpr ⟨rfl,rfl,ext,law⟩⟩

theorem finals (h : w.meaning = some y) (fs : List Pat) : w.finals std fs ↔ P2 std y fs := by
  constructor
  · intro direct f hf s ty
    exact direct f ((frames h f).mpr hf) y h s (by rw [hf.2.1]; exact ty)
  · intro expanded f hf z hz s ty
    cases Option.some.inj (hz.symm.trans h)
    have model := (frames h _).mp hf
    exact expanded f model s (by rw [← model.2.1]; exact ty)

end KoreLean.Alias
