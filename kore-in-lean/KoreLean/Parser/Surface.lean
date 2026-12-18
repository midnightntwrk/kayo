import KoreLean.Parser.Literals
import KoreLean.Parser.PartialSort

namespace KoreLean.Parser

/-- An unsupported reading is a local diagnostic. It does not name an
    issued ticket or assert that the source is invalid. -/
inductive SurfaceResult where
  | accepted (request : Request)
  | refused (entry : String)
  | unsupported (reason : String)
  deriving Repr

namespace Surface

def readDefinition (text : String) := definitionWith (readPatWith retain) text
def readStart (text : String) := parseAll (readPatWith retain) text

/-- Raw string matching could mistake the contents of a literal or
    comment for sugar. Test the token names after lexical analysis. -/
def isAssoc : Token → Bool
  | .word s => s == "\\left-assoc" || s == "\\right-assoc"
  | _ => false

structure Views (α : Type) where
  written : α
  normalized : Except String α

/-- Analyze one lexed stream. In the common case there is just one parse
    and both views share its tree. Keep a normalization error as data so
    e.g. an empty chain cannot mask an undeclared head or a duplicate. -/
def views {α : Type} (normal retained : Nat → P α) (text : String) : Except String (Views α) := do
  let ts ← lex text
  if ts.any isAssoc then
    return ⟨← parseTokens retained ts, parseTokens normal ts⟩
  let v ← parseTokens normal ts
  return ⟨v, .ok v⟩

def definitionViews := views (definitionBody readPat) (definitionBody (readPatWith retain))
def startViews := views readPat (readPatWith retain)

structure Chain where
  head : Head
  operands : List Pat

def chain? : Pat → Option Chain
  | .app ⟨"\\left-assoc", []⟩ [.app h ps]
  | .app ⟨"\\right-assoc", []⟩ [.app h ps] => some ⟨h, ps⟩
  | _ => none

def chains : Pat → List Chain :=
  Pat.fold fun p children => (chain? p).toList ++ children.flatten

/-- A binary symbol or alias. Lookup precedes the operand check, since
    t691(1f) only declares an empty chain invalid at such a head. -/
def binary (sig : Signature) (c : Chain) : Bool :=
  match sig.symbols[c.head.name]? with
  | some d => d.args.length == 2
  | none => false

def hasFold (sig : Signature) (c : Chain) : Bool :=
  !c.operands.isEmpty || !binary sig c

/-- Conditions 1a, 2 and 3 concern the written instance. In particular
    this never compares a sole operand's sort to either formal argument. -/
def instanceOK (sig : Signature) (params : List String) (c : Chain) : Bool :=
  (sig.profile? c.head).isSome && c.head.sorts.all (sig.sortOK params)

/-- Names in scopes of imports and declarations are checked in the same
    pass as names of operands. Only a reserved wrapper gets an exemption.
    Its child, the actual application, is visited by "every". -/
def namesOK (sig : Signature) : Pat → Bool :=
  Pat.every fun p =>
    match p with
    | .app h _ => (chain? p).isSome || P1.namesOK sig (.app h [])
    | _ => p.localSorts.all fun s => P1.namesOK sig (.top s)

structure Use where
  sig : Signature
  params : List String
  chain : Chain

/-- Build the index once for a module which actually uses sugar.
    Empty modules and modules without sugar need no extra index. -/
def scopeUses (d : Definition) (root : String) (xs : List (List String × Chain)) : List Use :=
  match xs with
  | [] => []
  | _ :: _ =>
    let sig := Signature.ofModule d root
    xs.map fun pair => ⟨sig, pair.1, pair.2⟩

/-- A formula is checked in its defining module, even if the requested
    root imports no part of that module. Attribute vocabularies are separate. -/
def uses (d : Definition) : List Use :=
  d.modules.flatMap fun m =>
    scopeUses d m.name (m.sentences.flatMap fun s =>
      (P1.patterns s).flatMap fun p =>
        (chains p).map fun c => (s.params, c))

/-- t414(5) on the retained tree in the presence of an unsupported
    chain. Check all independent application and alias faults, including
    those elsewhere in the definition, before declaring the case silent. -/
def definitionChecks (d : Definition) (written : List Use) : List P1.Check :=
  let scopes := d.modules.map fun m => (Signature.ofModule d m.name, m.sentences)
  let across := fun (p : Signature → Sentence → Bool) =>
    scopes.all fun pair => pair.2.all (p pair.1)
  [⟨"kk:t414-duplicate-declaration", P1.uniqueNames d⟩,
   ⟨"kk:t418-variable-binding", d.modules.all fun m => m.sentences.all P1.bound⟩,
   ⟨"kk:t415-import-order", P1.importsOK [] d.modules⟩,
   ⟨"kk:t416-undeclared-in-scope", across fun sig s =>
      (P1.declSorts s).all (sig.sortOK s.params)⟩,
   ⟨"kk:t417-undeclared-use", across fun sig s => (P1.patterns s).all (namesOK sig)⟩,
   ⟨"kk:t691-assoc-chain", written.all fun u => hasFold u.sig u.chain⟩,
   ⟨"kk:t412-ill-sorted-application", (written.all fun u => instanceOK u.sig u.params u.chain) &&
      across PartialSort.patternsOK⟩,
   ⟨"kk:t751-string-literal-pattern", across fun _ => P1.aliasBodyOK⟩,
   ⟨"kk:t419-alias-sentence", across PartialSort.aliasOK⟩]

inductive Stop where
  | refused (entry : String)
  | unsupported (reason : String)

def Stop.result : Stop → SurfaceResult
  | .refused entry => .refused entry
  | .unsupported reason => .unsupported reason

def silent : Stop :=
  .unsupported "Associative notation at a non-binary symbol or alias has no specified expansion"

def supported (u : Use) : Bool :=
  binary u.sig u.chain && (!u.chain.operands.isEmpty && instanceOK u.sig u.params u.chain)

/-- Ordinary P1 runs on every normalized definition. Repeat its early
    passes on the written tree only to order competing diagnostics when
    an extra surface condition fails. -/
def checkDefinition (d : Definition) : Option Stop :=
  let written := uses d
  if written.all supported then none
  else
    match P1.firstFailure (definitionChecks d written) with
    | some entry => some (.refused entry)
    | none => some silent

def checkStart (sig : Signature) (p : Pat) : Option Stop :=
  let written := chains p
  if written.all (fun c => hasFold sig c && instanceOK sig [] c) then
    if written.all (binary sig) then none
    else if PartialSort.startOK sig p then some silent
    else some (.refused "kk:t463-start-not-valid-pattern")
  else some (.refused "kk:t463-start-not-valid-pattern")

/-- A retained chain cannot act as a variable in an alias declaration. -/
def aliasArgs : Sentence → Bool
  | .aliasDecl _ (.app _ args) _ => args.all fun
    | .var _ => true
    | _ => false
  | .aliasDecl .. => false
  | _ => true

/-- Definition errors and a missing root take precedence over any
    defect of the start. The normalized tree supplies P1 and the signature. -/
def beforeStart (written d : Definition) (root : String) : Option String :=
  match P1.firstFailure (P1.definitionChecks d) with
  | some entry => some entry
  | none =>
    if !(written.modules.all fun m => m.sentences.all aliasArgs) then
      some "kk:t419-alias-sentence"
    else if d.modules.any (fun m => m.name == root) then
      let sig := Signature.ofModule d root
      if (sig.axioms.filter P1.theoryBody).all (fun f => (sig.result? f.body).isSome) then none
      else some "kk:t751-string-literal-pattern"
    else some "kk:t462-requested-module-absent"

def finish (x : Request) : SurfaceResult :=
  match P1.firstFailure (P1.requestChecks x) with
  | some entry => .refused entry
  | none => .accepted x

end Surface

/-- Text entry point. Parser.request alone deliberately expresses grammar
    and desugaring only. Every accepted request also passes AST validity
    and checks of the written heads erased by singleton expansion. -/
def surfaceCore (text root start : String) (r : Readings := []) :
    Except String SurfaceResult := do
  let defs ← Surface.definitionViews text
  if let some stop := Surface.checkDefinition defs.written then return stop.result
  let d ← defs.normalized
  if let some entry := Surface.beforeStart defs.written d root then return .refused entry
  let starts ← Surface.startViews start
  if let some stop := Surface.checkStart (Signature.ofModule d root) starts.written then
    return stop.result
  let p ← starts.normalized
  return Surface.finish ⟨d, root, p, r, [], .auto⟩

/-- Only lexical failures can be reclassified. A failed parse never
    becomes a successful request or enters the interpreter. -/
def surfaceRequestWith (policy : StartLiteralPolicy) (text root start : String)
    (r : Readings := []) : Except String SurfaceResult :=
  match surfaceCore text root start r with
  | .ok result => .ok result
  | .error reason =>
    match literalFailure policy text start reason with
    | some bad => .ok (.refused bad.entry)
    | none => .error reason

/-- Follow the native program's start-literal policy for comparisons. -/
def surfaceRequest (text root start : String) (r : Readings := []) :
    Except String SurfaceResult :=
  surfaceRequestWith .useLiteralEntry text root start r

theorem surfaceRequestWith_accepts (policy : StartLiteralPolicy)
    (text root start : String) (r : Readings) (x : Request) :
    surfaceRequestWith policy text root start r = .ok (.accepted x) ↔
      surfaceCore text root start r = .ok (.accepted x) := by
  unfold surfaceRequestWith
  cases surfaceCore text root start r with
  | ok _ => rfl
  | error reason =>
    cases h : literalFailure policy text start reason <;> simp [h]

theorem surfaceRequest_accepts (text root start : String) (r : Readings) (x : Request) :
    surfaceRequest text root start r = .ok (.accepted x) ↔
      surfaceCore text root start r = .ok (.accepted x) :=
  surfaceRequestWith_accepts .useLiteralEntry text root start r x

end KoreLean.Parser
