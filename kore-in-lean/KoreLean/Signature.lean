import KoreLean.Syntax

namespace KoreLean

/-- Registry parameter and catalogue citation are different identifiers. -/
structure Point where
  key : String
  entry : String
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Point
def blocking : Point := ⟨"rule-blocks-with-undefined-result", "kk:t03-applied-rule-blocks"⟩
def requires : Point := ⟨"requires-predicate-at-bool", "kk:t307-req-predicate-at-bool"⟩
def outside : Point := ⟨"dv-outside-domain", "kk:t815-dv-outside-domain"⟩
def constructorMeaning : Point := ⟨"constructor-attribute-meaning", "kk:t396-ctor-attribute-alone"⟩
def functional : Point := ⟨"functional-attribute-meaning", "kk:t397-functional-attribute-alone"⟩
def cardinality : Point := ⟨"constructor-term-value-count", "kk:t400-ctor-functional"⟩
def injectivity : Point := ⟨"injective-attribute-meaning", "kk:t493-injective-attribute-alone"⟩
def finiteTerms : Point := ⟨"constructor-terms-finite", "kk:t710-ctor-terms-finite"⟩
def silentFunction : Point := ⟨"function-application-without-equation", "kk:t13-fn-no-equation"⟩
def overload : Point := ⟨"overload-covered-arguments", "kk:t197-overload-ctor"⟩
end Point

abbrev Readings := List (String × String)
abbrev Choice := String → String

def selected (r : Readings) (p : Point) : Option String := r.lookup p.key

def ExtendsReadings (c : Choice) (r : Readings) : Prop :=
  ∀ k v, (k, v) ∈ r → c k = v

inductive EvalMode where
  | auto | cbv | step
  deriving DecidableEq, Inhabited, Repr, BEq

structure Request where
  definition : Definition
  root : String
  start : Pat
  readings : Readings := []
  writtenCensus : List Pat := []
  evalMode : EvalMode := .auto
  deriving Inhabited, Repr, BEq

end KoreLean

namespace KoreLean

def KModule.imports (m : KModule) : List String :=
  m.sentences.filterMap fun
    | .imports n _ => some n
    | _ => none

/-- Imports precede importers in a valid definition. One reverse scan therefore
    computes the transitive closure, with no duplication through diamonds. -/
def Definition.scope (d : Definition) (root : String) : List KModule :=
  let needed := d.modules.reverse.foldl (fun (ns : Std.HashSet String) m =>
    if ns.contains m.name then m.imports.foldl (fun s n => s.insert n) ns else ns)
    (({} : Std.HashSet String).insert root)
  d.modules.filter fun m => needed.contains m.name

namespace Signature

def formulas (ss : List Sentence) := ss.filterMap fun
  | .ax f => some f
  | _ => none

def symbolsOf (ss : List Sentence) := ss.filterMap fun
  | .symbol d => some d
  | _ => none

def negative (f : Formula) : Bool := f.body matches .un .neg ..

abbrev Groups := Std.HashMap String (List SymbolDecl)

def group (ds : List SymbolDecl) : Groups :=
  ds.foldr (fun d m => m.insert d.name (d :: m.getD d.name [])) {}

structure Catalog where
  formulas : List Formula
  symbols : List SymbolDecl
  negations : Thunk (List Formula)
  byName : Thunk Groups
  castTest : Thunk Bool
  edges : Thunk (List (String × String))

def Catalog.negative (c : Catalog) := c.negations.get
def Catalog.groups (c : Catalog) := c.byName.get
def Catalog.singleCast (c : Catalog) := c.castTest.get
def Catalog.overloads (c : Catalog) := c.edges.get

def catalogOf (ss : List Sentence) : Catalog :=
  let fs := formulas ss
  let ds := symbolsOf ss
  { formulas := fs
    symbols := ds
    negations := .mk fun _ => fs.filter negative
    byName := .mk fun _ => group ds
    castTest := .mk fun _ =>
      let casts := ds.filter fun d => d.attrs.contains (.app ⟨"sortInjection", []⟩ [])
      casts.map SymbolDecl.name == ["inj"]
    edges := .mk fun _ => (fs.flatMap fun f => f.conventions.filterMap ovlForm).eraseDups }

abbrev Index (ss : List Sentence) := { c // c = catalogOf ss }

def index (ss : List Sentence) : Index ss := ⟨_, rfl⟩

end Signature

structure Signature where
  sentences : List Sentence
  sorts : Std.HashMap String SortDecl
  symbols : Std.HashMap String SymbolDecl
  writtenStart : Option Pat
  predicateRequires : Option Bool
  writtenCensus : List Pat := []
  catalog : Signature.Index sentences := Signature.index sentences

namespace KSort

mutual
  theorem subst_id (s : KSort) : s.subst KSort.var = s := by
    cases s with
    | var _ => rfl
    | app n ss => rw [subst, substList_id ss]

  theorem substList_id (ss : List KSort) : substList KSort.var ss = ss := by
    cases ss with
    | nil => rfl
    | cons s ss => rw [substList, subst_id s, substList_id ss]
end

end KSort

namespace Signature

def ofSentences (ss : List Sentence) : Signature :=
  ss.foldl (fun (sig : Signature) s =>
    match s with
    | .sortDecl d => { sig with sorts := sig.sorts.insert d.name d }
    | .symbol d | .aliasDecl d .. => { sig with symbols := sig.symbols.insert d.name d }
    | _ => sig) ⟨ss, {}, {}, none, none, [], index ss⟩

def ofModule (d : Definition) (root : String) : Signature :=
  ofSentences ((d.scope root).flatMap KModule.sentences)

def axioms (sig : Signature) : List Formula :=
  sig.sentences.filterMap fun
    | .ax f => some f
    | _ => none

def declarations (sig : Signature) : List SymbolDecl :=
  sig.sentences.filterMap fun
    | .symbol d => some d
    | _ => none

def indexedAxioms (sig : Signature) := sig.catalog.val.formulas
def indexedDeclarations (sig : Signature) := sig.catalog.val.symbols
def negatives (sig : Signature) := sig.catalog.val.negative
def named (sig : Signature) (n : String) := sig.catalog.val.groups.getD n []

@[csimp] theorem axioms_eq_indexed : @axioms = @indexedAxioms := by
  funext sig
  unfold indexedAxioms
  rw [sig.catalog.property]
  rfl

@[csimp] theorem declarations_eq_indexed : @declarations = @indexedDeclarations := by
  funext sig
  unfold indexedDeclarations
  rw [sig.catalog.property]
  rfl

theorem negatives_eq (sig : Signature) : sig.negatives = sig.axioms.filter negative := by
  unfold negatives
  rw [sig.catalog.property]
  rfl

theorem named_eq (sig : Signature) (n : String) :
    sig.named n = sig.declarations.filter (·.name == n) := by
  unfold named
  rw [sig.catalog.property]
  change (group sig.declarations).getD n [] = _
  generalize sig.declarations = ds
  induction ds with
  | nil => simp [group]
  | cons d ds ih =>
    change ((group ds).insert d.name (d :: (group ds).getD d.name [])).getD n [] = _
    rw [Std.HashMap.getD_insert, List.filter_cons]
    split <;> simp_all

theorem any_named (sig : Signature) (n : String) (test : SymbolDecl → Bool) :
    (sig.named n).any test = sig.declarations.any (fun d => d.name == n && test d) := by
  rw [named_eq]
  simp

def sortOK (sig : Signature) (params : List String) : KSort → Bool :=
  KSort.fold (fun n => params.contains n) fun n xs =>
    match sig.sorts[n]? with
    | none => false
    | some d => d.params.length == xs.length && xs.all id

mutual
  @[specialize] def checkSort (v : String → Bool) (app : String → Nat → Bool) : KSort → Bool
    | .var n => v n
    | .app n ss => app n ss.length && checkSorts v app ss

  @[specialize] def checkSorts (v : String → Bool) (app : String → Nat → Bool) : List KSort → Bool
    | [] => true
    | s :: ss => checkSort v app s && checkSorts v app ss
end

theorem checkSort_eq (v : String → Bool) (app : String → Nat → Bool)
    (f : String → List Bool → Bool) (hf : ∀ n xs, f n xs = (app n xs.length && xs.all id)) :
    checkSort v app = KSort.fold v f := by
  funext t
  induction t using KSort.rec (motive_2 := fun ss =>
      checkSorts v app ss = (KSort.foldList v f ss).all id ∧
      (KSort.foldList v f ss).length = ss.length) with
  | var => rfl
  | app n ss ih => rw [checkSort, KSort.fold, hf, ih.1, ih.2]
  | nil => exact ⟨rfl, rfl⟩
  | cons s ss ih rest => simp [checkSorts, KSort.foldList, ih, rest]

private def sortFast (sig : Signature) (params : List String) : KSort → Bool :=
  checkSort params.contains fun n arity => sig.sorts[n]?.any fun d => d.params.length == arity

@[csimp] theorem sortOK_eq_fast : @sortOK = @sortFast := by
  funext sig params
  symm
  apply checkSort_eq
  intro n xs
  cases sig.sorts[n]? <;> rfl

def profile? (sig : Signature) (h : Head) : Option (List KSort × KSort) := do
  let d ← sig.symbols[h.name]?
  guard (d.params.length == h.sorts.length)
  let σ := KSort.inst d.params h.sorts
  return (KSort.substList σ d.args, d.result.subst σ)

/-- A monomorphic signature needs no sort substitution at calls. -/
def fastProfile? (sig : Signature) (h : Head) : Option (List KSort × KSort) := do
  let d ← sig.symbols[h.name]?
  guard (d.params.length == h.sorts.length)
  if d.params.isEmpty then return (d.args, d.result)
  let σ := KSort.inst d.params h.sorts
  return (KSort.substList σ d.args, d.result.subst σ)

@[csimp] theorem profile_eq_fast : @profile? = @fastProfile? := by
  funext sig h
  unfold profile? fastProfile?
  cases sig.symbols[h.name]? with
  | none => rfl
  | some d =>
    simp only [bind, Option.bind, pure, Pure.pure]
    cases d.params with
    | nil =>
      have eq : KSort.inst [] h.sorts = KSort.var := rfl
      simp [eq, KSort.subst_id, KSort.substList_id]
    | cons => simp

def result? (sig : Signature) : Pat → Option KSort
  | .app h _ => (sig.profile? h).map Prod.snd
  | p => p.annotatedSort?

end Signature

def Request.signature (x : Request) : Signature :=
  { Signature.ofModule x.definition x.root with
    writtenStart := some x.start
    writtenCensus := x.writtenCensus
    predicateRequires :=
      match selected x.readings Point.requires with
      | some "can-evaluate-to-true" => some true
      | some "evaluates-to-true" => some false
      | _ => none }

namespace Builtin

/-- t405 (14). Only a hook with a library interpretation can resolve an
    otherwise ambiguous declaration. Keep singleton attributes verbatim,
    including foreign hooks used by other plugins. -/
def libraryHook (key : String) : Bool :=
  ["BOOL.Bool", "BOOL.and", "BOOL.andThen", "BOOL.eq", "BOOL.implies", "BOOL.ne", "BOOL.not",
   "BOOL.or", "BOOL.orElse", "BOOL.xor", "BUFFER.StringBuffer", "BUFFER.concat", "BUFFER.empty",
   "BUFFER.toString", "BYTES.Bytes", "BYTES.bytes2hex", "BYTES.bytes2int", "BYTES.bytes2string",
   "BYTES.concat", "BYTES.decodeBytes", "BYTES.empty", "BYTES.encodeBytes", "BYTES.get",
   "BYTES.getMInt", "BYTES.int2bytes", "BYTES.length", "BYTES.lengthMInt", "BYTES.memset",
   "BYTES.padLeft", "BYTES.padLeftMInt", "BYTES.padRight", "BYTES.padRightMInt", "BYTES.replaceAt",
   "BYTES.replaceAtMInt", "BYTES.reverse", "BYTES.string2bytes", "BYTES.substr",
   "BYTES.substrMInt", "BYTES.update", "BYTES.updateMInt", "FLOAT.Float", "FLOAT.abs",
   "FLOAT.acos", "FLOAT.add", "FLOAT.asin", "FLOAT.atan", "FLOAT.atan2", "FLOAT.ceil", "FLOAT.cos",
   "FLOAT.div", "FLOAT.eq", "FLOAT.exp", "FLOAT.exponent", "FLOAT.exponentBits", "FLOAT.float2int",
   "FLOAT.floor", "FLOAT.ge", "FLOAT.gt", "FLOAT.int2float", "FLOAT.isNaN", "FLOAT.le",
   "FLOAT.log", "FLOAT.lt", "FLOAT.max", "FLOAT.maxValue", "FLOAT.min", "FLOAT.minValue",
   "FLOAT.mul", "FLOAT.neg", "FLOAT.pow", "FLOAT.precision", "FLOAT.rat2float", "FLOAT.rem",
   "FLOAT.root", "FLOAT.round", "FLOAT.sign", "FLOAT.sin", "FLOAT.sub", "FLOAT.tan", "FLOAT.trunc",
   "INT.Int", "INT.abs", "INT.add", "INT.and", "INT.bitRange", "INT.ediv", "INT.emod", "INT.eq",
   "INT.ge", "INT.gt", "INT.le", "INT.log2", "INT.lt", "INT.max", "INT.min", "INT.mul", "INT.ne",
   "INT.not", "INT.or", "INT.pow", "INT.powmod", "INT.shl", "INT.shr", "INT.signExtendBitRange",
   "INT.sub", "INT.tdiv", "INT.tmod", "INT.xor", "JSON.json2string", "JSON.string2json",
   "KEQUAL.eq", "KEQUAL.ite", "KEQUAL.ne", "LIST.List", "LIST.concat", "LIST.element", "LIST.fill",
   "LIST.get", "LIST.getMInt", "LIST.in", "LIST.make", "LIST.push", "LIST.range", "LIST.size",
   "LIST.sizeMInt", "LIST.unit", "LIST.update", "LIST.updateAll", "LIST.updateMInt", "MAP.Map",
   "MAP.choice", "MAP.concat", "MAP.difference", "MAP.element", "MAP.in_keys", "MAP.inclusion",
   "MAP.keys", "MAP.keys_list", "MAP.lookup", "MAP.lookupOrDefault", "MAP.remove", "MAP.removeAll",
   "MAP.size", "MAP.unit", "MAP.update", "MAP.updateAll", "MAP.values", "MINT.MInt",
   "MINT.MInt2bytes", "MINT.add", "MINT.and", "MINT.ashr", "MINT.bitwidth", "MINT.eq",
   "MINT.integer", "MINT.lshr", "MINT.mul", "MINT.ne", "MINT.neg", "MINT.not", "MINT.or",
   "MINT.pow", "MINT.round", "MINT.sdiv", "MINT.sge", "MINT.sgt", "MINT.shl", "MINT.sle",
   "MINT.slt", "MINT.smax", "MINT.smin", "MINT.srem", "MINT.sub", "MINT.svalue", "MINT.udiv",
   "MINT.uge", "MINT.ugt", "MINT.ule", "MINT.ult", "MINT.umax", "MINT.umin", "MINT.urem",
   "MINT.uvalue", "MINT.xor", "RANGEMAP.RangeMap", "RANGEMAP.difference", "RANGEMAP.inclusion",
   "RANGEMAP.size", "RANGEMAP.updateAll", "RANGEMAP.choice", "RANGEMAP.concat",
   "RANGEMAP.elementRng", "RANGEMAP.find_range", "RANGEMAP.in_keys", "RANGEMAP.keys",
   "RANGEMAP.keys_list", "RANGEMAP.lookup", "RANGEMAP.lookupOrDefault", "RANGEMAP.removeAll",
   "RANGEMAP.removeRng", "RANGEMAP.unit", "RANGEMAP.updateRng", "RANGEMAP.values", "SET.Set",
   "SET.choice", "SET.concat", "SET.difference", "SET.element", "SET.in", "SET.inclusion",
   "SET.intersection", "SET.list2set", "SET.set2list", "SET.size", "SET.union", "SET.unit",
   "STRING.String", "STRING.base2string", "STRING.chr", "STRING.concat",
   "STRING.countAllOccurrences", "STRING.eq", "STRING.find", "STRING.findChar", "STRING.floatFormat", "STRING.ge",
   "STRING.gt", "STRING.int2string", "STRING.le", "STRING.length", "STRING.lt", "STRING.ne",
   "STRING.ord", "STRING.replace", "STRING.replaceAll", "STRING.replaceFirst", "STRING.rfind",
   "STRING.rfindChar", "STRING.string2base", "STRING.string2float", "STRING.string2int", "STRING.string2token",
   "STRING.substr", "STRING.token2string"].contains key

def hookName? (attrs : Attrs) : Option String :=
  match (hookStrings attrs).eraseDups with
  | [key] => some key
  | keys =>
    match keys.filter libraryHook with
    | [key] => some key
    | _ => none

/-- t405(3) uses the attribute at a nullary sort under either keyword. -/
def domainName? (sig : Signature) : KSort → Option String
  | .app n [] => do
    let decl ← sig.sorts[n]?
    guard decl.params.isEmpty
    hookName? decl.attrs
  | _ => none

end Builtin

def Signature.boolSort (sig : Signature) (s : KSort) : Bool :=
  Builtin.domainName? sig s == some "BOOL.Bool"

end KoreLean

namespace KoreLean

def Signature.writtenBodies (sig : Signature) : List Pat :=
  sig.sentences.filterMap fun
    | .ax f | .claim f => some f.body
    | .aliasDecl _ _ rhs => some rhs
    | _ => none

end KoreLean
