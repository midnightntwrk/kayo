import KoreLean.Builtins.RangeMap.Intervals
import KoreLean.Theory.Attributes

/-! JSON-SYNTAX as a text declares it. kk:t798 reads its three sorts by
    their whole names, and kk:t790 reads its six productions. -/

namespace KoreLean.Builtin.Json

open RangeMap (recognition keywordMarks)

def jsonSort : KSort := .app "SortJSON" []
def listSort : KSort := .app "SortJSONs" []
def keySort : KSort := .app "SortJSONKey" []

def foreignTerm : Point := ⟨"json2string-non-json-term", "kk:t795-json2string-non-json-term"⟩
def looseItem : Point :=
  ⟨"json2string-object-non-entry", "kk:t834-json2string-object-non-entry"⟩
def subsorts : Point := ⟨"json-subsort-extension", "kk:t803-json-sort-subsort-only"⟩

/-- The selected readings an answer rests on. An unset field rests on
    none, so the answer holds under every reading of that point. -/
structure Reading where
  byId : Bool
  foreign : Bool
  loose : Bool
  ownSorts : Bool

def Reading.Holds (f : Reading) (c : Choice) : Prop :=
  (f.byId = true → c recognition.key = "by-id") ∧
  (f.foreign = true → c foreignTerm.key = "converted") ∧
  (f.loose = true → c looseItem.key = "converted") ∧
  (f.ownSorts = true → c subsorts.key = "own-sort-productions")

def Reading.select (rs : Readings) : Reading :=
  ⟨rs.contains (recognition.key, "by-id"), rs.contains (foreignTerm.key, "converted"),
    rs.contains (looseItem.key, "converted"),
    rs.contains (subsorts.key, "own-sort-productions")⟩

theorem Reading.select_holds {c : Choice} {rs : Readings} (ext : ExtendsReadings c rs) :
    (Reading.select rs).Holds c :=
  ⟨fun h => ext _ _ (List.contains_iff_mem.mp h), fun h => ext _ _ (List.contains_iff_mem.mp h),
    fun h => ext _ _ (List.contains_iff_mem.mp h), fun h => ext _ _ (List.contains_iff_mem.mp h)⟩

inductive Production where
  | null
  | entry
  | object
  | array
  | cons
  | nil
  deriving DecidableEq, Repr

namespace Production

def all : List Production := [.null, .entry, .object, .array, .cons, .nil]

def label : Production → String
  | .null => "JSONnull"
  | .entry => "JSONEntry"
  | .object => "JSONObject"
  | .array => "JSONList"
  | .cons => "JSONs"
  | .nil => ".List{\"JSONs\"}"

def id : Production → String
  | .nil => "Lbl'Stop'List'LBraQuot'JSONs'QuotRBra'"
  | k => "Lbl" ++ k.label

def args : Production → List KSort
  | .entry => [keySort, jsonSort]
  | .object | .array => [listSort]
  | .cons => [jsonSort, listSort]
  | .null | .nil => []

def result : Production → KSort
  | .cons | .nil => listSort
  | _ => jsonSort

end Production

def marks : List String :=
  ["function", "sortInjection", "anywhere", "macro", "macro-rec", "alias'Kywd'", "alias-rec"]

/-- kk:t790 at the library's signature. Agreeing marks need no reading,
    and a mark any reading takes for a non-constructor one disqualifies. -/
def Production.declares (f : Reading) (k : Production) (d : SymbolDecl) : Bool :=
  d.name == k.id && decide (d.params = [] ∧ d.args = k.args ∧ d.result = k.result) &&
    !marks.any (hasAttr d.attrs) && (f.byId || keywordMarks d == [k.label])

def production? (f : Reading) (d : SymbolDecl) : Option Production :=
  Production.all.find? fun k => k.declares f d

def atJson (d : SymbolDecl) : Bool :=
  d.result == jsonSort || d.result == listSort || d.result == keySort

/-- kk:t475 (7). A production of the text's own at a JSON sort sets
    both conversions aside. Subsort productions are not counted here. -/
def extended (sig : Signature) (f : Reading) : Bool :=
  sig.sentences.any fun
    | .symbol d => atJson d && !marks.any (bare d.attrs) && (production? f d).isNone
    | .aliasDecl d .. => atJson d
    | _ => false

/-- kk:t798 (2). The sort is declared and carries no hook. -/
def unhooked (sig : Signature) : KSort → Bool
  | .app n [] =>
    match sig.sorts[n]? with
    | some d => d.params.isEmpty && !hookForm d.attrs
    | none => false
  | _ => false

def functionOnly (sig : Signature) (name : String) : Bool :=
  sig.sentences.all fun
    | .symbol d => d.name != name || bare d.attrs "function"
    | _ => true

/-- What both conversions require of the text before any argument is
    read. The hooked symbol takes no sort parameter. -/
def library (sig : Signature) (f : Reading) (h : Head) : Bool :=
  h.sorts.isEmpty && unhooked sig jsonSort && functionOnly sig h.name && !extended sig f

end KoreLean.Builtin.Json
