import KoreLean.SelfHost.PatternProof
import KoreLean.Proofs.Parser.Run

namespace KoreLean.SelfHost

/-- Construct one particular enumeration of a K Set. This is a syntax
    operation. The hook additionally requires disjoint operands. -/
def setTerm {α : Type} (write : α → Pat) : List α → Pat
  | [] => call "Lbl'Stop'Set" []
  | a :: as' => call "Lbl'Unds'Set'Unds'" [call "LblSetItem" [write a], setTerm write as']

theorem read_set {α : Type} (write : α → Pat) (xs : List α) :
    setItems (setTerm write xs) = some (xs.map write) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change setNode (setTerm write (x :: xs)) [some [write x], setItems (setTerm write xs)] = _
    rw [ih] <;> rfl

private theorem read_many {α : Type} {write : α → Pat} {get : Pat → Option α}
    {xs : List α} (ok : ∀ x ∈ xs, get (write x) = some x) :
    (xs.map write).mapM get = some xs := by
  induction xs with
  | nil => rfl
  | cons a as' ih =>
    rw [List.forall_mem_cons] at ok
    rw [List.map_cons, List.mapM_cons, ok.1, ih ok.2] <;> rfl

def str (s : String) : Pat := .dv (ty "String") s

def strItem (s : String) : Pat := inj "String" "KItem" (str s)

def patItem (p : Pat) : Pat := inj "KorePattern" "KItem" (pattern p)

theorem read_str (s : String) : asString (str s) = some s := rfl

theorem read_strItem (s : String) : stringItem (strItem s) = some s := rfl

theorem read_patItem {p : Pat} (ok : p.every binderShape = true) :
    patternItem (patItem p) = some p := by
  change decodePattern (pattern p) = _
  rw [decodePattern, read_pattern p ok]

theorem read_reasons (r : Reasons) :
    reasons (setTerm strItem r.entries) = some r := by
  have all : (r.entries.map strItem).mapM stringItem = some r.entries :=
    read_many (fun x _ => read_strItem x)
  simp only [reasons, read_set, Option.bind_eq_bind, Option.bind_some, all] <;> rfl

/-- Quote an ordered enumeration. Round-trip is exact at the syntax level,
    including citation spelling. For use as a K term choose a duplicate-free
    enumeration, and separately prove the relevant collection facts. -/
def answerTerm : End → Pat
  | .finals ps => call "Lbldone" [setTerm patItem ps]
  | .openPoints r => call "Lblopen" [setTerm strItem r.entries]
  | .noModel r => call "Lblnomodel" [setTerm strItem r.entries]
  | .refused id => call "Lblrefused" [str id]
  | .unsupported id => call "Lblunsupported" [str id]
  | .undetermined id => call "Lblundetermined" [str id]
  | .unwritable s id => call "Lblunwritable" [str (Printer.sortText s), str id]

theorem read_finals (ps : List Pat) (ok : ∀ p ∈ ps, p.every binderShape = true) :
    answer (answerTerm (.finals ps)) = some (.finals ps) := by
  have all : (ps.map patItem).mapM patternItem = some ps :=
    read_many (fun p hp => read_patItem (ok p hp))
  change (setItems (setTerm patItem ps) >>= fun xs =>
    xs.mapM patternItem >>= fun fs => some (End.finals fs)) = _
  rw [read_set]
  change ((ps.map patItem).mapM patternItem >>= fun fs => some (End.finals fs)) = _
  rw [all] <;> rfl

theorem read_unwritable (s : KSort) (id : String)
    (parsed : Parser.parseAll Parser.readSort (Printer.sortText s) = .ok s) :
    answer (answerTerm (.unwritable s id)) = some (.unwritable s id) := by
  change ((Parser.parseAll Parser.readSort (Printer.sortText s)).toOption >>=
    fun t => some (End.unwritable t id)) = _
  rw [parsed] <;> rfl

/-- The other cells can change while the program runs. The codec reads
    exactly one slot, independently of the contents of those cells. -/
structure Surrounding where
  k : Pat
  start : Pat
  written : Pat
  sorts : Pat
  symbols : Pat
  rules : Pat
  stated : Pat
  missing : Pat
  attrs : Pat
  readings : Pat
  namesNoDatum : Pat
  searchSpent : Pat
  searchVisited : Pat
  searchDispatched : Pat
  searchDepths : Pat
  searchAt : Pat
  searchFronted : Pat
  searchCap : Pat
  searchShare : Pat
  searchPortion : Pat
  searchRetry : Pat
  ruleIndex : Pat
  counter : Pat

def config (f : Surrounding) (a : Pat) : Pat :=
  let cell := call "Lbl'-LT-'answer'-GT-'" [call "kseq" [inj "Answer" "KItem" a, call "dotk" []]]
  let core := call "Lbl'-LT-'kore'-GT-'" [f.k, f.start, f.written, f.sorts, f.symbols, f.rules,
    f.stated, f.missing, f.attrs, cell, f.readings, f.namesNoDatum,
    f.searchSpent, f.searchVisited, f.searchDispatched, f.searchDepths, f.searchAt,
    f.searchFronted, f.searchCap, f.searchShare, f.searchPortion, f.searchRetry, f.ruleIndex]
  call "Lbl'-LT-'generatedTop'-GT-'" [core, f.counter]

theorem payload_config (f : Surrounding) (a : Pat) : payload (config f a) = some a := rfl

theorem decode_config (f : Surrounding) (a : Pat) :
    decode (.finals [config f a]) = answer a := by
  change (payload (config f a) >>= answer) = _
  rw [payload_config] <;> rfl

def Representable : End → Prop
  | .finals ps => ∀ p ∈ ps, p.every binderShape = true
  | .unwritable s _ => Parser.sortNamesOK s = true
  | _ => True

theorem representable_finals {x : Request} {ps : List Pat} (w : Writable x ps) :
    Representable (.finals ps) :=
  fun p hp => shape_of_checked (w p hp).2.1

theorem read_answer (e : End) (ok : Representable e) :
    answer (answerTerm e) = some e := by
  cases e with
  | finals ps => exact read_finals ps ok
  | noModel r =>
    change (reasons (setTerm strItem r.entries)).map End.noModel = _
    rw [read_reasons] <;> rfl
  | openPoints r =>
    change (reasons (setTerm strItem r.entries)).map End.openPoints = _
    rw [read_reasons] <;> rfl
  | unwritable s id => exact read_unwritable s id (Parser.parse_sortText s ok)
  | _ => rfl

/-- All seven forms round-trip in the generated AnswerCell. A permutation
    of the emitted K set need only satisfy End.Agrees. The surrounding
    cells and multiplicity of the identical outer result are immaterial. -/
theorem decode_answer {fs : List Pat} (f : Surrounding) (e : End)
    (ok : Representable e) (one : SameSet fs [config f (answerTerm e)]) :
    decode (.finals fs) = some e := by
  rw [decode_congr one, decode_config, read_answer e ok]

theorem decode_encode (f : Surrounding) (e : End) (ok : Representable e) :
    decode (.finals [config f (answerTerm e)]) = some e := by
  rw [decode_config, read_answer e ok]

end KoreLean.SelfHost
