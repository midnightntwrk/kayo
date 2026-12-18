import KoreLean.SelfHost.Encode
import KoreLean.Obligations
import KoreLean.Parser.Verbatim

namespace KoreLean.SelfHost.Written

/-- The spelling already includes delimiters and escapes. -/
def stringToken (spelling : String) : Pat := .dv (ty "KoreString") spelling

/-- An associative wrapper expects a KoreApp child. Ordinary pattern
    positions have injected it into KorePattern. -/
def asApp : Pat → Pat
  | p@(.app ⟨"inj", [src,dst]⟩ [a]) =>
    if src == ty "KoreApp" && dst == ty "KorePattern" then a else p
  | p => p

def encodeNode (p : Pat) (args : List Pat) : Pat :=
  match p with
  | .lit raw => inj "KoreString" "KorePattern" (stringToken raw)
  | .dv s raw => node "Dv" [sort s, stringToken raw]
  | .app ⟨"\\left-assoc", []⟩ _ => node "LeftAssoc" (args.map asApp)
  | .app ⟨"\\right-assoc", []⟩ _ => node "RightAssoc" (args.map asApp)
  | .app ⟨"\\and", [s]⟩ _ => binary .conj s args
  | .app ⟨"\\or", [s]⟩ _ => binary .disj s args
  | _ => SelfHost.encodeNode p args

def pattern : Pat → Pat := Pat.fold encodeNode

/-- These fields are terms in the grammar of KORE-NATIVE. In particular
    a raw t492 or t807 literal can be a grammatical *input* for that
    program. The object evaluator never receives this as its Request. -/
structure Input where
  definition : Definition
  root : String
  start : Pat
  hypotheses : Pat

def readingForm : Pat → Bool
  | .app ⟨"readings", []⟩ args => args.all fun
    | .lit _ => true
    | _ => false
  | _ => false

/-- The string of hypotheses is retained verbatim. Its decoded list
    must be exactly the assignment used by the direct evaluator. -/
def read (text root start ids : String) (rs : Readings) : Except String Input :=
  if Parser.identOK root then do
    let defn ← Parser.Verbatim.definition text
    let pgm ← Parser.Verbatim.pattern start
    let hypotheses ← Parser.Verbatim.pattern ids
    if readingForm hypotheses then
      let decoded ← Parser.pattern ids
      if decoded == readingPattern rs then return ⟨defn, root, pgm, hypotheses⟩
      else throw "the written READINGS differ from the direct assignment"
    else throw "READINGS must be readings{} with literal operands"
  else .error "MODULE must be one KoreId"

/-- The four given source inputs can be recovered separately. In
    particular the preserved hypothesis spelling and the assignment
    accepted by the direct parser come from the same input string. -/
def Preserves (text root start ids : String) (rs : Readings) (i : Input) : Prop :=
  Parser.identOK root = true ∧ i.root = root ∧
  Parser.Verbatim.definition text = .ok i.definition ∧
  Parser.Verbatim.pattern start = .ok i.start ∧
  Parser.Verbatim.pattern ids = .ok i.hypotheses ∧
  readingForm i.hypotheses = true ∧ Parser.pattern ids = .ok (readingPattern rs)

private theorem after_ok {α β : Type} (v : α) (f : α → Except String β) :
    ((Except.ok v) >>= f) = f v := rfl

private theorem read_ok {α β : Type} {p : Except String α} {f : α → Except String β} {x : β}
    (ok : (p >>= f) = .ok x) : ∃ y, p = .ok y ∧ f y = .ok x := by
  cases p with
  | error _ => contradiction
  | ok y => exact ⟨y, rfl, ok⟩

theorem read_iff (text root start ids : String) (rs : Readings) (i : Input) :
    read text root start ids rs = .ok i ↔ Preserves text root start ids rs i := by
  constructor
  · intro ok
    unfold read at ok
    split at ok
    next key =>
      obtain ⟨d, defn, afterDef⟩ := read_ok ok
      obtain ⟨p, pgm, afterPgm⟩ := read_ok afterDef
      obtain ⟨h, written, afterIds⟩ := read_ok afterPgm
      split at afterIds
      next form =>
        obtain ⟨v, parsed, last⟩ := read_ok afterIds
        split at last
        next same =>
          have eq : Input.mk d root p h = i := Except.ok.inj last
          subst i
          exact ⟨key, rfl, defn, pgm, written, form,
            parsed.trans (congrArg Except.ok (eq_of_beq same))⟩
        next => contradiction
      next => contradiction
    next => contradiction
  · obtain ⟨d, selected, p, h⟩ := i
    rintro ⟨key, name, defn, pgm, written, form, parsed⟩
    change selected = root at name
    subst selected
    change readingForm h = true at form
    simp only [read, key, defn, pgm, written, form, parsed, after_ok, ite_true, beq_self_eq_true]
      <;> rfl

def encode (i : Input) : Pat :=
  call "LblinitGeneratedTopCell" [configMap (definitionWith pattern i.definition)
    (pattern i.start) (ident i.root) (pattern i.hypotheses)]

def lift (d : Definition) (outer : Readings) (i : Input) : Request :=
  ⟨d, "KORE-NATIVE", encode i, outer, [], .auto⟩

theorem literal (raw : String) :
    pattern (.lit raw) = inj "KoreString" "KorePattern" (stringToken raw) := rfl

theorem domain (s : KSort) (raw : String) :
    pattern (.dv s raw) = node "Dv" [sort s, stringToken raw] := rfl

private theorem children (ps : List Pat) : Pat.foldList encodeNode ps = ps.map pattern := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [Pat.foldList, ih] <;> rfl

theorem conjunction (s : KSort) (ps : List Pat) :
    pattern (.app ⟨"\\and", [s]⟩ ps) = binary .conj s (ps.map pattern) := by
  rw [pattern, Pat.fold, children] <;> rfl

theorem disjunction (s : KSort) (ps : List Pat) :
    pattern (.app ⟨"\\or", [s]⟩ ps) = binary .disj s (ps.map pattern) := by
  rw [pattern, Pat.fold, children] <;> rfl

private def reservedNode : Pat → Bool
  | .app h _ => Parser.logicalNames.contains h.name
  | _ => true

private theorem ordinary_node (p : Pat) (ok : reservedNode p = false) (args : List Pat) :
    encodeNode p args = SelfHost.encodeNode p args := by
  unfold encodeNode
  split <;> subst_vars <;> first | rfl | exact False.elim (Bool.false_ne_true ok.symm)

theorem application (h : Head) (ordinary : Parser.logicalNames.contains h.name = false)
    (ps : List Pat) :
    pattern (.app h ps) = inj "KoreApp" "KorePattern" (appTerm h (ps.map pattern)) := by
  rw [pattern, Pat.fold, children, ordinary_node (.app h ps) ordinary] <;> rfl

/-- No hypothesis about operand count. Even an empty or singleton
    chain reaches the outer evaluator with its original head. -/
theorem associative (h : Head) (ordinary : Parser.logicalNames.contains h.name = false)
    (left : Bool) (ps : List Pat) :
    let keyword := if left then "\\left-assoc" else "\\right-assoc"
    let constructor := if left then "LeftAssoc" else "RightAssoc"
    pattern (.app ⟨keyword, []⟩ [.app h ps]) =
      node constructor [appTerm h (ps.map pattern)] := by
  have child := application h ordinary ps
  cases left
  · change node "RightAssoc" [asApp (pattern (.app h ps))] = _
    rw [child] <;> rfl
  · change node "LeftAssoc" [asApp (pattern (.app h ps))] = _
    rw [child] <;> rfl

end KoreLean.SelfHost.Written
