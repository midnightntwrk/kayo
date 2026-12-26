import KoreLean.Parser.Pattern
import KoreLean.Signature

namespace KoreLean.Parser

/-- An attribute and the left side of an alias must be written as ordinary
    applications. General pattern parsing may erase a connective around a
    singleton argument, so inspecting its result would admit extra syntax. -/
def applicationPatternWith (read : Nat → P Pat) (n : Nat) (reason : String) : P Pat := do
  let .word name ← nextToken | throw reason
  unless symbolOK name && !logicalNames.contains name do throw reason
  unless ← atWord "{" do throw reason
  let ss ← bracket (n+1) "{" "}" (readSort n)
  let ps ← bracket (n+1) "(" ")" (read n)
  return .app ⟨name, ss⟩ ps

abbrev applicationPattern (n : Nat) (reason : String) := applicationPatternWith readPat n reason

/-- The payloads of attributes follow their own vocabulary. They are
    excluded from the module-scoped P1 checks on formula bodies. -/
def attrsWith (read : Nat → P Pat) (n : Nat) : P Attrs :=
  bracket n "[" "]" (applicationPatternWith read n "expected an attribute application")

abbrev attrs (n : Nat) := attrsWith readPat n

def readSymbolWith (read : Nat → P Pat) (n : Nat) (tag : String) : P Sentence := do
  let name ← symbol
  let params ← bracket n "{" "}" ident
  let args ← bracket n "(" ")" (readSort n)
  expect ":"
  let result ← readSort n
  if tag == "alias" then
    expect "where"
    let lhs ← applicationPatternWith read n "kk:t419-alias-sentence"
    expect ":"
    expect "="
    let rhs ← read n
    return .aliasDecl ⟨name, params, args, result, false, ← attrsWith read n⟩ lhs rhs
  return .symbol ⟨name, params, args, result, tag == "hooked-symbol", ← attrsWith read n⟩

abbrev readSymbol (n : Nat) (tag : String) := readSymbolWith readPat n tag

def sentenceWith (read : Nat → P Pat) (n : Nat) : P Sentence := do
  let tag ← word
  match tag with
  | "import" => return .imports (← ident) (← attrsWith read n)
  | "sort" | "hooked-sort" =>
    let name ← ident
    let params ← bracket n "{" "}" ident
    return .sortDecl ⟨name, params, tag == "hooked-sort", ← attrsWith read n⟩
  | "symbol" | "hooked-symbol" | "alias" => readSymbolWith read n tag
  | "axiom" | "claim" =>
    let params ← bracket n "{" "}" ident
    let f : Formula := ⟨params, ← read n, ← attrsWith read n⟩
    return if tag == "axiom" then .ax f else .claim f
  | _ => throw s!"expected sentence, got '{tag}'"

abbrev sentence (n : Nat) := sentenceWith readPat n

def sentencesWith (read : Nat → P Pat) (acc : List Sentence) : Nat → P (List Sentence)
  | 0 => throw "missing endmodule"
  | n + 1 => do
    if ← atWord "endmodule" then
      expect "endmodule"
      return acc.reverse
    let s ← sentenceWith read n
    sentencesWith read (s :: acc) n

abbrev sentences (acc : List Sentence) (n : Nat) := sentencesWith readPat acc n

def modulesWith (read : Nat → P Pat) (acc : List KModule) : Nat → P (List KModule)
  | 0 => throw "expected module"
  | n + 1 => do
    if (← get).isEmpty then return acc.reverse
    expect "module"
    let name ← ident
    let ss ← sentencesWith read [] n
    let a ← attrsWith read n
    modulesWith read (⟨name, ss, a⟩ :: acc) n

abbrev modules (acc : List KModule) (n : Nat) := modulesWith readPat acc n

def definitionBody (read : Nat → P Pat) (n : Nat) : P Definition := do
  let a ← attrsWith read n
  let ms ← modulesWith read [] n
  if ms.isEmpty then throw "expected at least one module"
  return ⟨a, ms⟩

def definitionWith (read : Nat → P Pat) (text : String) : Except String Definition :=
  parseAll (definitionBody read) text

def definition (text : String) := definitionWith readPat text

def request (text root start : String) (r : Readings := []) : Except String Request := do
  return ⟨← definition text, root, ← pattern start, r, [], .auto⟩

namespace Fast

@[inline] def symbolName : Read String := do
  let w ← readWord
  unless symbolOK w do fail
  return w

theorem symbol_sim : Sim symbolName symbol := by
  apply word_sim.bind
  intro w _
  cases symbolOK w
  · exact Sim.rejects _
  · exact Sim.ret _

@[inline] def ordinary (w : String) : Bool :=
  if w.front? == some '\\' then !logicalNames.contains w else true

theorem ordinary_eq (w : String) : ordinary w = !logicalNames.contains w := by
  unfold ordinary
  split
  · rfl
  next h => rw [ordinary_of_front (by simpa using h)]; rfl

@[inline] def app (build : Build) (n : Nat) : Read Pat := do
  let .word w ← token | fail
  unless symbolOK w && ordinary w do fail
  unless ← look "{" do fail
  let ss ← group (n+1) "{" "}" (sort n)
  let ps ← group (n+1) "(" ")" (pat build n)
  return .app ⟨w, ss⟩ ps

@[inline] def attributes (build : Build) (n : Nat) : Read Attrs :=
  group n "[" "]" (app build n)

@[inline] def decl (build : Build) (n : Nat) (tag : String) : Read Sentence := do
  let id ← symbolName
  let params ← group n "{" "}" name
  let args ← group n "(" ")" (sort n)
  want ":"
  let result ← sort n
  if tag == "alias" then
    want "where"
    let lhs ← app build n
    want ":"
    want "="
    let rhs ← pat build n
    return .aliasDecl ⟨id, params, args, result, false, ← attributes build n⟩ lhs rhs
  return .symbol ⟨id, params, args, result, tag == "hooked-symbol", ← attributes build n⟩

@[specialize] def sent (build : Build) (n : Nat) : Read Sentence := do
  let tag ← readWord
  match tag with
  | "import" => return .imports (← name) (← attributes build n)
  | "sort" | "hooked-sort" =>
    let id ← name
    let params ← group n "{" "}" name
    return .sortDecl ⟨id, params, tag == "hooked-sort", ← attributes build n⟩
  | "symbol" | "hooked-symbol" | "alias" => decl build n tag
  | "axiom" | "claim" =>
    let params ← group n "{" "}" name
    let f : Formula := ⟨params, ← pat build n, ← attributes build n⟩
    return if tag == "axiom" then .ax f else .claim f
  | _ => fail

@[specialize] def sents (build : Build) (acc : List Sentence) : Nat → Read (List Sentence)
  | 0 => fail
  | n+1 => do
    if ← look "endmodule" then
      want "endmodule"
      return acc.reverse
    let s ← sent build n
    sents build (s :: acc) n

@[inline] def empty : Read Bool := fun b i => .ok (b.items.size ≤ i) i

@[specialize] def mods (build : Build) (acc : List KModule) : Nat → Read (List KModule)
  | 0 => fail
  | n+1 => do
    if ← empty then return acc.reverse
    want "module"
    let id ← name
    let ss ← sents build [] n
    let a ← attributes build n
    mods build (⟨id, ss, a⟩ :: acc) n

def body (build : Build) (n : Nat) : Read Definition := do
  let a ← attributes build n
  let ms ← mods build [] n
  if ms.isEmpty then fail else return ⟨a, ms⟩

def SafeSentence (plain : Bool) : Sentence → Prop
  | .aliasDecl _ _ p => Safe plain p
  | .ax f | .claim f => Safe plain f.body
  | _ => True

def SafeModule (plain : Bool) (m : KModule) := All (SafeSentence plain) m.sentences
def SafeDefinition (plain : Bool) (d : Definition) := All (SafeModule plain) d.modules

theorem empty_bind {α : Type} {f : Bool → Read α} {g : List Token → P α} {good : α → Prop}
    (next : ∀ ts : List Token, Sim (f ts.isEmpty) (g ts) good) :
    Sim (empty >>= f) (get >>= g) good := by
  intro b i x j hi ok
  have eq : (remaining b i).isEmpty = decide (b.items.size ≤ i) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.isEmpty_iff, remaining, TokenBuffer.tokens]
  apply next (remaining b i) b i x j hi
  rw [eq]
  exact ok

section
variable {build spec : Build} {plain : Bool} (hb : Builds build spec plain)
include hb

theorem app_sim (n : Nat) (reason : String) :
    Sim (app build n) (applicationPatternWith (readPatWith spec) n reason) := by
  apply token_sim.bind
  intro t _
  cases t with
  | literal => exact Sim.rejects _
  | word w =>
    dsimp only
    rw [ordinary_eq]
    cases symbolOK w && !logicalNames.contains w
    · exact Sim.rejects _
    · apply (look_sim "{").bind
      intro yes _
      cases yes
      · exact Sim.rejects _
      · apply ((sort_sim n).group_ok _ _ _).bind
        intro ss _
        apply ((pat_sim hb n).group_ok _ _ _).bind
        exact fun _ _ => Sim.ret _

theorem attributes_sim (n : Nat) :
    Sim (attributes build n) (attrsWith (readPatWith spec) n) (All (fun _ => True)) :=
  (app_sim hb n _).group_ok _ _ _

theorem decl_sim (n : Nat) (tag : String) :
    Sim (decl build n tag) (readSymbolWith (readPatWith spec) n tag) (SafeSentence plain) := by
  apply symbol_sim.bind
  intro id _
  apply (name_sim.group_ok _ _ _).bind
  intro params _
  apply ((sort_sim n).group_ok _ _ _).bind
  intro args _
  apply (want_sim ":").bind
  intro _ _
  apply (sort_sim n).bind
  intro result _
  cases tag == "alias"
  · apply (attributes_sim hb n).bind
    exact fun _ _ => Sim.returns _ trivial
  · apply (want_sim "where").bind
    intro _ _
    apply (app_sim hb n _).bind
    intro lhs _
    apply (want_sim ":").bind
    intro _ _
    apply (want_sim "=").bind
    intro _ _
    apply (pat_sim hb n).bind
    intro rhs good
    apply (attributes_sim hb n).bind
    exact fun _ _ => Sim.returns _ good

theorem sent_sim (n : Nat) :
    Sim (sent build n) (sentenceWith (readPatWith spec) n) (SafeSentence plain) := by
  apply word_sim.bind
  intro tag _
  split
  · apply name_sim.bind
    intro _ _
    apply (attributes_sim hb n).bind
    exact fun _ _ => Sim.returns _ trivial
  all_goals try
    apply name_sim.bind
    intro _ _
    apply (name_sim.group_ok _ _ _).bind
    intro _ _
    apply (attributes_sim hb n).bind
    exact fun _ _ => Sim.returns _ trivial
  all_goals try exact decl_sim hb n _
  all_goals try
    apply (name_sim.group_ok _ _ _).bind
    intro _ _
    apply (pat_sim hb n).bind
    intro p good
    apply (attributes_sim hb n).bind
    intro _ _
    exact Sim.returns _ good
  exact Sim.rejects _

theorem sents_sim (acc : List Sentence) (n : Nat) (ha : All (SafeSentence plain) acc) :
    Sim (sents build acc n) (sentencesWith (readPatWith spec) acc n) (All (SafeSentence plain)) := by
  induction n generalizing acc with
  | zero => exact Sim.rejects _
  | succ n ih =>
    rw [sents, sentencesWith]
    apply (look_sim "endmodule").bind
    intro last _
    cases last
    · apply (sent_sim hb n).bind
      exact fun _ good => ih _ (List.forall_mem_cons.mpr ⟨good,ha⟩)
    · apply (want_sim "endmodule").bind
      exact fun _ _ => Sim.returns _ (fun x h => ha x (List.mem_reverse.mp h))

theorem mods_sim (acc : List KModule) (n : Nat) (ha : All (SafeModule plain) acc) :
    Sim (mods build acc n) (modulesWith (readPatWith spec) acc n) (All (SafeModule plain)) := by
  induction n generalizing acc with
  | zero => exact Sim.rejects _
  | succ n ih =>
    rw [mods, modulesWith]
    apply empty_bind
    intro ts
    cases ts.isEmpty
    · apply (want_sim "module").bind
      intro _ _
      apply name_sim.bind
      intro id _
      apply (sents_sim hb [] n (by simp [All])).bind
      intro ss good
      apply (attributes_sim hb n).bind
      exact fun _ _ => ih _ (List.forall_mem_cons.mpr ⟨good,ha⟩)
    · exact Sim.returns _ (fun x h => ha x (List.mem_reverse.mp h))

theorem body_sim (n : Nat) :
    Sim (body build n) (definitionBody (readPatWith spec) n) (SafeDefinition plain) := by
  apply (attributes_sim hb n).bind
  intro a _
  apply (mods_sim hb [] n (by simp [All])).bind
  intro ms good
  cases ms.isEmpty
  · exact Sim.returns _ good
  · exact Sim.rejects _

end

def Constant (read : P Pat) :=
  ∀ p tail, read [] = .ok (p, tail) → read = pure p

theorem constant_pure (v : Pat) : Constant (pure v) :=
  fun _ _ h => congrArg pure (Prod.mk.inj (Except.ok.inj h)).1

theorem constant_app (w : String) (ss : List KSort) (args : List Pat) :
    Constant (application w ss args) := by
  unfold application
  split <;> try exact constant_pure _
  all_goals try
    unfold assoc
    split <;> first | exact constant_pure _ | (intro _ _ h; contradiction)
  all_goals dsimp only; split <;> first | exact constant_pure _ | (intro _ _ h; contradiction)

theorem constant_retain (w : String) (ss : List KSort) (args : List Pat) :
    Constant (Surface.retain w ss args) := by
  unfold Surface.retain
  split <;> first | exact constant_pure _ | exact constant_app _ _ _

theorem builds_of_constant {build : Build} (hc : ∀ w ss ps, Constant (build w ss ps)) :
    Builds build build false := by
  intro w ss ps p tail _ ok
  exact ⟨hc w ss ps p tail ok, by simp [Safe]⟩

def tryBody (b : TokenBuffer) (build : Build) : Option Definition :=
  match body build (b.items.size+1) b 0 with
  | .fail => none
  | .ok d j => if j == b.items.size then some d else none

theorem tryBody_ok {b : TokenBuffer} {build spec : Build} {plain : Bool}
    (hb : Builds build spec plain) {d : Definition} (ok : tryBody b build = some d) :
    parseTokens (definitionBody (readPatWith spec)) b.tokens = .ok d ∧ SafeDefinition plain d := by
  unfold tryBody at ok
  split at ok
  · contradiction
  next result j parsed =>
    split at ok
    next stop =>
      cases ok
      obtain ⟨read, _, safe⟩ := body_sim hb _ b _ _ _ (Nat.zero_le _) parsed
      have len : b.tokens.length = b.items.size := by simp [TokenBuffer.tokens]
      rw [beq_iff_eq.mp stop, remaining, remaining, List.drop_zero, ← len, List.drop_length] at read
      refine ⟨?_, safe⟩
      unfold parseTokens
      rw [read]
      rfl
    · contradiction

def tryDefinition (emit : List Char → Except String String) (build : Build) (text : String) :
    Option Definition :=
  (tokenize emit text).toOption.bind fun b => tryBody b build

theorem tryDefinition_ok {build spec : Build} {plain : Bool} (hb : Builds build spec plain)
    {emit : List Char → Except String String} {text : String} {d : Definition}
    (ok : tryDefinition emit build text = some d) :
    ∃ ts, scanWith emit [] [] .normal text.toList = .ok ts ∧
      parseTokens (definitionBody (readPatWith spec)) ts = .ok d := by
  unfold tryDefinition at ok
  cases lexed : tokenize emit text with
  | error => rw [lexed] at ok; contradiction
  | ok b =>
    rw [lexed] at ok
    exact ⟨b.tokens, by rw [← tokenize_erase, lexed]; rfl, (tryBody_ok hb ok).1⟩

end Fast

def definitionFast (text : String) :=
  match Fast.tryDefinition (decode []) application text with
  | some d => Except.ok d
  | none => definition text

@[csimp] theorem definition_eq_fast : @definition = @definitionFast := by
  funext text
  unfold definitionFast
  split
  next d h =>
    obtain ⟨ts,lexed,parsed⟩ := Fast.tryDefinition_ok (Fast.builds_of_constant Fast.constant_app) h
    unfold definition definitionWith parseAll lex scan
    rw [lexed]
    exact parsed
  · rfl

end KoreLean.Parser
