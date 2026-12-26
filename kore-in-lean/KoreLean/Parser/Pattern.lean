import KoreLean.Parser.Lexer
import KoreLean.Syntax

namespace KoreLean.Parser

abbrev P := StateT (List Token) (Except String)

def nextToken : P Token := do
  match ← get with
  | [] => throw "unexpected end of input"
  | t :: ts => set ts; return t

def word : P String := do
  let .word s ← nextToken | throw "expected a word"
  return s

def atWord (s : String) : P Bool := do
  return (← get).head? == some (.word s)

def expect (s : String) : P Unit := do
  let actual ← word
  unless actual == s do throw s!"expected '{s}', got '{actual}'"

private def identTail (c : Char) : Bool := c.isAlphanum || c == '\'' || c == '-'

private def reserved (s : String) : Bool :=
  ["module","endmodule","import","sort","hooked-sort","symbol","hooked-symbol",
    "axiom","claim","alias","where"].contains s

private def reservedFast (s : String) : Bool :=
  match s.utf8ByteSize with
  | 4 => s == "sort"
  | 5 => s == "axiom" || s == "claim" || s == "alias" || s == "where"
  | 6 => s == "module" || s == "import" || s == "symbol"
  | 9 => s == "endmodule"
  | 11 => s == "hooked-sort"
  | 13 => s == "hooked-symbol"
  | _ => false

@[csimp] private theorem reserved_eq_fast : @reserved = @reservedFast := by
  funext s
  apply Bool.eq_iff_iff.mpr
  simp only [reserved, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  · unfold reservedFast
    split <;> grind

private def atWordFast (s : String) : P Bool := fun ts =>
  .ok ((match ts with | .word t :: _ => t == s | _ => false), ts)

@[csimp] theorem atWord_eq_fast : @atWord = @atWordFast := by
  funext s ts
  cases ts with
  | nil => rfl
  | cons t ts => cases t <;> rfl

def identOK (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all (fun x => x.isAlphanum || x == '\'' || x == '-') &&
    !["module","endmodule","import","sort","hooked-sort","symbol","hooked-symbol",
      "axiom","claim","alias","where"].contains s

private def identSlice (s : String.Slice) : Bool :=
  match s.front? with
  | none => false
  | some c => c.isAlpha && (s.drop 1).all identTail && !reserved s.copy

private theorem identSlice_eq (s : String.Slice) : identSlice s = identOK s.copy := by
  unfold identSlice identOK
  simp only [String.Slice.front?_eq, String.Slice.all_bool_eq, String.Slice.toList_copy_drop]
  cases s.copy.toList <;> rfl

private def identFast (s : String) := identSlice s.toSlice

@[csimp] theorem identOK_eq_fast : @identOK = @identFast := by
  funext s
  simp [identFast, identSlice_eq]

def ident : P String := do
  let s ← word
  unless identOK s do throw s!"invalid identifier '{s}'"
  return s

def symbolOK (s : String) : Bool :=
  match s.toList with
  | '\\' :: cs => identOK (String.ofList cs)
  | _ => identOK s

private def symbolFast (s : String) : Bool :=
  identSlice (if s.front? == some '\\' then s.drop 1 else s.toSlice)

@[csimp] theorem symbolOK_eq_fast : @symbolOK = @symbolFast := by
  funext s
  unfold symbolOK symbolFast
  rw [String.front?_eq]
  cases h : s.toList with
  | nil => simp [identSlice_eq]
  | cons c cs =>
    by_cases hc : c = '\\'
    · subst c
      simp [identSlice_eq]
      congr 1
      apply String.toList_inj.mp
      simp [String.toList_copy_drop, h]
    · simp [hc, identSlice_eq]

def symbol : P String := do
  let s ← word
  unless symbolOK s do throw s!"invalid symbol '{s}'"
  return s

def more {α : Type} (p : P α) (stop : String) (acc : List α) : Nat → P (List α)
  | 0 => throw "unterminated list"
  | n + 1 => do
    let x ← p
    if ← atWord stop then
      expect stop
      return (x :: acc).reverse
    expect ","
    more p stop (x :: acc) n

def bracket {α : Type} (n : Nat) (l r : String) (p : P α) : P (List α) := do
  expect l
  if ← atWord r then
    expect r
    return []
  more p r [] n

def readSort : Nat → P KSort
  | 0 => throw "expected sort"
  | n + 1 => do
    let name ← ident
    if ← atWord "{" then
      return .app name (← bracket (n+1) "{" "}" (readSort n))
    return .var name

def chain (op : Pat → Pat → Pat) (unit : Pat) : List Pat → Pat
  | [] => unit
  | x :: xs => if xs.isEmpty then x else op x (chain op unit xs)

/-- Unlike t691 sugar, a matching-logic conjunction or disjunction
    has its own written sort. Keep it at arity one via the corresponding
    unit. This exposes the operand's sort obligation to ordinary P1.
    Empty and two-or-more operand forms keep their previous expansion. -/
def junction (op : Binary) (s : KSort) (unit : Pat) : List Pat → Pat
  | [p] => .bin op s p unit
  | ps => chain (Pat.bin op s) unit ps

def assoc (left : Bool) (h : Head) : List Pat → P Pat
  | [] => throw "kk:t691-assoc-chain"
  | x :: xs =>
    if left then pure (xs.foldl (fun a b => Pat.app h [a,b]) x)
    else pure (chain (fun a b => Pat.app h [a,b]) x (x :: xs))

def logicalNames : List String :=
  ["\\top","\\bottom","\\not","\\and","\\or","\\implies","\\iff","\\exists","\\forall",
   "\\mu","\\nu","\\ceil","\\floor","\\equals","\\in","\\next","\\rewrites","\\dv",
   "\\left-assoc","\\right-assoc"]

def application (name : String) (ss : List KSort) (args : List Pat) : P Pat := do
  match name, ss, args with
  | "\\top", [s], [] => return .top s
  | "\\bottom", [s], [] => return .bot s
  | "\\not", [s], [p] => return .un .neg s p
  | "\\next", [s], [p] => return .un .next s p
  | "\\and", [s], ps => return junction .conj s (.top s) ps
  | "\\or", [s], ps => return junction .disj s (.bot s) ps
  | "\\implies", [s], [p,q] => return .bin .imp s p q
  | "\\iff", [s], [p,q] => return .bin .iff s p q
  | "\\rewrites", [s], [p,q] => return .bin .rewrites s p q
  | "\\exists", [s], [.var x,p] =>
    if x.isSet then throw "expected an element variable"
    return .bind .ex s x p
  | "\\forall", [s], [.var x,p] =>
    if x.isSet then throw "expected an element variable"
    return .bind .all s x p
  | "\\mu", [], [.var x,p] =>
    unless x.isSet do throw "expected a set variable"
    return .bind .mu x.ty x p
  | "\\nu", [], [.var x,p] =>
    unless x.isSet do throw "expected a set variable"
    return .bind .nu x.ty x p
  | "\\ceil", [a,s], [p] => return .test .ceil a s p
  | "\\floor", [a,s], [p] => return .test .floor a s p
  | "\\equals", [a,s], [p,q] => return .cmp .eq a s p q
  | "\\in", [a,s], [p,q] => return .cmp .mem a s p q
  | "\\dv", [s], [.lit t] => return .dv s t
  | "\\left-assoc", [], [.app h ps] => assoc true h ps
  | "\\right-assoc", [], [.app h ps] => assoc false h ps
  | _, _, _ =>
    if logicalNames.contains name then throw s!"malformed connective '{name}'"
    return .app ⟨name, ss⟩ args

theorem application_symbol {name : String} (ordinary : logicalNames.contains name = false)
    (ss : List KSort) (args : List Pat) :
    application name ss args = pure (.app ⟨name, ss⟩ args) := by
  unfold application
  split
  all_goals first
    | simp only [ordinary, Bool.false_eq_true, ite_false] <;> rfl
    | subst_vars; exfalso; revert ordinary; decide

theorem ordinary_of_front {name : String} (h : name.front? ≠ some '\\') :
    logicalNames.contains name = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  apply h
  simp only [logicalNames, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private def applicationFast (name : String) (ss : List KSort) (args : List Pat) : P Pat :=
  if name.front? == some '\\' then application name ss args
  else pure (.app ⟨name, ss⟩ args)

@[csimp] theorem application_eq_fast : @application = @applicationFast := by
  funext name ss args
  unfold applicationFast
  split
  · rfl
  next h => exact application_symbol (ordinary_of_front (by simpa using h)) _ _

/-- Some argument positions require a specific written production.
    Inspect these before singleton and associative sugar lose their outer head. -/
def argumentShape (name : String) (ts : List Token) : Bool :=
  match name with
  | "\\dv" => match ts with
    | .word "(" :: .literal _ :: _ => true
    | _ => false
  | "\\exists" | "\\forall" | "\\mu" | "\\nu" => match ts with
    | .word "(" :: .word _ :: .word ":" :: _ => true
    | _ => false
  | "\\left-assoc" | "\\right-assoc" => match ts with
    | .word "(" :: .word n :: .word "{" :: _ => !logicalNames.contains n
    | _ => false
  | _ => true

def readArguments (name : String) (n : Nat) (p : P Pat) : P (List Pat) := do
  unless argumentShape name (← get) do throw s!"malformed arguments of '{name}'"
  bracket (n+1) "(" ")" p

def variableName (name : String) : String × Bool :=
  match name.toList with
  | '@' :: cs => (String.ofList cs, true)
  | _ => (name, false)

private def variableNameFast (name : String) : String × Bool :=
  if name.front? == some '@' then ((name.drop 1).copy, true) else (name, false)

@[csimp] theorem variableName_eq_fast : @variableName = @variableNameFast := by
  funext name
  unfold variableName variableNameFast
  rw [String.front?_eq]
  cases h : name.toList with
  | nil => rfl
  | cons c cs =>
    by_cases hc : c = '@'
    · subst c
      simp
      apply String.toList_inj.mp
      simp [String.toList_copy_drop, h]
    · simp [hc]
/-- A callback selects how a written application enters the result.
    The ordinary parser desugars here. Surface validation can retain
    selected heads without a second implementation of the grammar. -/
def readPatWith (build : String → List KSort → List Pat → P Pat) : Nat → P Pat
  | 0 => throw "expected pattern"
  | n + 1 => do
    match ← nextToken with
    | .literal s => return .lit s
    | .word name =>
      if ← atWord ":" then
        expect ":"
        let (v, isSet) := variableName name
        unless identOK v do throw "invalid variable name"
        return .var ⟨v, ← readSort n, isSet⟩
      unless symbolOK name do throw s!"invalid symbol '{name}'"
      let ss ← bracket (n+1) "{" "}" (readSort n)
      let ps ← readArguments name n (readPatWith build n)
      build name ss ps

abbrev readPat (n : Nat) := readPatWith application n

/-- Every recursive descent consumes at least one token. This bound comes
    from the input itself and is independent of the evaluator's budget. -/
def parseTokens {α : Type} (p : Nat → P α) (tokens : List Token) : Except String α := do
  let (x, tail) ← (p (tokens.length + 1)).run tokens
  unless tail.isEmpty do throw "unexpected trailing tokens"
  return x

def parseAll {α : Type} (p : Nat → P α) (text : String) : Except String α := do
  parseTokens p (← lex text)

def pattern (text : String) := parseAll readPat text

namespace Surface

/-- Keep t691 sugar in the *written* tree, even at zero or one operand.
    These applications of reserved words must never enter model semantics.
    Ordinary parsing, including the shape check on the inner application,
    is shared. A separate call to the normal parser constructs every Request. -/
def retain (name : String) (ss : List KSort) (args : List Pat) : P Pat :=
  match name, ss, args with
  | "\\left-assoc", [], [.app h ps] => pure (.app ⟨name, []⟩ [.app h ps])
  | "\\right-assoc", [], [.app h ps] => pure (.app ⟨name, []⟩ [.app h ps])
  | _, _, _ => application name ss args

structure Chain where
  head : Head
  operands : List Pat

def chain? : Pat → Option Chain
  | .app ⟨"\\left-assoc", []⟩ [.app h ps]
  | .app ⟨"\\right-assoc", []⟩ [.app h ps] => some ⟨h, ps⟩
  | _ => none

def chains : Pat → List Chain :=
  Pat.fold fun p children => (chain? p).toList ++ children.flatten

end Surface

namespace Fast

inductive Result (α : Type) where
  | fail
  | ok (x : α) (next : Nat)

def Read (α : Type) := TokenBuffer → Nat → Result α

instance : Monad Read where
  pure x := fun _ i => .ok x i
  bind p f := fun b i =>
    match p b i with
    | .fail => .fail
    | .ok x j => f x b j

variable {α β : Type}

@[inline] def fail : Read α := fun _ _ => .fail

def remaining (b : TokenBuffer) (i : Nat) := b.tokens.drop i

def Sim (fast : Read α) (p : P α) (good : α → Prop := fun _ => True) : Prop :=
  ∀ b i x j, i ≤ b.items.size → fast b i = .ok x j →
    p.run (remaining b i) = .ok (x, remaining b j) ∧ j ≤ b.items.size ∧ good x

namespace Sim

variable {fast : Read α} {p : P α} {good : α → Prop} {post : β → Prop}

theorem bind {f : α → Read β} {g : α → P β} (first : Sim fast p good)
    (next : ∀ x, good x → Sim (f x) (g x) post) :
    Sim (fast >>= f) (p >>= g) post := by
  intro b i y k hi ok
  change (match fast b i with | .fail => Result.fail | .ok x j => f x b j) = _ at ok
  cases h : fast b i with
  | fail => rw [h] at ok; contradiction
  | ok x j =>
    rw [h] at ok
    obtain ⟨read, hj, hx⟩ := first b i x j hi h
    obtain ⟨done, hk, hy⟩ := next x hx b j y k hj ok
    refine ⟨?_, hk, hy⟩
    change (p.run _ >>= fun a => (g a.1).run a.2) = _
    rw [read]
    exact done

theorem returns (x : α) (hx : good x) : Sim (pure x) (pure x) good := by
  intro b i y j hi ok
  change Result.ok x i = .ok y j at ok
  cases ok
  exact ⟨rfl, hi, hx⟩

theorem ret (x : α) : Sim (pure x) (pure x) := returns x trivial

theorem rejects (p : P α) : Sim fail p good := by
  intro b i y j hi ok
  contradiction

end Sim

private theorem head_eq (b : TokenBuffer) (i : Nat) :
    (remaining b i).head? = b.items[i]?.map FastToken.erase := by
  simp [remaining, TokenBuffer.tokens, List.head?_drop]

private theorem cons_eq {b : TokenBuffer} {i : Nat} {t : FastToken}
    (h : b.items[i]? = some t) : remaining b i = t.erase :: remaining b (i+1) := by
  have he := head_eq b i
  rw [h, Option.map_some] at he
  have ht : remaining b (i+1) = (remaining b i).tail := by simp [remaining]
  rw [ht]
  cases hrem : remaining b i <;> simp_all

@[inline] def token : Read Token := fun b i =>
  match b.items[i]? with
  | some t => .ok t.erase (i+1)
  | none => .fail

theorem token_sim : Sim token nextToken := by
  intro b i x j _ ok
  unfold token at ok
  split at ok
  next t h =>
    cases ok
    rw [cons_eq h]
    exact ⟨rfl, Nat.succ_le_of_lt (Array.getElem?_eq_some_iff.mp h).choose, trivial⟩
  · contradiction

@[inline] private def isWord (t : FastToken) (s : String) : Bool :=
  match t.erase with
  | .word w => w == s
  | .literal _ => false

@[inline] def look (s : String) : Read Bool := fun b i =>
  .ok (match b.items[i]? with
    | some t => isWord t s
    | _ => false) i

theorem look_sim (s : String) : Sim (look s) (atWord s) := by
  intro b i x j hi ok
  unfold look at ok
  cases ok
  refine ⟨?_, hi, trivial⟩
  change Except.ok ((remaining b i).head? == some (.word s), remaining b i) = _
  rw [head_eq]
  cases b.items[i]? with
  | none => rfl
  | some t => cases t <;> rfl

@[inline] def want (s : String) : Read Unit := fun b i =>
  match b.items[i]? with
  | some t => if isWord t s then .ok () (i+1) else .fail
  | none => .fail

theorem want_sim (s : String) : Sim (want s) (expect s) := by
  intro b i x j _ ok
  unfold want at ok
  split at ok
  next t h =>
    split at ok
    next yes =>
      cases ok
      rw [cons_eq h]
      refine ⟨?_, Nat.succ_le_of_lt (Array.getElem?_eq_some_iff.mp h).choose, trivial⟩
      unfold isWord at yes
      cases ht : t.erase with
      | literal => rw [ht] at yes; contradiction
      | word w =>
        rw [ht] at yes
        change (w == s) = true at yes
        change (if (w == s) then (pure () : P Unit) else throw _) (remaining b (i+1)) = _
        rw [yes]
        rfl
    · contradiction
  · contradiction

@[inline] def readWord : Read String := do
  let .word w ← token | fail
  return w

theorem word_sim : Sim readWord word := by
  apply token_sim.bind
  intro t _
  cases t
  · exact Sim.ret _
  · exact Sim.rejects _

@[inline] def name : Read String := do
  let w ← readWord
  unless identOK w do fail
  return w

theorem name_sim : Sim name ident := by
  apply word_sim.bind
  intro s _
  cases identOK s
  · exact Sim.rejects _
  · exact Sim.ret _

def All (good : α → Prop) (xs : List α) := ∀ x ∈ xs, good x

@[specialize] def items (read : Read α) (stop : String) (acc : List α) : Nat → Read (List α)
  | 0 => fail
  | n+1 => do
    let x ← read
    if ← look stop then
      want stop
      return (x :: acc).reverse
    want ","
    items read stop (x :: acc) n

@[inline] def group (n : Nat) (l r : String) (read : Read α) : Read (List α) := do
  want l
  if ← look r then
    want r
    return []
  items read r [] n

theorem Sim.items_ok {r : Read α} {p : P α} {good : α → Prop} (item : Sim r p good)
    (stop : String) (acc : List α) (n : Nat) (ha : All good acc) :
    Sim (items r stop acc n) (more p stop acc n) (All good) := by
  induction n generalizing acc with
  | zero => exact rejects _
  | succ n ih =>
    rw [items, more]
    apply item.bind
    intro x hx
    have next : All good (x :: acc) := List.forall_mem_cons.mpr ⟨hx, ha⟩
    apply (look_sim stop).bind
    intro last _
    cases last
    · apply (want_sim ",").bind
      exact fun _ _ => ih _ next
    · apply (want_sim stop).bind
      intro _ _
      exact returns _ (fun y hy => next y (List.mem_reverse.mp hy))

theorem Sim.group_ok {r : Read α} {p : P α} {good : α → Prop} (item : Sim r p good)
    (n : Nat) (l r' : String) :
    Sim (group n l r' r) (bracket n l r' p) (All good) := by
  apply (want_sim l).bind
  intro _ _
  apply (look_sim r').bind
  intro last _
  cases last
  · exact item.items_ok _ _ _ (by simp [All])
  · apply (want_sim r').bind
    exact fun _ _ => returns _ (by simp [All])

def sort : Nat → Read KSort
  | 0 => fail
  | n+1 => do
    let w ← name
    if ← look "{" then
      return .app w (← group (n+1) "{" "}" (sort n))
    return .var w

theorem sort_sim (n : Nat) : Sim (sort n) (readSort n) := by
  induction n with
  | zero => exact Sim.rejects _
  | succ n ih =>
    rw [sort, readSort]
    apply name_sim.bind
    intro w _
    apply (look_sim "{").bind
    intro app _
    cases app
    · exact Sim.ret _
    · apply (ih.group_ok _ _ _).bind
      exact fun _ _ => Sim.ret _

private def few (b : TokenBuffer) (i : Nat) : Nat → List Token
  | 0 => []
  | n+1 => match b.items[i]? with
    | some t => t.erase :: few b (i+1) n
    | none => []

private theorem few_eq (b : TokenBuffer) (i n : Nat) :
    few b i n = (remaining b i).take n := by
  induction n generalizing i with
  | zero => simp [few]
  | succ n ih =>
    rw [few]
    split
    next t h => rw [cons_eq h, ih, List.take_succ_cons]
    next h =>
      have := head_eq b i
      rw [h, Option.map_none, List.head?_eq_none_iff] at this
      simp [this]

private theorem shape_prefix (w : String) (ts : List Token) :
    argumentShape w (ts.take 3) = argumentShape w ts := by
  rcases ts with _|⟨t, _|⟨u, _|⟨v, vs⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp only [List.take_succ_cons, List.take_zero]
    unfold argumentShape
    split <;> try rfl
    all_goals split <;> first | rfl | (split <;> grind)

@[inline] def shape (w : String) (b : TokenBuffer) (i : Nat) : Bool :=
  if w.front? == some '\\' then argumentShape w (few b i 3) else true

theorem shape_eq (w : String) (b : TokenBuffer) (i : Nat) :
    shape w b i = argumentShape w (remaining b i) := by
  unfold shape
  split
  · rw [few_eq, shape_prefix]
  · unfold argumentShape
    split <;> first | rfl | subst_vars; contradiction

@[inline] def arguments (w : String) (n : Nat) (read : Read Pat) : Read (List Pat) :=
  fun b i => if shape w b i then group (n+1) "(" ")" read b i else .fail

theorem Sim.args {r : Read Pat} {p : P Pat} {good : Pat → Prop} (item : Sim r p good)
    (w : String) (n : Nat) :
    Sim (arguments w n r) (readArguments w n p) (All good) := by
  intro b i x j hi ok
  unfold arguments at ok
  rw [shape_eq] at ok
  split at ok
  next h =>
    change (if argumentShape w (remaining b i) then bracket (n+1) "(" ")" p
      else throw s!"malformed arguments of '{w}'").run (remaining b i) = _ ∧ _
    rw [h]
    exact item.group_ok _ _ _ b i x j hi ok
  · contradiction

abbrev Build := String → List KSort → List Pat → P Pat

def Safe (plain : Bool) (p : Pat) : Prop := plain = true → Surface.chains p = []

def Builds (build spec : Build) (plain : Bool) : Prop :=
  ∀ w ss args p tail, All (Safe plain) args →
    build w ss args [] = .ok (p, tail) → spec w ss args = pure p ∧ Safe plain p

private theorem noChains (w : String) (ss : List KSort) (args : List Pat)
    (ordinary : logicalNames.contains w = false) (good : All (Safe true) args) :
    Surface.chains (.app ⟨w,ss⟩ args) = [] := by
  have no : Surface.chain? (.app ⟨w,ss⟩ args) = none := by
    unfold Surface.chain?
    split <;> first | rfl | (rename_i eq; cases eq; contradiction)
  unfold Surface.chains
  rw [Pat.fold, no]
  change (Pat.foldList _ args).flatten = []
  clear no
  induction args with
  | nil => rfl
  | cons p ps ih =>
    rw [Pat.foldList, List.flatten_cons, show Pat.fold _ p = [] from good p (.head _) rfl]
    exact ih (fun q h => good q (.tail _ h))

private theorem chain_ok (op : Binary) (s : KSort) (unit : Pat) (hu : Surface.chains unit = [])
    (ps : List Pat) (h : All (Safe true) ps) :
    Surface.chains (chain (Pat.bin op s) unit ps) = [] := by
  induction ps with
  | nil => exact hu
  | cons p ps ih =>
    have hp := h p (.head _) rfl
    have ht := ih (fun q mem => h q (.tail _ mem))
    rw [chain]
    split
    · exact hp
    · simp only [Surface.chains, Pat.fold, Surface.chain?, Option.toList_none, List.nil_append,
        List.flatten_cons, List.flatten_nil] at hp ht ⊢
      simp [hp, ht]

private theorem junction_ok (op : Binary) (s : KSort) (unit : Pat) (hu : Surface.chains unit = [])
    (ps : List Pat) (h : All (Safe true) ps) :
    Surface.chains (junction op s unit ps) = [] := by
  unfold junction
  split
  next p =>
    have hp := h p (.head _) rfl
    simp [Surface.chains, Pat.fold, Surface.chain?] at hp hu ⊢
    simp [hp, hu]
  · exact chain_ok op s unit hu ps h

def normal (w : String) (ss : List KSort) (ps : List Pat) : P Pat :=
  if Surface.isAssoc (.word w) then throw "associative syntax"
  else application w ss ps

private theorem pure_ok {v p : Pat} {tail : List Token}
    (ok : (pure v : P Pat) [] = .ok (p,tail)) : v = p := (Prod.mk.inj (Except.ok.inj ok)).1

theorem normal_ok : Builds normal application true := by
  intro w ss args p tail good ok
  unfold normal at ok
  split at ok
  · contradiction
  next plain =>
    unfold application at ok ⊢
    split at ok <;> subst_vars
    all_goals try contradiction
    all_goals try split at ok <;> try contradiction
    all_goals try
      rename_i x _
      cases h : x.isSet <;> rw [h] at ok <;> try contradiction
    all_goals
      obtain rfl := pure_ok ok
      constructor
      · simp_all only [↓reduceIte] <;> rfl
      · intro _
        first
        | exact junction_ok _ _ _ rfl _ good
        | exact noChains _ _ _ (Bool.eq_false_iff.mpr (by assumption)) good
        | simp [All, Safe, Surface.chains, Pat.fold, Surface.chain?] at good ⊢ <;> grind


def make (build : Build) (w : String) (ss : List KSort) (ps : List Pat) : Read Pat :=
  fun _ i => match build w ss ps [] with
  | .ok (p,_) => .ok p i
  | .error _ => .fail

theorem make_sim {build spec : Build} {plain : Bool} (hb : Builds build spec plain)
    (w : String) (ss : List KSort) (ps : List Pat) (good : All (Safe plain) ps) :
    Sim (make build w ss ps) (spec w ss ps) (Safe plain) := by
  intro b i x j hi ok
  unfold make at ok
  split at ok
  next p tail h =>
    cases ok
    obtain ⟨eq, safe⟩ := hb w ss ps _ tail good h
    rw [eq]
    exact ⟨rfl, hi, safe⟩
  · contradiction

def pat (build : Build) : Nat → Read Pat
  | 0 => fail
  | n+1 => do
    match ← token with
    | .literal s => return .lit s
    | .word w =>
      if ← look ":" then
        want ":"
        let (v, kind) := variableName w
        unless identOK v do fail
        return .var ⟨v, ← sort n, kind⟩
      unless symbolOK w do fail
      let ss ← group (n+1) "{" "}" (sort n)
      let ps ← arguments w n (pat build n)
      make build w ss ps

theorem pat_sim {build spec : Build} {plain : Bool}
    (hb : Builds build spec plain)
    (n : Nat) :
    Sim (pat build n) (readPatWith spec n) (Safe plain) := by
  induction n with
  | zero => exact Sim.rejects _
  | succ n ih =>
    rw [pat, readPatWith]
    apply token_sim.bind
    intro t _
    cases t with
    | literal s => exact Sim.returns _ (fun _ => rfl)
    | word w =>
      apply (look_sim ":").bind
      intro colon _
      cases colon
      · cases symbolOK w
        · exact Sim.rejects _
        · apply ((sort_sim n).group_ok _ _ _).bind
          intro ss _
          apply (ih.args _ _).bind
          intro ps hp
          exact make_sim hb w ss ps hp
      · apply (want_sim ":").bind
        intro _ _
        cases variableName w with
        | mk v kind =>
          dsimp only
          cases identOK v
          · exact Sim.rejects _
          · apply (sort_sim n).bind
            exact fun _ _ => Sim.returns _ (fun _ => rfl)

end Fast
end KoreLean.Parser
