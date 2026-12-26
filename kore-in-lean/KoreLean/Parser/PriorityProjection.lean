import KoreLean.Parser.Verbatim
import KoreLean.Proofs.Parser.Views

namespace KoreLean.Parser.PriorityProjection

/- The product reader consumes one stream. Its two projections commute with
   successful parser runs, including the unconsumed suffix. A failure of
   either projection delegates diagnostics to the ordinary reader. -/

private def emit (cs : List Char) : Except String String := do
  let _ ← decode [] cs
  let _ ← Verbatim.literal cs
  return String.ofList cs

private def decoder (raw : Bool) := if raw then Verbatim.literal else decode []

private def value (raw : Bool) (s : String) := ((decoder raw s.toList).toOption).getD ""

private def token (raw : Bool) : Token → Token
  | .literal s => .literal (value raw s)
  | .word s => .word s

private theorem emitted (raw : Bool) {cs : List Char} {s : String} (ok : emit cs = .ok s) :
    decoder raw cs = .ok (value raw s) := by
  unfold emit at ok
  obtain ⟨_, h, rest⟩ := Surface.read_ok ok
  obtain ⟨_, k, done⟩ := Surface.read_ok rest
  change Except.ok (String.ofList cs) = (Except.ok s : Except String _) at done
  cases Except.ok.inj done
  cases raw <;> simp [decoder, value, h, k, Except.toOption]

private theorem scan_project (raw : Bool) (buf : List Char) (acc : List Token) (m : Mode)
    (cs : List Char) (out : List Token) (ok : scanWith emit buf acc m cs = .ok out) :
    scanWith (decoder raw) buf (acc.map (token raw)) m cs = .ok (out.map (token raw)) := by
  have flush_eq (xs : List Char) (ts : List Token) :
      flush xs (ts.map (token raw)) = (flush xs ts).map (token raw) := by
    cases xs <;> rfl
  induction buf, acc, m, cs using scanWith.induct <;>
    rw [scanWith] at ok ⊢ <;> try contradiction
  all_goals try (cases Except.ok.inj ok; rw [List.map_reverse, flush_eq])
  all_goals try (rw [flush_eq]; exact ‹_ → _› ok)
  all_goals try (apply_assumption; exact ok)
  all_goals try assumption
  case case12 =>
    rename_i ih
    obtain ⟨s, h, tail⟩ := Surface.read_ok ok
    rw [emitted raw h]
    exact ih s tail
  all_goals
    rename_i ih
    simp only [*, ↓reduceIte] at ok ⊢
    exact ih ok

variable {α β γ δ : Type}

private abbrev Pair (α : Type) := α × α
@[inline] private def both (f : Bool → α) : Pair α := (f false, f true)
@[inline] private def pick (b : Bool) (x : Pair α) := if b then x.2 else x.1

private def Projects (b : Bool) (f : α → β) (p : P α) (q : P β) : Prop :=
  ∀ ts x tail, p.run ts = .ok (x, tail) →
    q.run (ts.map (token b)) = .ok (f x, tail.map (token b))

namespace Projects
variable {b : Bool} {f : α → β} {g : γ → δ} {p : P α} {q : P β}

private theorem bind {a : α → P γ} {c : β → P δ} (h : Projects b f p q)
    (k : ∀ x, Projects b g (a x) (c (f x))) : Projects b g (p >>= a) (q >>= c) := by
  intro ts x tail ok
  obtain ⟨y, mid, first, rest⟩ := bind_ok ok
  rw [run_after (h _ _ _ first)]
  exact k y _ _ _ rest

private theorem ret {x : α} {y : β} (h : f x = y) : Projects b f (pure x) (pure y) := by
  intro ts z tail ok
  change (Except.ok (x, ts) : Except String _) = .ok (z, tail) at ok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
  cases h
  rfl

private theorem fail (e : String) : Projects b f (throw e) q := by
  intro ts x tail ok
  contradiction

private theorem next (b : Bool) : Projects b (token b) nextToken nextToken := by
  intro ts x tail ok
  rw [next_ok ok]; rfl

private theorem input (b : Bool) : Projects b (List.map (token b)) get get := by
  intro ts x tail ok
  change (Except.ok (ts,ts) : Except String _) = .ok (x,tail) at ok
  cases Except.ok.inj ok
  rfl

private theorem look (b : Bool) (s : String) : Projects b id (atWord s) (atWord s) := by
  intro ts x tail ok
  rw [peek] at ok
  cases Except.ok.inj ok
  cases ts with
  | nil => rfl
  | cons t => cases t <;> rfl

private theorem wants (b : Bool) (s : String) : Projects b id (expect s) (expect s) := by
  intro ts x tail ok
  rw [expect_ok ok]
  exact run_expect s _

private theorem tag (b : Bool) : Projects b id word word := by
  intro ts x tail ok
  rw [word_ok ok]; rfl

private theorem identifier (b : Bool) : Projects b id ident ident := by
  intro ts x tail ok
  obtain ⟨rfl, h⟩ := ident_ok ok
  exact run_ident h _

private theorem symbolName (b : Bool) : Projects b id symbol symbol := by
  intro ts x tail ok
  obtain ⟨rfl, h⟩ := symbol_ok ok
  rw [List.map_cons, token, symbol, run_after (run_word x _), h]; rfl

private theorem items (h : Projects b f p q) (r : String) (acc : List α) (n : Nat) :
    Projects b (List.map f) (more p r acc n) (more q r (acc.map f) n) := by
  induction n generalizing acc with
  | zero => exact fail _
  | succ n ih =>
    unfold more
    apply h.bind
    intro x
    apply (look b r).bind
    intro last
    cases last with
    | true =>
      apply (wants b r).bind
      intro _
      apply ret
      simp
    | false =>
      apply (wants b ",").bind
      intro _
      exact ih (x :: acc)

private theorem group (h : Projects b f p q) (n : Nat) (l r : String) :
    Projects b (List.map f) (bracket n l r p) (bracket n l r q) := by
  unfold bracket
  apply (wants b l).bind
  intro _
  apply (look b r).bind
  intro empty
  cases empty with
  | true =>
    apply (wants b r).bind
    intro _
    exact ret rfl
  | false => exact h.items r [] n

private theorem sort (b : Bool) (n : Nat) : Projects b id (readSort n) (readSort n) := by
  induction n with
  | zero => exact fail _
  | succ n ih =>
    unfold readSort
    apply (identifier b).bind
    intro name
    apply (look b "{").bind
    intro brace
    cases brace with
    | false => exact ret rfl
    | true =>
      apply (ih.group _ _ _).bind
      intro ss
      exact ret (by simp)

end Projects

private def build (b : Bool) := if b then Verbatim.build else application

private def Stable (p : P Pat) : Prop :=
  ∀ ts x tail, p.run ts = .ok (x, tail) → ts = tail ∧ ∀ rest, p.run rest = .ok (x, rest)

private theorem stable (b : Bool) (name : String) (ss : List KSort) (ps : List Pat) :
    Stable (build b name ss ps) := by
  have normal (n sorts args) : Stable (application n sorts args) := by
    intro ts x tail ok
    obtain ⟨form, rfl⟩ := application_sound ok
    exact ⟨rfl, form.run⟩
  have fixed (p : Pat) : Stable (pure p) := by
    intro ts x tail ok
    change (Except.ok (p, ts) : Except String _) = .ok (x, tail) at ok
    cases Except.ok.inj ok
    exact ⟨rfl, fun _ => rfl⟩
  cases b
  · exact normal _ _ _
  change Stable (Verbatim.build name ss ps)
  unfold Verbatim.build
  split <;> try apply fixed
  unfold Surface.retain
  split <;> first | apply fixed | apply normal

private def applications (name : String) (ss : List KSort) (args : List (Pair Pat)) :
    P (Pair Pat) := do
  let a ← application name ss (args.map (pick false))
  let v ← Verbatim.build name ss (args.map (pick true))
  return (a,v)

private theorem applications_project (b : Bool) (name : String) (ss : List KSort)
    (args : List (Pair Pat)) :
    Projects b (pick b) (applications name ss args) (build b name ss (args.map (pick b))) := by
  intro ts p tail ok
  obtain ⟨a, mid, ha, rest⟩ := bind_ok ok
  obtain ⟨v, last, hv, done⟩ := bind_ok rest
  change (Except.ok ((a,v),last) : Except String _) = .ok (p,tail) at done
  cases Except.ok.inj done
  obtain ⟨rfl, ra⟩ := stable false name ss (args.map (pick false)) _ _ _ ha
  obtain ⟨rfl, rv⟩ := stable true name ss (args.map (pick true)) _ _ _ hv
  cases b
  · exact ra _
  · exact rv _

private def argsWith (name : String) (n : Nat) (p : P (Pair Pat)) : P (List (Pair Pat)) := do
  unless argumentShape name (← get) do throw s!"malformed arguments of '{name}'"
  bracket (n+1) "(" ")" p

private theorem shape (b : Bool) (name : String) (ts : List Token) :
    argumentShape name (ts.map (token b)) = argumentShape name ts := by
  unfold argumentShape
  split <;> try rfl
  all_goals
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases t with
      | literal => rfl
      | word w =>
        by_cases h : w = "("
        · subst w
          cases ts with
          | nil => rfl
          | cons v vs =>
            cases v <;> try rfl
            all_goals cases vs with
            | nil => rfl
            | cons z => cases z <;> simp [token] <;> split <;> simp_all
        · simp [token, h]

private theorem args_project {b : Bool} {p : P (Pair Pat)} {q : P Pat}
    (h : Projects b (pick b) p q) (name : String) (n : Nat) :
    Projects b (List.map (pick b)) (argsWith name n p) (readArguments name n q) := by
  unfold argsWith readArguments
  apply (Projects.input b).bind
  intro ts
  rw [shape]
  cases argumentShape name ts with
  | false => intro _ _ _ ok; contradiction
  | true => exact h.group _ _ _

private def patterns : Nat → P (Pair Pat)
  | 0 => throw "expected pattern"
  | n+1 => do
    match ← nextToken with
    | .literal s => return both fun b => .lit (value b s)
    | .word name =>
      if ← atWord ":" then
        expect ":"
        let (v, isSet) := extract name
        unless identOK v do throw "invalid variable name"
        let p := Pat.var ⟨v, ← readSort n, isSet⟩
        return (p,p)
      unless symbolOK name do throw s!"invalid symbol '{name}'"
      let ss ← bracket (n+1) "{" "}" (readSort n)
      let ps ← argsWith name n (patterns n)
      applications name ss ps

open Projects

private theorem patterns_project (b : Bool) (n : Nat) :
    Projects b (pick b) (patterns n) (readPatWith (build b) n) := by
  induction n with
  | zero => exact fail _
  | succ n ih =>
    unfold patterns readPatWith
    apply (Projects.next b).bind
    intro t
    cases t with
    | literal => exact ret (by cases b <;> rfl)
    | word name =>
      apply (look b ":").bind
      intro colon
      cases colon with
      | true =>
        apply (wants b ":").bind
        intro _
        change Projects b (pick b) _ (do
          let (v, isSet) := extract name
          unless identOK v do throw "invalid variable name"
          return Pat.var ⟨v, ← readSort n, isSet⟩)
        cases extract name with
        | mk v kind =>
          dsimp only
          cases identOK v with
          | false => intro _ _ _ ok; contradiction
          | true =>
            apply (sort b n).bind
            intro _
            exact ret (by cases b <;> rfl)
      | false =>
        dsimp only [token, id]
        cases symbolOK name with
        | false => intro _ _ _ ok; contradiction
        | true =>
          apply ((sort b n).group (n+1) "{" "}").bind
          intro ss
          apply (args_project ih name n).bind
          intro ps
          rw [List.map_id]
          exact applications_project b name ss ps

private def appPattern (n : Nat) (reason : String) : P (Pair Pat) := do
  let .word name ← nextToken | throw reason
  unless symbolOK name && !logicalNames.contains name do throw reason
  unless ← atWord "{" do throw reason
  let ss ← bracket (n+1) "{" "}" (readSort n)
  let ps ← bracket (n+1) "(" ")" (patterns n)
  return both fun b => .app ⟨name, ss⟩ (ps.map (pick b))

private def attributes (n : Nat) : P (List (Pair Pat)) :=
  bracket n "[" "]" (appPattern n "expected an attribute application")

private def declaration (n : Nat) (key : String) : P (Pair Sentence) := do
  let name ← symbol
  let params ← bracket n "{" "}" ident
  let args ← bracket n "(" ")" (readSort n)
  expect ":"
  let result ← readSort n
  if key == "alias" then
    expect "where"
    let lhs ← appPattern n "kk:t419-alias-sentence"
    expect ":"
    expect "="
    let rhs ← patterns n
    let a ← attributes n
    return both fun b => .aliasDecl ⟨name, params, args, result, false, a.map (pick b)⟩
      (pick b lhs) (pick b rhs)
  let a ← attributes n
  return both fun b => .symbol ⟨name, params, args, result, key == "hooked-symbol", a.map (pick b)⟩

private def readSentence (n : Nat) : P (Pair Sentence) := do
  let key ← word
  match key with
  | "import" =>
    let name ← ident
    let a ← attributes n
    return both fun b => .imports name (a.map (pick b))
  | "sort" | "hooked-sort" =>
    let name ← ident
    let params ← bracket n "{" "}" ident
    let a ← attributes n
    return both fun b => .sortDecl ⟨name, params, key == "hooked-sort", a.map (pick b)⟩
  | "symbol" | "hooked-symbol" | "alias" => declaration n key
  | "axiom" | "claim" =>
    let params ← bracket n "{" "}" ident
    let body ← patterns n
    let a ← attributes n
    return both fun b =>
      let f : Formula := ⟨params, pick b body, a.map (pick b)⟩
      if key == "axiom" then .ax f else .claim f
  | _ => throw s!"expected sentence, got '{key}'"

private def body (acc : List (Pair Sentence)) : Nat → P (List (Pair Sentence))
  | 0 => throw "missing endmodule"
  | n+1 => do
    if ← atWord "endmodule" then
      expect "endmodule"
      return acc.reverse
    let s ← readSentence n
    body (s :: acc) n

private def readModules (acc : List (Pair KModule)) : Nat → P (List (Pair KModule))
  | 0 => throw "expected module"
  | n+1 => do
    if (← get).isEmpty then return acc.reverse
    expect "module"
    let name ← ident
    let ss ← body [] n
    let a ← attributes n
    let m := both fun b => KModule.mk name (ss.map (pick b)) (a.map (pick b))
    readModules (m :: acc) n

private def definitions (n : Nat) : P (Pair Definition) := do
  let a ← attributes n
  let ms ← readModules [] n
  if ms.isEmpty then throw "expected at least one module"
  return both fun b => ⟨a.map (pick b), ms.map (pick b)⟩

private theorem app_project (b : Bool) (n : Nat) (reason : String) :
    Projects b (pick b) (appPattern n reason)
      (applicationPatternWith (readPatWith (build b)) n reason) := by
  unfold appPattern applicationPatternWith
  apply (Projects.next b).bind
  intro t
  cases t with
  | literal => intro _ _ _ ok; contradiction
  | word name =>
    dsimp only [token]
    cases (symbolOK name && !logicalNames.contains name) with
    | false => intro _ _ _ ok; contradiction
    | true =>
      apply (look b "{").bind
      intro brace
      cases brace with
      | false => intro _ _ _ ok; contradiction
      | true =>
        apply ((sort b n).group (n+1) "{" "}").bind
        intro ss
        apply ((patterns_project b n).group (n+1) "(" ")").bind
        intro ps
        rw [List.map_id]
        exact ret (by cases b <;> rfl)

private theorem attrs_project (b : Bool) (n : Nat) :
    Projects b (List.map (pick b)) (attributes n) (attrsWith (readPatWith (build b)) n) :=
  (app_project b n _).group n "[" "]"

private theorem decl_project (b : Bool) (n : Nat) (key : String) :
    Projects b (pick b) (declaration n key) (readSymbolWith (readPatWith (build b)) n key) := by
  unfold declaration readSymbolWith
  apply (symbolName b).bind
  intro name
  apply ((identifier b).group n "{" "}").bind
  intro params
  apply ((sort b n).group n "(" ")").bind
  intro tys
  apply (wants b ":").bind
  intro _
  apply (sort b n).bind
  intro result
  simp only [List.map_id]
  cases key == "alias" with
  | false =>
    apply (attrs_project b n).bind
    intro a
    exact ret (by cases b <;> rfl)
  | true =>
    apply (wants b "where").bind
    intro _
    apply (app_project b n "kk:t419-alias-sentence").bind
    intro lhs
    apply (wants b ":").bind
    intro _
    apply (wants b "=").bind
    intro _
    apply (patterns_project b n).bind
    intro rhs
    apply (attrs_project b n).bind
    intro a
    exact ret (by cases b <;> rfl)

private theorem sentence_project (b : Bool) (n : Nat) :
    Projects b (pick b) (readSentence n) (sentenceWith (readPatWith (build b)) n) := by
  unfold readSentence sentenceWith
  apply (tag b).bind
  intro key
  dsimp only [id]
  split <;> subst_vars
  · apply (identifier b).bind
    intro name
    apply (attrs_project b n).bind
    intro a
    exact ret (by cases b <;> rfl)
  all_goals try exact decl_project b n _
  all_goals try exact fail _
  all_goals
    try (apply (identifier b).bind; intro name)
    apply ((identifier b).group n "{" "}").bind
    intro params
    try (apply (patterns_project b n).bind; intro pat)
    apply (attrs_project b n).bind
    intro a
    rw [List.map_id]
    exact ret (by cases b <;> rfl)

private theorem body_project (b : Bool) (acc : List (Pair Sentence)) (n : Nat) :
    Projects b (List.map (pick b)) (body acc n)
      (sentencesWith (readPatWith (build b)) (acc.map (pick b)) n) := by
  induction n generalizing acc with
  | zero => exact fail _
  | succ n ih =>
    unfold body sentencesWith
    apply (look b "endmodule").bind
    intro done
    cases done with
    | true =>
      apply (wants b "endmodule").bind
      intro _
      exact ret (by simp)
    | false =>
      apply (sentence_project b n).bind
      intro s
      exact ih (s :: acc)

private theorem modules_project (b : Bool) (acc : List (Pair KModule)) (n : Nat) :
    Projects b (List.map (pick b)) (readModules acc n)
      (modulesWith (readPatWith (build b)) (acc.map (pick b)) n) := by
  induction n generalizing acc with
  | zero => exact fail _
  | succ n ih =>
    unfold readModules modulesWith
    apply (input b).bind
    intro ts
    rw [List.isEmpty_map]
    cases ts.isEmpty with
    | true => exact ret (by simp)
    | false =>
      apply (wants b "module").bind
      intro _
      apply (identifier b).bind
      intro name
      apply (body_project b [] n).bind
      intro ss
      apply (attrs_project b n).bind
      intro a
      cases b <;> exact ih (both (fun i => KModule.mk name (ss.map (pick i)) (a.map (pick i))) :: acc)

private theorem definitions_project (b : Bool) (n : Nat) :
    Projects b (pick b) (definitions n) (definitionBody (readPatWith (build b)) n) := by
  unfold definitions definitionBody
  apply (attrs_project b n).bind
  intro a
  apply (modules_project b [] n).bind
  intro ms
  rw [List.isEmpty_map]
  cases ms.isEmpty with
  | true => exact fail _
  | false => exact ret (by cases b <;> rfl)

private theorem parse_project (b : Bool) {ts : List Token} {ds : Pair Definition}
    (ok : parseTokens definitions ts = .ok ds) :
    parseTokens (definitionBody (readPatWith (build b))) (ts.map (token b)) = .ok (pick b ds) := by
  unfold parseTokens at ok ⊢
  obtain ⟨⟨x, tail⟩, read, done⟩ := Surface.read_ok ok
  rw [List.length_map, definitions_project b _ _ _ _ read]
  cases tail with
  | cons => contradiction
  | nil =>
    change (Except.ok x : Except String _) = .ok ds at done
    cases Except.ok.inj done
    rfl

structure Source (text : String) (test : Definition → Bool) where
  views : Except String (Surface.Views Definition)
  bit : Option Bool
  views_eq : views = Surface.definitionViews text
  bit_eq : ∀ b, bit = some b → ∃ d, Verbatim.definition text = .ok d ∧ test d = b

def ordinary (text : String) (test : Definition → Bool) : Source text test :=
  ⟨Surface.definitionViews text, none, rfl, by simp⟩

private def views (ts : List Token) (d : Definition) : Except String (Surface.Views Definition) := do
  if ts.any Surface.isAssoc then
    let retained ← parseTokens (definitionBody (readPatWith Surface.retain)) (ts.map (token false))
    return ⟨retained, .ok d⟩
  return ⟨d, .ok d⟩

private theorem views_eq {text : String} {ts : List Token} {ds : Pair Definition}
    (lexed : lexWith emit text = .ok ts) (parsed : parseTokens definitions ts = .ok ds) :
    views ts ds.1 = Surface.definitionViews text := by
  rw [lexWith_eq] at lexed
  have normal : lex text = .ok (ts.map (token false)) :=
    scan_project false [] [] .normal _ _ lexed
  have parse : parseTokens (definitionBody readPat) (ts.map (token false)) = .ok ds.1 :=
    parse_project false parsed
  have assoc : (ts.map (token false)).any Surface.isAssoc = ts.any Surface.isAssoc := by
    rw [List.any_map]
    congr 1
    funext t
    cases t <;> rfl
  unfold Surface.definitionViews Surface.views
  rw [normal]
  simp only [Bind.bind, Except.bind, parse, assoc]
  rfl

private theorem written_eq {text : String} {ts : List Token} {ds : Pair Definition}
    (lexed : lexWith emit text = .ok ts) (parsed : parseTokens definitions ts = .ok ds) :
    Except.ok ds.2 = Verbatim.definition text := by
  rw [lexWith_eq] at lexed
  have raw : Verbatim.tokens text = .ok (ts.map (token true)) :=
    scan_project true [] [] .normal _ _ lexed
  unfold Verbatim.definition
  rw [raw]
  exact (parse_project true parsed).symm

def prepare (text : String) (test : Definition → Bool) : Source text test :=
  match h : lexWith emit text with
  | .error _ => ordinary text test
  | .ok ts =>
    match k : parseTokens definitions ts with
    | .error _ => ordinary text test
    | .ok ds =>
      ⟨views ts ds.1, some (test ds.2), views_eq h k,
        fun _ hb => ⟨ds.2, (written_eq h k).symm, Option.some.inj hb⟩⟩

end KoreLean.Parser.PriorityProjection
