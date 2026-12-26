import KoreLean.Parser.Verbatim
import KoreLean.Proofs.Parser.Views

namespace KoreLean.Parser.PriorityProjection

/- The product reader consumes one stream. Its projections commute with
   successful parser runs, including the unconsumed suffix. A failure of
   any projection delegates diagnostics to the ordinary reader. -/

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

private inductive View where
  | normal | retained | verbatim

private def View.raw : View → Bool
  | .verbatim => true
  | _ => false

/-- A missing variant shares the base subtree. Only spelling and
    connective differences need to propagate up the pattern. -/
private structure Bundle (α : Type) where
  base : α
  retained : Option α
  verbatim : Option α

@[inline] private def bundle (f : View → α) : Bundle α :=
  ⟨f .normal, some (f .retained), some (f .verbatim)⟩

@[inline] private def pick (b : View) (x : Bundle α) : α :=
  match b with
  | .normal => x.base
  | .retained => x.retained.getD x.base
  | .verbatim => x.verbatim.getD x.base

private def Projects (b : View) (f : α → β) (p : Fast.Read α) (q : P β) : Prop :=
  ∀ buf i x j, i ≤ buf.items.size → p buf i = .ok x j →
    q.run ((Fast.remaining buf i).map (token b.raw)) =
      .ok (f x, (Fast.remaining buf j).map (token b.raw)) ∧ j ≤ buf.items.size

namespace Projects
variable {b : View} {f : α → β} {g : γ → δ} {p : Fast.Read α} {q : P β}

private theorem bind {a : α → Fast.Read γ} {c : β → P δ} (h : Projects b f p q)
    (k : ∀ x, Projects b g (a x) (c (f x))) : Projects b g (p >>= a) (q >>= c) := by
  intro buf i x j hi ok
  change (match p buf i with | .fail => Fast.Result.fail | .ok y l => a y buf l) = _ at ok
  cases first : p buf i with
  | fail => rw [first] at ok; contradiction
  | ok y l =>
    rw [first] at ok
    obtain ⟨read, hl⟩ := h _ _ _ _ hi first
    rw [run_after read]
    exact k y _ _ _ _ hl ok

private theorem ret {x : α} {y : β} (h : f x = y) : Projects b f (pure x) (pure y) := by
  intro buf i z j hi ok
  change Fast.Result.ok x i = .ok z j at ok
  cases ok
  cases h
  exact ⟨rfl,hi⟩

private theorem fail : Projects b f Fast.fail q := by
  intro buf i x j _ ok
  contradiction

private theorem lift {spec : P α} (sim : Fast.Sim p spec)
    (h : ∀ ts x tail, spec.run ts = .ok (x, tail) →
      q.run (ts.map (token b.raw)) = .ok (f x, tail.map (token b.raw))) :
    Projects b f p q := by
  intro buf i x j hi ok
  obtain ⟨run,hj,_⟩ := sim _ _ _ _ hi ok
  exact ⟨h _ _ _ run,hj⟩

private theorem next (b : View) : Projects b (token b.raw) Fast.token nextToken := by
  apply lift Fast.token_sim
  intro ts x tail ok
  rw [next_ok ok]; rfl

private theorem empty {a : Bool → Fast.Read α} {c : List Token → P β}
    (k : ∀ ts : List Token, Projects b f (a ts.isEmpty) (c ts)) :
    Projects b f (Fast.empty >>= a) (get >>= c) := by
  intro buf i x j hi ok
  let ts := (Fast.remaining buf i).map (token b.raw)
  have eq : ts.isEmpty = decide (buf.items.size ≤ i) := by
    apply Bool.eq_iff_iff.mpr
    simp [ts, List.isEmpty_iff, Fast.remaining, TokenBuffer.tokens]
  apply k ts buf i x j hi
  rw [eq]
  exact ok

private theorem look (b : View) (s : String) : Projects b id (Fast.look s) (atWord s) := by
  apply lift (Fast.look_sim s)
  intro ts x tail ok
  rw [peek] at ok
  cases Except.ok.inj ok
  cases ts with
  | nil => rfl
  | cons t => cases t <;> rfl

private theorem wants (b : View) (s : String) : Projects b id (Fast.want s) (expect s) := by
  apply lift (Fast.want_sim s)
  intro ts x tail ok
  rw [expect_ok ok]
  exact run_expect s _

private theorem tag (b : View) : Projects b id Fast.readWord word := by
  apply lift Fast.word_sim
  intro ts x tail ok
  rw [word_ok ok]; rfl

private theorem identifier (b : View) : Projects b id Fast.name ident := by
  apply lift Fast.name_sim
  intro ts x tail ok
  obtain ⟨rfl, h⟩ := ident_ok ok
  exact run_ident h _

private theorem symbolName (b : View) : Projects b id Fast.symbolName symbol := by
  apply lift Fast.symbol_sim
  intro ts x tail ok
  obtain ⟨rfl, h⟩ := symbol_ok ok
  rw [List.map_cons, token, symbol, run_after (run_word x _), h]; rfl

private theorem items (h : Projects b f p q) (r : String) (acc : List α) (n : Nat) :
    Projects b (List.map f) (Fast.items p r acc n) (more q r (acc.map f) n) := by
  induction n generalizing acc with
  | zero => exact fail
  | succ n ih =>
    unfold Fast.items more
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
    Projects b (List.map f) (Fast.group n l r p) (bracket n l r q) := by
  unfold Fast.group bracket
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

private theorem sort (b : View) (n : Nat) : Projects b id (Fast.sort n) (readSort n) := by
  induction n with
  | zero => exact fail
  | succ n ih =>
    unfold Fast.sort readSort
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

private def build : View → Fast.Build
  | .normal => application
  | .retained => Surface.retain
  | .verbatim => Verbatim.build

private theorem constant (b : View) (w : String) (ss : List KSort) (ps : List Pat) :
    Fast.Constant (build b w ss ps) := by
  cases b
  · exact Fast.constant_app w ss ps
  · exact Fast.constant_retain _ _ _
  · simp only [build, Verbatim.build]
    split <;> first | exact Fast.constant_pure _ | exact Fast.constant_retain _ _ _

private def applyView (b : View) (w : String) (ss : List KSort) (args : List (Bundle Pat)) :
    Option Pat :=
  (build b w ss (args.map (pick b)) []).toOption.map Prod.fst

private def applications (w : String) (ss : List KSort) (args : List (Bundle Pat)) :
    Option (Bundle Pat) := do
  let p ← applyView .normal w ss args
  let r ← (if Surface.isAssoc (.word w) || args.any (·.retained.isSome) then
      some <$> applyView .retained w ss args
    else some none)
  let v ← (if w.front? == some '\\' || args.any (·.verbatim.isSome) then
      some <$> applyView .verbatim w ss args
    else some none)
  return ⟨p,r,v⟩

private theorem unchanged (ps : List (Bundle Pat)) (f : Bundle Pat → Option Pat)
    (h : ps.any (fun a => (f a).isSome) = false) :
    ps.map (fun a => (f a).getD a.base) = ps.map Bundle.base := by
  apply List.map_congr_left
  intro a ha
  have := List.any_eq_false.mp h a ha
  cases e : f a <;> simp_all

private theorem applications_ok (b : View) (w : String) (ss : List KSort)
    (args : List (Bundle Pat)) {ps : Bundle Pat} (ok : applications w ss args = some ps) :
    applyView b w ss args = some (pick b ps) := by
  unfold applications at ok
  obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r, hr, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨v, hv, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  cases b
  · exact hp
  · split at hr
    · obtain ⟨_, eq, rfl⟩ := Option.map_eq_some_iff.mp hr
      exact eq
    next h =>
      cases hr
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
      unfold applyView at hp ⊢
      have same : args.map (pick .retained) = args.map (pick .normal) :=
        unchanged args Bundle.retained h.2
      have app (xs : List Pat) : Surface.retain w ss xs = application w ss xs := by
        unfold Surface.retain
        split <;> first | rfl | subst_vars; cases h.1
      rw [same, build, app]
      exact hp
  · split at hv
    · obtain ⟨_, eq, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact eq
    next h =>
      cases hv
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
      have front : w.front? ≠ some '\\' := by simpa using h.1
      unfold applyView at hp ⊢
      have same : args.map (pick .verbatim) = args.map (pick .normal) :=
        unchanged args Bundle.verbatim h.2
      have app (xs : List Pat) : Verbatim.build w ss xs = application w ss xs := by
        unfold Verbatim.build
        split <;> try (subst_vars; contradiction)
        unfold Surface.retain
        split <;> first | rfl | subst_vars; contradiction
      rw [same, build, app]
      exact hp

private def make (w : String) (ss : List KSort) (args : List (Bundle Pat)) :
    Fast.Read (Bundle Pat) := fun _ i =>
  match applications w ss args with
  | some p => .ok p i
  | none => .fail

private theorem applications_project (b : View) (w : String) (ss : List KSort)
    (args : List (Bundle Pat)) :
    Projects b (pick b) (make w ss args) (build b w ss (args.map (pick b))) := by
  intro buf i x j hi ok
  unfold make at ok
  split at ok
  next ps h =>
    cases ok
    have run := applications_ok b w ss args h
    unfold applyView at run
    obtain ⟨⟨p,tail⟩, got, eq⟩ := Option.map_eq_some_iff.mp run
    cases e : build b w ss (args.map (pick b)) [] with
    | error => rw [e] at got; contradiction
    | ok pair =>
      rw [e] at got
      cases got
      rw [constant b w ss _ p tail e]
      change p = _ at eq
      rw [eq]
      exact ⟨rfl, hi⟩
  · contradiction

private def argsWith (name : String) (n : Nat) (p : Fast.Read (Bundle Pat)) :
    Fast.Read (List (Bundle Pat)) := fun buf i =>
  if Fast.shape name buf i then Fast.group (n+1) "(" ")" p buf i else .fail

private theorem shape (b : View) (name : String) (ts : List Token) :
    argumentShape name (ts.map (token b.raw)) = argumentShape name ts := by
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

private theorem args_project {b : View} {p : Fast.Read (Bundle Pat)} {q : P Pat}
    (h : Projects b (pick b) p q) (name : String) (n : Nat) :
    Projects b (List.map (pick b)) (argsWith name n p) (readArguments name n q) := by
  intro buf i x j hi ok
  unfold argsWith at ok
  rw [Fast.shape_eq] at ok
  change (if argumentShape name ((Fast.remaining buf i).map (token b.raw)) then
    bracket (n+1) "(" ")" q else throw s!"malformed arguments of '{name}'").run _ = _ ∧ _
  rw [shape]
  split at ok
  next hyes =>
    rw [hyes]
    exact h.group _ _ _ _ _ _ _ hi ok
  · contradiction

private def patterns : Nat → Fast.Read (Bundle Pat)
  | 0 => Fast.fail
  | n+1 => do
    match ← Fast.token with
    | .literal s => return ⟨.lit (value false s), none, some (.lit (value true s))⟩
    | .word name =>
      if ← Fast.look ":" then
        Fast.want ":"
        let (v, isSet) := variableName name
        unless identOK v do Fast.fail
        let p := Pat.var ⟨v, ← Fast.sort n, isSet⟩
        return ⟨p,none,none⟩
      unless symbolOK name do Fast.fail
      let ss ← Fast.group (n+1) "{" "}" (Fast.sort n)
      let ps ← argsWith name n (patterns n)
      make name ss ps

open Projects

private theorem patterns_project (b : View) (n : Nat) :
    Projects b (pick b) (patterns n) (readPatWith (build b) n) := by
  induction n with
  | zero => exact fail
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
          let (v, isSet) := variableName name
          unless identOK v do throw "invalid variable name"
          return Pat.var ⟨v, ← readSort n, isSet⟩)
        cases variableName name with
        | mk v kind =>
          dsimp only
          cases identOK v with
          | false => exact fail
          | true =>
            apply (sort b n).bind
            intro _
            exact ret (by cases b <;> rfl)
      | false =>
        dsimp only [token, id]
        cases symbolOK name with
        | false => exact fail
        | true =>
          apply ((sort b n).group (n+1) "{" "}").bind
          intro ss
          apply (args_project ih name n).bind
          intro ps
          rw [List.map_id]
          exact applications_project b name ss ps

private def appPattern (n : Nat) : Fast.Read (Bundle Pat) := do
  let .word name ← Fast.token | Fast.fail
  unless symbolOK name && Fast.ordinary name do Fast.fail
  unless ← Fast.look "{" do Fast.fail
  let ss ← Fast.group (n+1) "{" "}" (Fast.sort n)
  let ps ← Fast.group (n+1) "(" ")" (patterns n)
  return bundle fun b => .app ⟨name, ss⟩ (ps.map (pick b))

private def attributes (n : Nat) : Fast.Read (List (Bundle Pat)) :=
  Fast.group n "[" "]" (appPattern n)

private def declaration (n : Nat) (key : String) : Fast.Read (Bundle Sentence) := do
  let name ← Fast.symbolName
  let params ← Fast.group n "{" "}" Fast.name
  let args ← Fast.group n "(" ")" (Fast.sort n)
  Fast.want ":"
  let result ← Fast.sort n
  if key == "alias" then
    Fast.want "where"
    let lhs ← appPattern n
    Fast.want ":"
    Fast.want "="
    let rhs ← patterns n
    let a ← attributes n
    return bundle fun b => .aliasDecl ⟨name, params, args, result, false, a.map (pick b)⟩
      (pick b lhs) (pick b rhs)
  let a ← attributes n
  return bundle fun b => .symbol ⟨name, params, args, result, key == "hooked-symbol", a.map (pick b)⟩

private def readSentence (n : Nat) : Fast.Read (Bundle Sentence) := do
  let key ← Fast.readWord
  match key with
  | "import" =>
    let name ← Fast.name
    let a ← attributes n
    return bundle fun b => .imports name (a.map (pick b))
  | "sort" | "hooked-sort" =>
    let name ← Fast.name
    let params ← Fast.group n "{" "}" Fast.name
    let a ← attributes n
    return bundle fun b => .sortDecl ⟨name, params, key == "hooked-sort", a.map (pick b)⟩
  | "symbol" | "hooked-symbol" | "alias" => declaration n key
  | "axiom" | "claim" =>
    let params ← Fast.group n "{" "}" Fast.name
    let body ← patterns n
    let a ← attributes n
    return bundle fun b =>
      let f : Formula := ⟨params, pick b body, a.map (pick b)⟩
      if key == "axiom" then .ax f else .claim f
  | _ => Fast.fail

private def body (acc : List (Bundle Sentence)) : Nat → Fast.Read (List (Bundle Sentence))
  | 0 => Fast.fail
  | n+1 => do
    if ← Fast.look "endmodule" then
      Fast.want "endmodule"
      return acc.reverse
    let s ← readSentence n
    body (s :: acc) n

private def readModules (acc : List (Bundle KModule)) : Nat → Fast.Read (List (Bundle KModule))
  | 0 => Fast.fail
  | n+1 => do
    if ← Fast.empty then return acc.reverse
    Fast.want "module"
    let name ← Fast.name
    let ss ← body [] n
    let a ← attributes n
    let m := bundle fun b => KModule.mk name (ss.map (pick b)) (a.map (pick b))
    readModules (m :: acc) n

private def definitions (n : Nat) : Fast.Read (Bundle Definition) := do
  let a ← attributes n
  let ms ← readModules [] n
  if ms.isEmpty then Fast.fail
  return bundle fun b => ⟨a.map (pick b), ms.map (pick b)⟩

private theorem app_project (b : View) (n : Nat) (reason : String) :
    Projects b (pick b) (appPattern n)
      (applicationPatternWith (readPatWith (build b)) n reason) := by
  unfold appPattern applicationPatternWith
  apply (Projects.next b).bind
  intro t
  cases t with
  | literal => exact fail
  | word name =>
    dsimp only [token]
    rw [Fast.ordinary_eq]
    cases (symbolOK name && !logicalNames.contains name) with
    | false => exact fail
    | true =>
      apply (look b "{").bind
      intro brace
      cases brace with
      | false => exact fail
      | true =>
        apply ((sort b n).group (n+1) "{" "}").bind
        intro ss
        apply ((patterns_project b n).group (n+1) "(" ")").bind
        intro ps
        rw [List.map_id]
        exact ret (by cases b <;> rfl)

private theorem attrs_project (b : View) (n : Nat) :
    Projects b (List.map (pick b)) (attributes n) (attrsWith (readPatWith (build b)) n) :=
  (app_project b n _).group n "[" "]"

private theorem decl_project (b : View) (n : Nat) (key : String) :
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

private theorem sentence_project (b : View) (n : Nat) :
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
  all_goals try exact fail
  all_goals
    try (apply (identifier b).bind; intro name)
    apply ((identifier b).group n "{" "}").bind
    intro params
    try (apply (patterns_project b n).bind; intro pat)
    apply (attrs_project b n).bind
    intro a
    rw [List.map_id]
    exact ret (by cases b <;> rfl)

private theorem body_project (b : View) (acc : List (Bundle Sentence)) (n : Nat) :
    Projects b (List.map (pick b)) (body acc n)
      (sentencesWith (readPatWith (build b)) (acc.map (pick b)) n) := by
  induction n generalizing acc with
  | zero => exact fail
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

private theorem modules_project (b : View) (acc : List (Bundle KModule)) (n : Nat) :
    Projects b (List.map (pick b)) (readModules acc n)
      (modulesWith (readPatWith (build b)) (acc.map (pick b)) n) := by
  induction n generalizing acc with
  | zero => exact fail
  | succ n ih =>
    unfold readModules modulesWith
    apply Projects.empty
    intro ts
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
      cases b <;> exact ih (bundle (fun i => KModule.mk name (ss.map (pick i)) (a.map (pick i))) :: acc)

private theorem definitions_project (b : View) (n : Nat) :
    Projects b (pick b) (definitions n) (definitionBody (readPatWith (build b)) n) := by
  unfold definitions definitionBody
  apply (attrs_project b n).bind
  intro a
  apply (modules_project b [] n).bind
  intro ms
  rw [List.isEmpty_map]
  cases ms.isEmpty with
  | true => exact fail
  | false => exact ret (by cases b <;> rfl)

private theorem parse_project (b : View) {buf : TokenBuffer} {ds : Bundle Definition}
    (ok : definitions (buf.items.size+1) buf 0 = .ok ds buf.items.size) :
    parseTokens (definitionBody (readPatWith (build b))) (buf.tokens.map (token b.raw)) =
      .ok (pick b ds) := by
  have read := (definitions_project b _ _ _ _ _ (Nat.zero_le _) ok).1
  have len : buf.tokens.length = buf.items.size := by simp [TokenBuffer.tokens]
  simp only [Fast.remaining, List.drop_zero, ← len, List.drop_length] at read
  unfold parseTokens
  rw [List.length_map, read]
  rfl

structure Source (text : String) (test : Definition → Bool) where
  views : Except String (Surface.Views Definition)
  bit : Option Bool
  views_eq : views = Surface.definitionViews text
  bit_eq : ∀ b, bit = some b → ∃ d, Verbatim.definition text = .ok d ∧ test d = b

def ordinary (text : String) (test : Definition → Bool) : Source text test :=
  ⟨Surface.definitionViews text, none, rfl, by simp⟩

private theorem scanned {text : String} {buf : TokenBuffer}
    (lexed : tokenize emit text = .ok buf) :
    scanWith emit [] [] .normal text.toList = .ok buf.tokens := by
  rw [← tokenize_erase, lexed]
  rfl

private def views (buf : TokenBuffer) (ds : Bundle Definition) : Surface.Views Definition :=
  ⟨if buf.hasAssoc then pick .retained ds else ds.base, .ok ds.base⟩

private theorem views_eq {text : String} {buf : TokenBuffer} {ds : Bundle Definition}
    (lexed : tokenize emit text = .ok buf)
    (parsed : definitions (buf.items.size+1) buf 0 = .ok ds buf.items.size) :
    Except.ok (views buf ds) = Surface.definitionViews text := by
  have normal : lex text = .ok (buf.tokens.map (token false)) :=
    scan_project false [] [] .normal _ _ (scanned lexed)
  have parse : parseTokens (definitionBody readPat) (buf.tokens.map (token false)) = .ok ds.base :=
    parse_project .normal parsed
  have retained : parseTokens (definitionBody (readPatWith Surface.retain))
      (buf.tokens.map (token false)) = .ok (pick .retained ds) := parse_project .retained parsed
  have assoc : (buf.tokens.map (token false)).any Surface.isAssoc = buf.hasAssoc := by
    rw [List.any_map, buf.exactAssoc]
    congr 1
    funext t
    cases t <;> rfl
  unfold Surface.definitionViews Surface.views
  rw [normal]
  cases h : buf.hasAssoc <;> simp only [views, Bind.bind, Except.bind, parse, retained, assoc, h,
    Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem written_eq {text : String} {buf : TokenBuffer} {ds : Bundle Definition}
    (lexed : tokenize emit text = .ok buf)
    (parsed : definitions (buf.items.size+1) buf 0 = .ok ds buf.items.size) :
    Verbatim.definition text = .ok (pick .verbatim ds) := by
  have raw : Verbatim.tokens text = .ok (buf.tokens.map (token true)) :=
    scan_project true [] [] .normal _ _ (scanned lexed)
  unfold Verbatim.definition
  rw [raw]
  exact parse_project .verbatim parsed

def prepare (text : String) (test : Definition → Bool) : Source text test :=
  match h : tokenize emit text with
  | .error _ => ordinary text test
  | .ok buf =>
    match k : definitions (buf.items.size+1) buf 0 with
    | .fail => ordinary text test
    | .ok ds j =>
      if stop : j = buf.items.size then
        have parsed := stop ▸ k
        ⟨.ok (views buf ds), some (test (pick .verbatim ds)), views_eq h parsed,
          fun _ hb => ⟨_, written_eq h parsed, Option.some.inj hb⟩⟩
      else ordinary text test

end KoreLean.Parser.PriorityProjection
