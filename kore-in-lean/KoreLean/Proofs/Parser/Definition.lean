import KoreLean.Proofs.Parser.Declaration
import KoreLean.Proofs.Parser.Fragments
import KoreLean.Proofs.Parser.Run
import KoreLean.Proofs.Parser.Forms

namespace KoreLean.Parser

def printableSentence : Sentence → Bool
  | .imports name a => identOK name && a.all printableApp
  | .sortDecl d => identOK d.name && d.params.all identOK && d.attrs.all printableApp
  | .symbol d => printableSymbol d
  | .aliasDecl d l r => printableSymbol d && !d.hooked && printableApp l && printable r
  | .ax f | .claim f => printableFormula f

theorem printed_sentence (s : Sentence) (ok : printableSentence s = true) :
    PrintedSentence s := by
  cases s with
  | imports name a =>
    simp only [printableSentence, Bool.and_eq_true] at ok
    exact printed_import ok.1 ok.2
  | sortDecl d =>
    simp only [printableSentence, Bool.and_eq_true] at ok
    exact printed_sortDecl ok.1.1 ok.1.2 ok.2
  | symbol d => exact printed_symbolDecl ok
  | aliasDecl d l r =>
    simp only [printableSentence, Bool.and_eq_true, Bool.not_eq_true'] at ok
    exact printed_alias ok.1.1.1 ok.1.1.2 ok.1.2 ok.2
  | ax f => exact printed_axiom ok
  | claim f => exact printed_claim ok

def printableModule (m : KModule) : Bool :=
  identOK m.name && m.sentences.all printableSentence && m.attrs.all printableApp

def lines : List String → String
  | [] => ""
  | s :: ss => s ++ "\n" ++ lines ss

theorem lines_append (ss ts : List String) :
    lines (ss ++ ts) = lines ss ++ lines ts := by
  induction ss with
  | nil => simp [lines]
  | cons s ss ih =>
    rw [List.cons_append, lines, lines, ih]
    simp only [String.append_assoc]

theorem lines_intercalate (s : String) (ss : List String) :
    lines (s :: ss) = String.intercalate "\n" (s :: ss) ++ "\n" := by
  induction ss generalizing s with
  | nil => simp [lines]
  | cons t ts ih =>
    rw [lines, ih t, String.intercalate_cons_cons]
    simp only [String.append_assoc]

theorem end_module (n : Nat) (acc : List Sentence) (tail : List Token) :
    (sentences acc (n+1)).run (.word "endmodule" :: tail) = .ok (acc.reverse, tail) := rfl

theorem sentence_cons {tag : String} (different : tag ≠ "endmodule")
    (acc : List Sentence) {s : Sentence} {n : Nat} {ts tail : List Token}
    (first : (sentence n).run (.word tag :: ts) = .ok (s, tail)) :
    (sentences acc (n+1)).run (.word tag :: ts) = (sentences (s :: acc) n).run tail := by
  rw [sentences, sentencesWith, run_after (run_tag different ts)]
  change (do
    let next ← sentence n
    sentences (next :: acc) n : P (List Sentence)).run (.word tag :: ts) = _
  rw [run_after first]

theorem printed_sentences (ss : List Sentence) (ok : ss.all printableSentence = true) :
    ∃ ts, EmitsAll (lines (ss.map Printer.sentence)) ts ∧
      ∀ n, ts.length < n → ∀ acc tail,
        (sentences acc n).run (ts ++ .word "endmodule" :: tail) =
          .ok (acc.reverse ++ ss, tail) := by
  induction ss with
  | nil =>
    refine ⟨[], fun _ _ => rfl, ?_⟩
    intro n hn acc tail
    rw [List.append_nil]
    cases n with
    | zero => omega
    | succ n => exact end_module n acc tail
  | cons s ss ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨tag, tokens, different, emit, parse⟩ := printed_sentence s ok.1
    obtain ⟨ts, emitRest, parseRest⟩ := ih ok.2
    rw [List.map_cons, lines]
    refine ⟨.word tag :: (tokens ++ ts), emit.emits.newline.append emitRest, ?_⟩
    intro n hn acc tail
    simp only [List.length_cons, List.length_append] at hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.cons_append, List.append_assoc]
      have first := parse n (by omega) (ts ++ .word "endmodule" :: tail)
      rw [sentence_cons different acc first, parseRest n (by omega)]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem printed_module_layout (m : KModule) :
    Printer.moduleText m = "module " ++ m.name ++ "\n" ++
      (lines (m.sentences.map Printer.sentence) ++
        ("endmodule" ++ Printer.attrs m.attrs)) := by
  have line := lines_intercalate ("module " ++ m.name)
    (m.sentences.map Printer.sentence ++ ["endmodule" ++ Printer.attrs m.attrs])
  rw [lines, lines_append, lines, lines, String.append_empty] at line
  simp only [String.append_assoc] at line
  apply (String.append_left_inj "\n").mp
  simpa only [Printer.moduleText, List.cons_append, List.nil_append,
    String.append_assoc] using line.symm

theorem printed_module (m : KModule) (ok : printableModule m = true) :
    ∃ ts, EmitsAll (Printer.moduleText m) (.word "module" :: ts) ∧
      ∀ n, ts.length + 1 ≤ n → ∀ acc tail,
        (modules acc (n+1)).run (.word "module" :: (ts ++ tail)) =
          (modules (m :: acc) n).run tail := by
  simp only [printableModule, Bool.and_eq_true] at ok
  obtain ⟨body, emitB, parseB⟩ := printed_sentences m.sentences ok.1.2
  obtain ⟨ts, emitA, parseA⟩ := printed_attrs ok.2
  have tag : WordChars "module" := wordChars_of_all (by decide)
  have stop : WordChars "endmodule" := wordChars_of_all (by decide)
  have introM := (tag.emits.space.thenWord (wordChars_ident ok.1.1).emits).newline
  have bodyM := emitB.append (stop.emits.withAttrs emitA)
  rw [printed_module_layout]
  refine ⟨.word m.name :: (body ++ .word "endmodule" :: .word "[" :: ts), introM.append bodyM, ?_⟩
  intro n hn acc tail
  simp only [List.length_cons, List.length_append] at hn
  simp only [List.cons_append, List.append_assoc]
  have att := parseA n (by omega) tail
  have seq := parseB n (by omega) [] (.word "[" :: (ts ++ tail))
  change (do
    expect "module"
    let name ← ident
    let ss ← sentences [] n
    let a ← attrs n
    modules (KModule.mk name ss a :: acc) n : P (List KModule)).run
      (.word "module" :: .word m.name :: (body ++ .word "endmodule" :: .word "[" :: (ts ++ tail))) = _
  rw [run_after (run_expect "module" _), run_after (run_ident ok.1.1 _),
    run_after seq, run_after att] <;> rfl

end KoreLean.Parser

namespace KoreLean.Parser

def printableDefinition (d : Definition) : Bool :=
  d.attrs.all printableApp && !d.modules.isEmpty && d.modules.all printableModule

def printableRequest (x : Request) : Bool :=
  printableDefinition x.definition && printable x.start && x.writtenCensus.isEmpty && decide (x.evalMode = .auto)

theorem parseAll_of_run {α : Type} {p : Nat → P α} {x : α} {s : String} {ts : List Token}
    (tokens : lex s = .ok ts) (read : (p (ts.length + 1)).run ts = .ok (x, [])) :
    parseAll p s = .ok x := by
  unfold parseAll
  rw [tokens]
  change (do
    let (value, tail) ← (p (ts.length + 1)).run ts
    unless tail.isEmpty do throw "unexpected trailing tokens"
    return value : Except String α) = .ok x
  rw [read] <;> rfl

theorem parse_moduleText (m : KModule) (ok : printableModule m = true) :
    parseAll (modules []) (Printer.moduleText m) = .ok [m] := by
  obtain ⟨ts, emit, parse⟩ := printed_module m ok
  apply parseAll_of_run emit.emits.lex
  have scanned := parse (ts.length+1) (Nat.le_refl _) [] []
  rw [List.append_nil] at scanned
  exact scanned

theorem printed_modules (ms : List KModule) (ok : ms.all printableModule = true) :
    ∃ ts, EmitsAll (lines (ms.map Printer.moduleText)) ts ∧
      ∀ n, ts.length < n → ∀ acc, (modules acc n).run ts = .ok (acc.reverse ++ ms, []) := by
  induction ms with
  | nil =>
    refine ⟨[], fun _ _ => rfl, ?_⟩
    intro n enough acc
    rw [List.append_nil]
    cases n with
    | zero => omega
    | succ n => rfl
  | cons m ms ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨ts, emit, parse⟩ := printed_module m ok.1
    obtain ⟨rest, emitRest, parseRest⟩ := ih ok.2
    rw [List.map_cons, lines]
    refine ⟨.word "module" :: (ts ++ rest), emit.emits.newline.append emitRest, ?_⟩
    intro n enough acc
    simp only [List.length_append, List.length_cons] at enough
    cases n with
    | zero => omega
    | succ n =>
      rw [parse n (by omega) acc rest, parseRest n (by omega)]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

def readDefinition (n : Nat) : P Definition := do
  let a ← attrs n
  let ms ← modules [] n
  if ms.isEmpty then throw "expected at least one module"
  return ⟨a, ms⟩

/-- Conformance to the printed grammar suffices. P1 declaration and
    signature conditions are separate obligations on the resulting syntax. -/
theorem parse_definition (d : Definition) (ok : printableDefinition d = true) :
    definition (Printer.definition d) = .ok d := by
  simp only [printableDefinition, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨ts, emitA, parseA⟩ := printed_attrs ok.1.1
  obtain ⟨ms, emitM, parseM⟩ := printed_modules d.modules ok.2
  have emit : EmitsAll (Printer.definition d) (.word "[" :: (ts ++ ms)) := by
    rw [Printer.definition, ← lines_intercalate, lines]
    exact emitA.emits.newline.append emitM
  apply parseAll_of_run (p := readDefinition) emit.emits.lex
  let n := (Token.word "[" :: (ts ++ ms)).length + 1
  have atts := parseA n (by unfold n; simp only [List.length_cons, List.length_append]; omega) ms
  have body := parseM n (by unfold n; simp only [List.length_cons, List.length_append]; omega) []
  simp only [List.reverse_nil, List.nil_append] at body
  change (readDefinition n).run (.word "[" :: (ts ++ ms)) = _
  rw [readDefinition, run_after atts, run_after body, ok.1.2] <;> rfl

/-- The root and readings pass through unchanged. The request parser
    recovers the selected definition and start pattern together. -/
theorem parse_request (x : Request) (ok : printableRequest x = true) :
    request (Printer.definition x.definition) x.root (Printer.pattern x.start) x.readings =
      .ok x := by
  cases x
  simp only [printableRequest, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hd,hp⟩,rfl⟩,rfl⟩ := ok
  rw [request, parse_definition _ hd, parse_pattern _ hp] <;> rfl

theorem definition_injective {d e : Definition}
    (hd : printableDefinition d = true) (he : printableDefinition e = true)
    (same : Printer.definition d = Printer.definition e) : d = e := by
  have h := congrArg definition same
  rw [parse_definition _ hd, parse_definition _ he] at h
  exact Except.ok.inj h

end KoreLean.Parser

namespace KoreLean.Parser

/-- Token grammar for a sort variable or an application of a sort
    constructor to a brace-delimited list of sorts. -/
def sortTokens : KSort → List Token :=
  KSort.fold (fun n => [.word n]) (fun name items => .word name :: wrapped "{" "}" items)

theorem sortTokens_app (name : String) (ss : List KSort) :
    sortTokens (.app name ss) = .word name :: wrapped "{" "}" (ss.map sortTokens) := by
  simp only [sortTokens, KSort.fold, foldList_map]

theorem readSort_sound (n : Nat) :
    Recognizes (readSort n) (fun s => sortNamesOK s = true) sortTokens := by
  induction n with
  | zero =>
    intro ts x rest ok
    rw [readSort] at ok
    contradiction
  | succ n ih =>
    intro ts s tail ok
    rw [readSort] at ok
    obtain ⟨name, rest, got, after⟩ := bind_ok ok
    obtain ⟨eq, valid⟩ := ident_ok got
    rw [run_after (peek "{" rest)] at after
    cases brace : (rest.head? == some (.word "{")) with
    | false =>
      rw [brace] at after
      change (Except.ok (KSort.var name, rest) : Except String _) = .ok (s, tail) at after
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj after)
      exact ⟨valid, eq⟩
    | true =>
      rw [brace] at after
      change (do return KSort.app name (← bracket (n+1) "{" "}" (readSort n)) : P KSort).run
        rest = .ok (s, tail) at after
      obtain ⟨ss, post, args, done⟩ := bind_ok after
      change (Except.ok (KSort.app name ss, post) : Except String _) = .ok (s, tail) at done
      have pair := Prod.mk.inj (Except.ok.inj done)
      obtain ⟨kids, consumed⟩ := ih.bracket (n+1) "{" "}" rest ss post args
      change sortNamesOK s = true ∧ _
      rw [← pair.1, ← pair.2, sortNamesOK_app, sortTokens_app, eq, consumed]
      exact ⟨⟨valid, kids⟩, rfl⟩

theorem lex_sortText (s : KSort) (ok : sortNamesOK s = true) :
    lex (Printer.sortText s) = .ok (sortTokens s) := by
  obtain ⟨ts, scanned, parsed⟩ := parseAll_ok (parse_sortText s ok)
  have eq := (readSort_sound _ ts s [] parsed).2
  rw [List.append_nil] at eq
  exact eq ▸ scanned

/-- For arbitrary source text, including unprinted whitespace and comments,
    accepting a sort is equivalent to lexical success with exactly the grammar
    of that sort. No parser fuel occurs on the grammar side. -/
theorem parse_sort_iff (text : String) (s : KSort) :
    parseAll readSort text = .ok s ↔
      sortNamesOK s = true ∧ lex text = .ok (sortTokens s) := by
  constructor
  · intro ok
    obtain ⟨ts, scanned, parsed⟩ := parseAll_ok ok
    obtain ⟨good, eq⟩ := readSort_sound _ ts s [] parsed
    rw [List.append_nil] at eq
    exact ⟨good, eq ▸ scanned⟩
  · rintro ⟨good, scanned⟩
    have printed := parse_sortText s good
    unfold parseAll at printed ⊢
    rw [lex_sortText s good] at printed
    rw [scanned]
    exact printed

theorem sortText_injective {s t : KSort} (hs : sortNamesOK s = true) (ht : sortNamesOK t = true)
    (same : Printer.sortText s = Printer.sortText t) : s = t := by
  have h := congrArg (parseAll readSort) same
  rw [parse_sortText s hs, parse_sortText t ht] at h
  exact Except.ok.inj h

end KoreLean.Parser

namespace KoreLean.Parser

/-- The token grammar has no parser state or fuel. Children retain their
    written tokens because desugaring need not be injective. The outer
    form restricts the written argument slots of binders, domain values
    and associative chains, independent of the surrounding suffix. -/
inductive PatternSyntax : List Token → Pat → Prop where
  | literal (s : String) : PatternSyntax [.literal s] (.lit s)
  | variablePat (x : Var) (name : identOK x.name = true) (sort : sortNamesOK x.ty = true) :
      PatternSyntax (.word (spelling x) :: .word ":" :: sortTokens x.ty) (.var x)
  | call (name : String) (ss : List KSort) (parts : List (Fragment Pat)) (p : Pat)
      (headOK : symbolOK name = true)
      (sorts : ∀ s ∈ ss, sortNamesOK s = true)
      (children : ∀ child ∈ parts, PatternSyntax child.tokens child.value)
      (shape : ∀ tail, argumentShape name
        (wrapped "(" ")" (parts.map Fragment.tokens) ++ tail) = true)
      (form : Form name ss (parts.map Fragment.value) p) :
      PatternSyntax (.word name :: (wrapped "{" "}" (ss.map sortTokens) ++
        wrapped "(" ")" (parts.map Fragment.tokens))) p

theorem PatternSyntax.starts {ts : List Token} {p : Pat} (ok : PatternSyntax ts p) :
    StartsItem ts := by
  cases ok with
  | literal _ => exact fun _ _ _ => rfl
  | variablePat _ name _ => exact (spelling_word name).starts _
  | call _ _ _ _ name _ _ _ _ => exact (wordChars_symbol name).starts _

theorem PatternSyntax.nonempty {ts : List Token} {p : Pat} (ok : PatternSyntax ts p) :
    ts ≠ [] := by
  cases ok <;> exact List.cons_ne_nil _ _

private theorem ordinary_shape {name : String} (ok : logicalNames.contains name = false)
    (ts : List Token) : argumentShape name ts = true := by
  unfold argumentShape
  split
  all_goals first | rfl | subst_vars; exfalso; revert ok; decide

private theorem shape_empty {name : String} {ss : List KSort} {p : Pat}
    (h : Form name ss [] p) (ts : List Token) : argumentShape name ts = true := by
  cases h <;> first | rfl | exact ordinary_shape (by assumption) ts

private theorem shape_suffix (name : String) (x : Token) (xs tail : List Token) :
    argumentShape name ((.word "(" :: x :: (xs ++ [.word ")"])) ++ tail) =
      argumentShape name (.word "(" :: x :: (xs ++ [.word ")"])) := by
  cases xs with
  | nil =>
    cases x <;> unfold argumentShape <;> split <;> rfl
  | cons y ys =>
    simp only [List.cons_append]
    cases x <;> cases y <;> unfold argumentShape <;> split <;> first | rfl | split <;> simp_all

theorem argumentShape_of_success {name : String} {ss : List KSort} {p : Pat}
    {parts : List (Fragment Pat)} {tail : List Token}
    (children : ∀ child ∈ parts, PatternSyntax child.tokens child.value)
    (form : Form name ss (parts.map Fragment.value) p)
    (ok : argumentShape name (wrapped "(" ")" (parts.map Fragment.tokens) ++ tail) = true) :
    ∀ rest, argumentShape name (wrapped "(" ")" (parts.map Fragment.tokens) ++ rest) = true := by
  intro rest
  cases parts with
  | nil => exact shape_empty form _
  | cons v vs =>
    have head := (children v (.head _)).nonempty
    have nonempty : separated ((v :: vs).map Fragment.tokens) ≠ [] := by
      rw [List.map_cons, separated]
      split
      · exact head
      · simp
    unfold wrapped at ok ⊢
    generalize eq : separated ((v :: vs).map Fragment.tokens) = ts at ok ⊢
    cases ts with
    | nil => exact False.elim (nonempty eq)
    | cons x xs =>
      rw [List.cons_append (a := x)] at ok ⊢
      rw [shape_suffix] at ok ⊢
      exact ok

theorem spelling_extract (s : String) (ty : KSort) :
    spelling ⟨(extract s).1, ty, (extract s).2⟩ = s := by
  unfold extract
  split
  next cs eq =>
    have marker : "@".toList = ['@'] := rfl
    simp only [spelling, ite_true]
    rw [← String.toList_inj, String.toList_append, marker, String.toList_ofList, eq] <;> rfl
  next => simp [spelling]

end KoreLean.Parser
