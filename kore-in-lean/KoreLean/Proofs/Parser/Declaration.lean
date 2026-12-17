import KoreLean.Parser
import KoreLean.Proofs.Parser.Pattern

namespace KoreLean.Parser

def printableApp : Pat → Bool
  | p@(.app _ _) => printable p
  | _ => false

theorem printed_app_form (p : Pat) (ok : printableApp p = true) (reason : String) :
    Printed (fun n => applicationPattern n reason) p (Printer.pattern p) := by
  cases p with
  | app h args =>
    have check : printable (.app h args) = true := ok
    simp only [printable, Pat.every, Pat.fold, patternNodeOK, folded, List.all_eq_true,
      List.forall_mem_map, id_eq, Bool.and_eq_true] at check
    have good : (symbolOK h.name && !logicalNames.contains h.name) = true :=
      Bool.and_eq_true_iff.mpr check.1.1
    have word := wordChars_symbol check.1.1.1
    have brace : Punctuation "{" := Or.inl rfl
    have paren : Punctuation "(" := by simp [Punctuation]
    obtain ⟨sTokens, emitS, readS⟩ := printed_group readSort Printer.sortText h.sorts
      (printed_sorts h.sorts check.1.2) brace (r := "}") (Or.inl rfl)
    obtain ⟨pTokens, emitP, readP⟩ := printed_group readPat Printer.pattern args
      (printed_patterns args check.2) paren (r := ")") (Or.inr (Or.inl rfl))
    have start : Begins (Printer.braces (h.sorts.map Printer.sortText)) :=
      (brace.begins.append _).append _
    have all := (word.emits.thenAll start emitS).append emitP
    rw [pattern_app]
    refine ⟨.word h.name :: .word "{" :: (sTokens ++ .word "(" :: pTokens),
      all.emits, word.starts _, ?_⟩
    intro n enough tail _
    simp only [List.length_cons, List.length_append] at enough
    simp only [List.cons_append, List.append_assoc]
    have parsedP := readP n (by simp only [List.length_cons]; omega) tail
    have parsedS := readS n (by simp only [List.length_cons]; omega)
      (.word "(" :: (pTokens ++ tail))
    rw [applicationPattern, applicationPatternWith, run_after (run_next _ _)]
    change (do
      unless symbolOK h.name && !logicalNames.contains h.name do throw reason
      unless ← atWord "{" do throw reason
      let ss ← bracket (n+1) "{" "}" (readSort n)
      let ps ← bracket (n+1) "(" ")" (readPat n)
      return Pat.app ⟨h.name, ss⟩ ps : P Pat).run
        (.word "{" :: (sTokens ++ .word "(" :: (pTokens ++ tail))) = _
    rw [good]
    change (do
      unless ← atWord "{" do throw reason
      let ss ← bracket (n+1) "{" "}" (readSort n)
      let ps ← bracket (n+1) "(" ")" (readPat n)
      return Pat.app ⟨h.name, ss⟩ ps : P Pat).run
        (.word "{" :: (sTokens ++ .word "(" :: (pTokens ++ tail))) = _
    rw [run_after (run_at_self "{" _)]
    change (do
      let ss ← bracket (n+1) "{" "}" (readSort n)
      let ps ← bracket (n+1) "(" ")" (readPat n)
      return Pat.app ⟨h.name, ss⟩ ps : P Pat).run
        (.word "{" :: (sTokens ++ .word "(" :: (pTokens ++ tail))) = _
    rw [run_after parsedS, run_after parsedP] <;> rfl
  | _ => simp [printableApp] at ok

theorem printed_ident {name : String} (ok : identOK name = true) :
    Printed (fun _ => ident) name name := by
  have chars := wordChars_ident ok
  exact ⟨[.word name], chars.emits, chars.starts [], fun _ _ tail _ => run_ident ok tail⟩

theorem printed_params {xs : List String} (ok : xs.all identOK = true) :
    ∃ ts, EmitsAll (Printer.braces xs) (.word "{" :: ts) ∧
      ∀ n, ts.length + 1 ≤ n → ∀ tail,
        (bracket n "{" "}" ident).run (.word "{" :: (ts ++ tail)) = .ok (xs, tail) := by
  have openP : Punctuation "{" := Or.inl rfl
  obtain ⟨ts, emit, parse⟩ := printed_group_bound (fun _ => ident) id xs
    (fun x h => printed_ident (List.all_eq_true.mp ok x h)) openP (r := "}") (.inl rfl)
  rw [List.map_id] at emit
  exact ⟨ts, emit, fun n hn => parse n n hn hn⟩

theorem printed_args {xs : List KSort} (ok : xs.all sortNamesOK = true) :
    ∃ ts, EmitsAll (Printer.parens (xs.map Printer.sortText)) (.word "(" :: ts) ∧
      ∀ n, ts.length + 1 ≤ n → ∀ tail,
        (bracket n "(" ")" (readSort n)).run (.word "(" :: (ts ++ tail)) = .ok (xs, tail) := by
  have openP : Punctuation "(" := by simp [Punctuation]
  obtain ⟨ts, emit, parse⟩ := printed_group_bound readSort Printer.sortText xs
    (printed_sorts xs (List.all_eq_true.mp ok)) openP (r := ")") (.inr (.inl rfl))
  exact ⟨ts, emit, fun n hn => parse n n hn hn⟩

theorem printed_attrs {xs : Attrs} (ok : xs.all printableApp = true) :
    ∃ ts, EmitsAll (Printer.brackets (xs.map Printer.pattern)) (.word "[" :: ts) ∧
      ∀ n, ts.length + 1 ≤ n → ∀ tail,
        (attrs n).run (.word "[" :: (ts ++ tail)) = .ok (xs, tail) := by
  have openP : Punctuation "[" := by simp [Punctuation]
  obtain ⟨ts, emit, parse⟩ := printed_group_bound
    (fun n => applicationPattern n "expected an attribute application") Printer.pattern xs
    (fun x h => printed_app_form x (List.all_eq_true.mp ok x h) _)
    openP (r := "]") (.inr (.inr rfl))
  exact ⟨ts, emit, fun n hn => parse n n hn hn⟩

end KoreLean.Parser

namespace KoreLean.Parser

variable {s t : String} {ts us : List Token}

theorem begins_space : Begins " " := by intros tail buf acc; rfl
theorem begins_newline : Begins "\n" := by intros tail buf acc; rfl
theorem emits_space : EmitsAll " " [] := by intros acc tail; rfl
theorem emits_newline : EmitsAll "\n" [] := by intros acc tail; rfl

theorem Emits.space (h : Emits s ts) : EmitsAll (s ++ " ") ts := by
  simpa only [List.append_nil] using h.thenAll begins_space emits_space

theorem Emits.newline (h : Emits s ts) : EmitsAll (s ++ "\n") ts := by
  simpa only [List.append_nil] using h.thenAll begins_newline emits_newline

theorem Emits.withAttrs {a : Attrs} (h : Emits s ts)
    (attrs : EmitsAll (Printer.brackets (a.map Printer.pattern)) us) :
    EmitsAll (s ++ Printer.attrs a) (ts ++ us) := by
  rw [Printer.attrs, ← String.append_assoc]
  exact h.space.append attrs

theorem wordChars_of_all {s : String}
    (ok : (!s.toList.isEmpty && s.toList.all NameChar) = true) : WordChars s := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at ok
  refine ⟨?_, ok.2⟩
  intro empty
  have h := ok.1
  rw [empty] at h
  contradiction

theorem begins_braces (xs : List String) : Begins (Printer.braces xs) :=
  ((Punctuation.begins (s := "{") (.inl rfl)).append _).append _

theorem emits_where : EmitsAll " where " [.word "where"] := by
  have word : WordChars "where" := wordChars_of_all (by decide)
  exact emits_space.append word.emits.space

theorem begins_where : Begins " where " := begins_space.append "where "

theorem emits_assign : EmitsAll " := " [.word ":", .word "="] := by
  have colon : Punctuation ":" := by simp [Punctuation]
  have eq : Punctuation "=" := by simp [Punctuation]
  exact ((emits_space.append colon.emits).append eq.emits).append emits_space

theorem begins_assign : Begins " := " := begins_space.append ":= "

theorem printed_symbol {s : String} (ok : symbolOK s = true) (tail : List Token) :
    symbol.run (.word s :: tail) = .ok (s, tail) := by
  rw [symbol, run_after (run_word s tail), ok] <;> rfl

theorem run_tag {tag : String} (different : tag ≠ "endmodule") (tail : List Token) :
    (atWord "endmodule").run (.word tag :: tail) = .ok (false, .word tag :: tail) := by
  rw [run_atWord, beq_eq_false_iff_ne.mpr different]

def PrintedSentence (s : Sentence) : Prop :=
  ∃ tag ts, tag ≠ "endmodule" ∧ EmitsAll (Printer.sentence s) (.word tag :: ts) ∧
    ∀ n, ts.length + 1 ≤ n → ∀ tail,
      (sentence n).run (.word tag :: (ts ++ tail)) = .ok (s, tail)

end KoreLean.Parser

namespace KoreLean.Parser

theorem printed_import {name : String} {a : Attrs} (ok : identOK name = true)
    (atts : a.all printableApp = true) : PrintedSentence (.imports name a) := by
  obtain ⟨ts, emit, parse⟩ := printed_attrs atts
  have tag : WordChars "import" := wordChars_of_all (by decide)
  have scan := (tag.emits.space.thenWord (wordChars_ident ok).emits).withAttrs emit
  refine ⟨"import", .word name :: .word "[" :: ts, by decide, scan, ?_⟩
  intro n enough tail
  simp only [List.length_cons] at enough
  simp only [List.cons_append]
  have att := parse n (by omega) tail
  rw [sentence, sentenceWith, run_after (run_word _ _)]
  change (do return Sentence.imports (← ident) (← attrs n) : P Sentence).run
    (.word name :: .word "[" :: (ts ++ tail)) = _
  rw [run_after (run_ident ok _), run_after att] <;> rfl

theorem printed_sortDecl {d : SortDecl} (name : identOK d.name = true)
    (params : d.params.all identOK = true) (atts : d.attrs.all printableApp = true) :
    PrintedSentence (.sortDecl d) := by
  obtain ⟨ps, emitP, parseP⟩ := printed_params params
  obtain ⟨ts, emit, parse⟩ := printed_attrs atts
  let tag := if d.hooked then "hooked-sort" else "sort"
  have key : WordChars tag := by
    unfold tag
    cases d.hooked <;> exact wordChars_of_all (by decide)
  have declare := (key.emits.space.thenWord (wordChars_ident name).emits).thenAll
    (begins_braces d.params) emitP
  have scan := declare.emits.withAttrs emit
  have good : tag ≠ "endmodule" := by unfold tag; cases d.hooked <;> decide
  refine ⟨tag, .word d.name :: .word "{" :: (ps ++ .word "[" :: ts), good, ?_, ?_⟩
  · have first : (if d.hooked then "hooked-sort " else "sort ") = tag ++ " " := by
      unfold tag
      cases d.hooked <;> rfl
    rw [Printer.sentence, first]
    exact scan
  · intro n enough tail
    simp only [List.length_cons, List.length_append] at enough
    simp only [List.cons_append, List.append_assoc]
    have att := parse n (by omega) tail
    have par := parseP n (by omega) (.word "[" :: (ts ++ tail))
    have step : (sentence n).run
        (.word tag :: .word d.name :: .word "{" :: (ps ++ .word "[" :: (ts ++ tail))) =
        (do
          let id ← ident
          let args ← bracket n "{" "}" ident
          return Sentence.sortDecl ⟨id, args, tag == "hooked-sort", ← attrs n⟩ : P Sentence).run
            (.word d.name :: .word "{" :: (ps ++ .word "[" :: (ts ++ tail))) := by
      unfold tag
      cases d.hooked <;> rfl
    have hooked : (tag == "hooked-sort") = d.hooked := by
      unfold tag
      cases d.hooked <;> rfl
    rw [step, run_after (run_ident name _), run_after par, run_after att, hooked] <;> rfl

def printableFormula (f : Formula) : Bool :=
  f.params.all identOK && printable f.body && f.attrs.all printableApp

private theorem formula_scan {f : Formula} {tag : String} (key : WordChars tag)
    (ok : printableFormula f = true) :
    ∃ ts, EmitsAll (Printer.formulaText f tag) (.word tag :: ts) ∧
      ∀ n, ts.length + 1 ≤ n → ∀ tail,
        (do
          let ps ← bracket n "{" "}" ident
          let body ← readPat n
          let a ← attrs n
          return Formula.mk ps body a : P Formula).run (ts ++ tail) = .ok (f, tail) := by
  simp only [printableFormula, Bool.and_eq_true] at ok
  obtain ⟨ps, emitP, parseP⟩ := printed_params ok.1.1
  obtain ⟨body, emitB, _, parseB⟩ := printed_pattern f.body ok.1.2
  obtain ⟨ts, emit, parse⟩ := printed_attrs ok.2
  have seq := ((key.emits.thenAll (begins_braces _) emitP).emits.space.thenWord emitB).withAttrs emit
  refine ⟨.word "{" :: (ps ++ body ++ .word "[" :: ts), ?_, ?_⟩
  · simpa only [Printer.formulaText, List.cons_append, List.nil_append] using seq
  · intro n enough tail
    simp only [List.length_cons, List.length_append] at enough
    simp only [List.cons_append, List.append_assoc]
    have att := parse n (by omega) tail
    have bodyOK := parseB n (by omega) (.word "[" :: (ts ++ tail)) rfl
    have par := parseP n (by omega) (body ++ .word "[" :: (ts ++ tail))
    rw [run_after par, run_after bodyOK, run_after att] <;> rfl

theorem printed_axiom {f : Formula} (ok : printableFormula f = true) :
    PrintedSentence (.ax f) := by
  have key : WordChars "axiom" := wordChars_of_all (by decide)
  obtain ⟨ts, emit, parse⟩ := formula_scan key ok
  refine ⟨"axiom", ts, by decide, emit, ?_⟩
  intro n enough tail
  have step : (sentence n).run (.word "axiom" :: (ts ++ tail)) =
      (do
        let f ← (do
          let ps ← bracket n "{" "}" ident
          let body ← readPat n
          let a ← attrs n
          return Formula.mk ps body a : P Formula)
        return Sentence.ax f : P Sentence).run (ts ++ tail) := by
    simp only [bind_assoc, pure_bind] <;> rfl
  rw [step, run_after (parse n enough tail)] <;> rfl

theorem printed_claim {f : Formula} (ok : printableFormula f = true) :
    PrintedSentence (.claim f) := by
  have key : WordChars "claim" := wordChars_of_all (by decide)
  obtain ⟨ts, emit, parse⟩ := formula_scan key ok
  refine ⟨"claim", ts, by decide, emit, ?_⟩
  intro n enough tail
  have step : (sentence n).run (.word "claim" :: (ts ++ tail)) =
      (do
        let f ← (do
          let ps ← bracket n "{" "}" ident
          let body ← readPat n
          let a ← attrs n
          return Formula.mk ps body a : P Formula)
        return Sentence.claim f : P Sentence).run (ts ++ tail) := by
    simp only [bind_assoc, pure_bind] <;> rfl
  rw [step, run_after (parse n enough tail)] <;> rfl

end KoreLean.Parser

namespace KoreLean.Parser

def printableSymbol (d : SymbolDecl) : Bool :=
  symbolOK d.name && d.params.all identOK && d.args.all sortNamesOK &&
    sortNamesOK d.result && d.attrs.all printableApp

def Header (n : Nat) (ts tail : List Token) (d : SymbolDecl) : Prop :=
  ∀ k : String → List String → List KSort → KSort → P Sentence,
    (do
      let name ← symbol
      let ps ← bracket n "{" "}" ident
      let args ← bracket n "(" ")" (readSort n)
      expect ":"
      let result ← readSort n
      k name ps args result : P Sentence).run ts =
      (k d.name d.params d.args d.result).run tail

private theorem printed_header {tag : String} {d : SymbolDecl}
    (key : WordChars tag) (ok : printableSymbol d = true) :
    ∃ ts, Emits (Printer.declText d tag) (.word tag :: ts) ∧
      ∀ n, ts.length ≤ n → ∀ tail, SortEnd tail → Header n (ts ++ tail) tail d := by
  simp only [printableSymbol, Bool.and_eq_true] at ok
  have name := ok.1.1.1.1
  obtain ⟨ps, emitP, parseP⟩ := printed_params ok.1.1.1.2
  obtain ⟨args, emitA, parseA⟩ := printed_args ok.1.1.2
  obtain ⟨result, emitR, _, parseR⟩ := printed_sort d.result ok.1.2
  have colon : Punctuation ":" := by simp [Punctuation]
  have named := key.emits.space.thenWord (wordChars_symbol name).emits
  have declared := ((named.thenAll (begins_braces _) emitP).append emitA).append colon.emits
  have scan := declared.thenWord emitR
  refine ⟨.word d.name :: .word "{" :: (ps ++ .word "(" :: (args ++ .word ":" :: result)),
    ?_, ?_⟩
  · simpa only [Printer.declText, List.append_assoc, List.cons_append, List.nil_append] using scan
  · intro n enough tail stop k
    simp only [List.length_append, List.length_cons] at enough
    simp only [List.cons_append, List.append_assoc]
    have ret := parseR n (by omega) tail stop
    have argsOK := parseA n (by omega) (.word ":" :: (result ++ tail))
    have par := parseP n (by omega) (.word "(" :: (args ++ .word ":" :: (result ++ tail)))
    rw [run_after (printed_symbol name _), run_after par, run_after argsOK,
      run_after (run_expect ":" _), run_after ret]

theorem run_readSymbol {d : SymbolDecl} {ts rest : List Token} {n : Nat}
    (header : Header n ts rest d) (tag : String) :
    (readSymbol n tag).run ts = (do
      if tag == "alias" then
        expect "where"
        let lhs ← applicationPattern n "kk:t419-alias-sentence"
        expect ":"
        expect "="
        let rhs ← readPat n
        return Sentence.aliasDecl ⟨d.name, d.params, d.args, d.result, false, ← attrs n⟩ lhs rhs
      return Sentence.symbol ⟨d.name, d.params, d.args, d.result, tag == "hooked-symbol", ← attrs n⟩
      : P Sentence).run rest := by
  exact header (fun name params args result => do
    if tag == "alias" then
      expect "where"
      let lhs ← applicationPattern n "kk:t419-alias-sentence"
      expect ":"
      expect "="
      let rhs ← readPat n
      return Sentence.aliasDecl ⟨name, params, args, result, false, ← attrs n⟩ lhs rhs
    return Sentence.symbol ⟨name, params, args, result, tag == "hooked-symbol", ← attrs n⟩)

theorem printed_symbolDecl {d : SymbolDecl} (ok : printableSymbol d = true) :
    PrintedSentence (.symbol d) := by
  let tag := if d.hooked then "hooked-symbol" else "symbol"
  have key : WordChars tag := by
    unfold tag
    cases d.hooked <;> exact wordChars_of_all (by decide)
  obtain ⟨head, emit, parse⟩ := printed_header key ok
  have attrsOk := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨ts, emitA, parseA⟩ := printed_attrs attrsOk
  have good : tag ≠ "endmodule" := by unfold tag; cases d.hooked <;> decide
  refine ⟨tag, head ++ .word "[" :: ts, good, emit.withAttrs emitA, ?_⟩
  intro n enough tail
  simp only [List.length_append, List.length_cons] at enough
  simp only [List.append_assoc, List.cons_append]
  have header := parse n (by omega) (.word "[" :: (ts ++ tail)) rfl
  have att := parseA n (by omega) tail
  have step : (sentence n).run (.word tag :: (head ++ .word "[" :: (ts ++ tail))) =
      (readSymbol n tag).run (head ++ .word "[" :: (ts ++ tail)) := by
    unfold tag
    cases d.hooked <;> rfl
  have regular : (tag == "alias") = false := by unfold tag; cases d.hooked <;> rfl
  have hooked : (tag == "hooked-symbol") = d.hooked := by unfold tag; cases d.hooked <;> rfl
  rw [step, run_readSymbol header, regular, hooked]
  change (do
      return Sentence.symbol ⟨d.name, d.params, d.args, d.result, d.hooked, ← attrs n⟩
      : P Sentence).run
    (.word "[" :: (ts ++ tail)) = _
  rw [run_after att] <;> rfl

theorem printed_alias {d : SymbolDecl} {l r : Pat} (ok : printableSymbol d = true)
    (regular : d.hooked = false) (left : printableApp l = true) (right : printable r = true) :
    PrintedSentence (.aliasDecl d l r) := by
  have key : WordChars "alias" := wordChars_of_all (by decide)
  obtain ⟨head, emit, parse⟩ := printed_header key ok
  obtain ⟨lhs, emitL, _, parseL⟩ := printed_app_form l left "kk:t419-alias-sentence"
  obtain ⟨rhs, emitR, _, parseR⟩ := printed_pattern r right
  obtain ⟨ts, emitA, parseA⟩ := printed_attrs (Bool.and_eq_true_iff.mp ok).2
  have introL := (emit.thenAll begins_where emits_where).thenWord emitL
  have introR := (introL.thenAll begins_assign emits_assign).thenWord emitR
  have scan := introR.withAttrs emitA
  refine ⟨"alias", head ++ .word "where" :: (lhs ++ .word ":" :: .word "=" ::
      (rhs ++ .word "[" :: ts)), by decide, ?_, ?_⟩
  · simpa only [Printer.sentence, List.append_assoc, List.cons_append, List.nil_append] using scan
  · intro n enough tail
    simp only [List.length_append, List.length_cons] at enough
    simp only [List.append_assoc, List.cons_append]
    let last := Token.word "[" :: (ts ++ tail)
    let post := Token.word ":" :: .word "=" :: (rhs ++ last)
    let body := Token.word "where" :: (lhs ++ post)
    have header := parse n (by omega) body rfl
    have readL := parseL n (by omega) post rfl
    have readR := parseR n (by omega) last rfl
    have att := parseA n (by omega) tail
    change (readSymbol n "alias").run (head ++ body) = _
    rw [run_readSymbol header]
    change (do
      expect "where"
      let x ← applicationPattern n "kk:t419-alias-sentence"
      expect ":"
      expect "="
      let y ← readPat n
      return Sentence.aliasDecl ⟨d.name, d.params, d.args, d.result, false, ← attrs n⟩ x y
      : P Sentence).run body = _
    unfold body
    rw [run_after (run_expect "where" _), run_after readL]
    unfold post
    rw [run_after (run_expect ":" _), run_after (run_expect "=" _), run_after readR]
    unfold last
    rw [run_after att, ← regular] <;> rfl

end KoreLean.Parser
