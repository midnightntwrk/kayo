import KoreLean.Proofs.Parser.Definition

namespace KoreLean.Parser

private theorem arguments_success {name : String} {n : Nat} {p : P Pat}
    {ts tail : List Token} {args : List Pat}
    (ok : (readArguments name n p).run ts = .ok (args, tail)) :
    argumentShape name ts = true ∧
      (bracket (n+1) "(" ")" p).run ts = .ok (args, tail) := by
  cases h : argumentShape name ts with
  | true =>
    rw [readArguments_ok n p h] at ok
    exact ⟨rfl, ok⟩
  | false =>
    rw [readArguments, run_after (p := (get : P (List Token))) (ts := ts)
      (x := ts) (rest := ts) rfl, h] at ok
    contradiction

private theorem read_call {n : Nat} {name : String} {ts tail : List Token} {p : Pat}
    (ih : Produces (readPat n) PatternSyntax)
    (ok : (do
      unless symbolOK name do throw s!"invalid symbol '{name}'"
      let ss ← bracket (n+1) "{" "}" (readSort n)
      let ps ← readArguments name n (readPat n)
      application name ss ps : P Pat).run ts = .ok (p, tail)) :
    ∃ consumed, PatternSyntax consumed p ∧ Token.word name :: ts = consumed ++ tail := by
  cases nameOK : symbolOK name with
  | false =>
    rw [nameOK] at ok
    contradiction
  | true =>
    rw [nameOK] at ok
    change (do
      let ss ← bracket (n+1) "{" "}" (readSort n)
      let ps ← readArguments name n (readPat n)
      application name ss ps : P Pat).run ts = .ok (p, tail) at ok
    obtain ⟨ss, rest, sortsRead, afterSorts⟩ := bind_ok ok
    obtain ⟨args, post, argsRead, complete⟩ := bind_ok afterSorts
    obtain ⟨form, rfl⟩ := application_sound complete
    obtain ⟨sortsOK, eq⟩ := (readSort_sound n).bracket (n+1) "{" "}" ts ss rest sortsRead
    obtain ⟨shape, bracketRead⟩ := arguments_success argsRead
    obtain ⟨parts, rfl, children, suffix⟩ := ih.bracket (n+1) "(" ")" bracketRead
    rw [suffix] at shape
    have written := argumentShape_of_success children form shape
    refine ⟨_, .call name ss parts p nameOK sortsOK children written form, ?_⟩
    rw [eq, suffix, List.cons_append, List.append_assoc]

private theorem read_variable {n : Nat} {name : String} {ts tail : List Token} {p : Pat}
    (ok : (do
      expect ":"
      let (v, setVar) := extract name
      unless identOK v do throw "invalid variable name"
      return Pat.var ⟨v, ← readSort n, setVar⟩ : P Pat).run ts = .ok (p, tail)) :
    ∃ consumed, PatternSyntax consumed p ∧ Token.word name :: ts = consumed ++ tail := by
  obtain ⟨_, rest, colon, after⟩ := bind_ok ok
  have back := expect_ok colon
  have spellingEq := spelling_extract name
  cases parts : extract name with
  | mk v isSet =>
    rw [parts] at after
    dsimp only at after
    cases allowed : identOK v with
    | false =>
      rw [allowed] at after
      contradiction
    | true =>
      rw [allowed] at after
      change (do return Pat.var ⟨v, ← readSort n, isSet⟩ : P Pat).run rest = .ok (p, tail) at after
      obtain ⟨s, post, parsed, result⟩ := bind_ok after
      change (Except.ok (Pat.var ⟨v,s,isSet⟩, post) : Except String _) = .ok (p, tail) at result
      have pair := Prod.mk.inj (Except.ok.inj result)
      obtain ⟨sortOK, eq⟩ := readSort_sound n rest s post parsed
      have same := spellingEq s
      rw [parts] at same
      rw [← pair.1, ← pair.2]
      refine ⟨_, .variablePat ⟨v,s,isSet⟩ allowed sortOK, ?_⟩
      rw [back, eq, List.cons_append, List.cons_append, same]

theorem readPat_sound (n : Nat) : Produces (readPat n) PatternSyntax := by
  induction n with
  | zero =>
    intro ts p tail ok
    rw [readPat, readPatWith] at ok
    contradiction
  | succ n ih =>
    intro ts p tail ok
    rw [readPat, readPatWith] at ok
    obtain ⟨tok, rest, first, after⟩ := bind_ok ok
    rw [next_ok first]
    cases tok with
    | literal s =>
      change (Except.ok (Pat.lit s, rest) : Except String _) = .ok (p, tail) at after
      have pair := Prod.mk.inj (Except.ok.inj after)
      rw [← pair.1, ← pair.2]
      exact ⟨_, .literal s, rfl⟩
    | word name =>
      change (do
        if ← atWord ":" then
          expect ":"
          let (v, setVar) := extract name
          unless identOK v do throw "invalid variable name"
          return Pat.var ⟨v, ← readSort n, setVar⟩
        unless symbolOK name do throw s!"invalid symbol '{name}'"
        let ss ← bracket (n+1) "{" "}" (readSort n)
        let ps ← readArguments name n (readPat n)
        application name ss ps : P Pat).run rest = .ok (p, tail) at after
      rw [run_after (peek ":" rest)] at after
      cases colon : (rest.head? == some (.word ":")) with
      | false =>
        rw [colon] at after
        exact read_call (name := name) ih after
      | true =>
        rw [colon] at after
        exact read_variable (name := name) (n := n) after

theorem pattern_sound {text : String} {p : Pat} (ok : pattern text = .ok p) :
    ∃ tokens, lex text = .ok tokens ∧ PatternSyntax tokens p := by
  obtain ⟨ts, scanned, parsed⟩ := parseAll_ok (p := readPat) (s := text) ok
  obtain ⟨consumed, syntaxOK, eq⟩ := readPat_sound _ ts p [] parsed
  rw [List.append_nil] at eq
  exact ⟨ts, scanned, eq.symm ▸ syntaxOK⟩

end KoreLean.Parser
