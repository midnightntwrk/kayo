import KoreLean.Proofs.Parser.Run

namespace KoreLean.Parser

theorem run_next (t : Token) (ts : List Token) : nextToken.run (t :: ts) = .ok (t, ts) := rfl

theorem printed_literal (s : String) : Printed readPat (.lit s) (Printer.quoted s) := by
  refine ⟨[.literal s], fun acc tail _ => scan_quoted s acc tail,
    fun _ _ _ => rfl, ?_⟩
  intro n enough tail _
  cases n with
  | zero => simp at enough
  | succ n => rfl

def spelling (x : Var) : String := (if x.isSet then "@" else "") ++ x.name

def extract (name : String) : String × Bool :=
  match name.toList with
  | '@' :: cs => (String.ofList cs, true)
  | _ => (name, false)

private theorem extract_name {x : Var} (ok : identOK x.name = true) :
    extract (spelling x) = (x.name, x.isSet) := by
  cases h : x.isSet with
  | true =>
    have chars : "@".toList = ['@'] := rfl
    simp only [extract, spelling, h, ite_true, String.toList_append, chars,
      List.cons_append, List.nil_append, String.ofList_toList]
  | false =>
    simp only [spelling, h, Bool.false_eq_true, ite_false, String.empty_append, extract]
    split
    next cs eq =>
      unfold identOK at ok
      rw [eq] at ok
      have bad : '@'.isAlpha = false := by decide
      simp [bad] at ok
    next => rfl

theorem spelling_word {x : Var} (ok : identOK x.name = true) :
    WordChars (spelling x) := by
  cases h : x.isSet with
  | true =>
    simp only [spelling, h, ite_true]
    exact (wordChars_ident ok).prefix (c := '@') (by decide)
  | false =>
    simpa only [spelling, h, Bool.false_eq_true, ite_false, String.empty_append]
      using wordChars_ident ok

theorem readPat_var {x : Var} (ok : identOK x.name = true)
    {n : Nat} {ts tail : List Token} (args : (readSort n).run ts = .ok (x.ty, tail)) :
    (readPat (n+1)).run (.word (spelling x) :: .word ":" :: ts) = .ok (.var x, tail) := by
  rw [readPat, readPatWith, run_after (run_next _ _)]
  change (do
    if ← atWord ":" then
      expect ":"
      let (v, setVar) := extract (spelling x)
      unless identOK v do throw "invalid variable name"
      return Pat.var ⟨v, ← readSort n, setVar⟩
    unless symbolOK (spelling x) do throw s!"invalid symbol '{spelling x}'"
    let ss ← bracket (n+1) "{" "}" (readSort n)
    let ps ← readArguments (spelling x) n (readPat n)
    application (spelling x) ss ps : P Pat).run (.word ":" :: ts) = _
  rw [run_after (run_at_self ":" ts)]
  change (do
    expect ":"
    let (v, setVar) := extract (spelling x)
    unless identOK v do throw "invalid variable name"
    return Pat.var ⟨v, ← readSort n, setVar⟩ : P Pat).run (.word ":" :: ts) = _
  rw [run_after (run_expect ":" ts), extract_name ok]
  change (do
    unless identOK x.name do throw "invalid variable name"
    return Pat.var ⟨x.name, ← readSort n, x.isSet⟩ : P Pat).run ts = _
  rw [ok]
  change (do return Pat.var ⟨x.name, ← readSort n, x.isSet⟩ : P Pat).run ts = _
  rw [run_after args] <;> rfl

theorem printed_variable {x : Var} (ok : identOK x.name = true) (sort : sortNamesOK x.ty = true) :
    Printed readPat (.var x) (Printer.varText x) := by
  obtain ⟨tokens, emit, _, parse⟩ := printed_sort x.ty sort
  have name := spelling_word ok
  have colon : Punctuation ":" := by simp [Punctuation]
  have all := (name.emits.thenAll colon.begins colon.emits).thenWord emit
  refine ⟨.word (spelling x) :: .word ":" :: tokens, all, name.starts _, ?_⟩
  intro n enough tail stop
  cases n with
  | zero => simp at enough
  | succ n =>
    simp only [List.length_cons] at enough
    exact readPat_var ok (parse n (by omega) tail stop)

end KoreLean.Parser

namespace KoreLean.Parser

theorem EmitsAll.unique {s : String} {ts us : List Token} (h : EmitsAll s ts) (g : EmitsAll s us) :
    ts = us := Except.ok.inj (h.emits.lex.symm.trans g.emits.lex)

def PrintedShape (name : String) (args : List Pat) : Prop :=
  ∀ ts, EmitsAll (Printer.parens (args.map Printer.pattern)) (.word "(" :: ts) →
    ∀ tail, argumentShape name (.word "(" :: (ts ++ tail)) = true

theorem PrintedShape.ordinary {name : String} (h : logicalNames.contains name = false)
    (args : List Pat) : PrintedShape name args := by
  intro ts _ tail
  unfold argumentShape
  split
  all_goals first | rfl | subst_vars; exfalso; revert h; decide

theorem PrintedShape.dv (s : String) : PrintedShape "\\dv" [.lit s] := by
  intro ts emit tail
  have l : Punctuation "(" := by simp [Punctuation]
  have r : Punctuation ")" := by simp [Punctuation]
  have quoted : EmitsAll (Printer.quoted s) [.literal s] := scan_quoted s
  have same : Printer.parens ([Pat.lit s].map Printer.pattern) =
      "(" ++ Printer.quoted s ++ ")" := by
    rw [Printer.parens, Printer.group, List.map_cons, List.map_nil,
      String.intercalate_singleton] <;> rfl
  rw [same] at emit
  have eq := emit.unique ((l.emits.append quoted).append r.emits)
  have rest : ts = [.literal s, .word ")"] := (List.cons.inj eq).2
  rw [rest] <;> rfl

theorem PrintedShape.binder (b : Binder) {x : Var} {p : Pat}
    (name : identOK x.name = true) (varSort : sortNamesOK x.ty = true)
    (body : Printed readPat p (Printer.pattern p)) :
    PrintedShape (Printer.binderName b) [.var x, p] := by
  intro ts emit tail
  obtain ⟨sorts, sortText, _, _⟩ := printed_sort x.ty varSort
  obtain ⟨pat, patText, _, _⟩ := body
  have l : Punctuation "(" := by simp [Punctuation]
  have r : Punctuation ")" := by simp [Punctuation]
  have colon : Punctuation ":" := by simp [Punctuation]
  have comma : Punctuation "," := by simp [Punctuation]
  have pre := ((spelling_word name).emits.thenAll colon.begins colon.emits).thenWord sortText
  have mid := (pre.thenAll comma.begins comma.emits).thenWord patText
  have total := (l.emits.thenWord mid).thenAll r.begins r.emits
  have same : Printer.parens ([Pat.var x,p].map Printer.pattern) =
      "(" ++ (Printer.varText x ++ "," ++ Printer.pattern p) ++ ")" := by
    rw [Printer.parens, Printer.group, List.map_cons, List.map_cons, List.map_nil,
      String.intercalate_cons_cons, String.intercalate_singleton] <;> rfl
  rw [same] at emit
  have eq := emit.unique total
  rw [(List.cons.inj eq).2]
  cases b <;> rfl

theorem readArguments_ok {name : String} {ts : List Token} (n : Nat) (p : P Pat)
    (h : argumentShape name ts = true) :
    (readArguments name n p).run ts = (bracket (n+1) "(" ")" p).run ts := by
  rw [readArguments, run_after (p := (get : P (List Token))) (ts := ts)
    (x := ts) (rest := ts) rfl, h] <;> rfl

end KoreLean.Parser

namespace KoreLean.Parser

theorem readPat_application {name : String} {ss : List KSort} {args : List Pat}
    {sorts pats tail : List Token} (ok : symbolOK name = true) (n : Nat)
    (readS : (bracket (n+1) "{" "}" (readSort n)).run (.word "{" :: sorts) = .ok (ss, pats))
    (shape : argumentShape name pats = true)
    (readP : (bracket (n+1) "(" ")" (readPat n)).run pats = .ok (args, tail)) :
    (readPat (n+1)).run (.word name :: .word "{" :: sorts) =
      (application name ss args).run tail := by
  rw [readPat, readPatWith, run_after (run_next _ _)]
  change (do
    unless symbolOK name do throw s!"invalid symbol '{name}'"
    let sortArgs ← bracket (n+1) "{" "}" (readSort n)
    let patArgs ← readArguments name n (readPat n)
    application name sortArgs patArgs : P Pat).run (.word "{" :: sorts) = _
  rw [ok]
  change (do
    let sortArgs ← bracket (n+1) "{" "}" (readSort n)
    let patArgs ← readArguments name n (readPat n)
    application name sortArgs patArgs : P Pat).run (.word "{" :: sorts) = _
  rw [run_after readS, run_after ((readArguments_ok n (readPat n) shape).trans readP)]

theorem printed_application (name : String) (ss : List KSort) (args : List Pat) (p : Pat)
    (ok : symbolOK name = true) (sorts : ∀ s ∈ ss, sortNamesOK s = true)
    (pats : ∀ q ∈ args, Printed readPat q (Printer.pattern q))
    (made : application name ss args = pure p) (shape : PrintedShape name args) :
    Printed readPat p (Printer.appText name ss (args.map Printer.pattern)) := by
  have brace : Punctuation "{" := Or.inl rfl
  have paren : Punctuation "(" := by simp [Punctuation]
  obtain ⟨sTokens, emitS, readS⟩ := printed_group readSort Printer.sortText ss
    (printed_sorts ss sorts) brace (r := "}") (Or.inl rfl)
  obtain ⟨pTokens, emitP, readP⟩ := printed_group readPat Printer.pattern args
    pats paren (r := ")") (Or.inr (Or.inl rfl))
  have start : Begins (Printer.braces (ss.map Printer.sortText)) :=
    (brace.begins.append _).append _
  have word := wordChars_symbol ok
  have all := (word.emits.thenAll start emitS).append emitP
  refine ⟨.word name :: .word "{" :: (sTokens ++ .word "(" :: pTokens),
    all.emits, word.starts _, ?_⟩
  intro n enough tail _
  cases n with
  | zero => simp at enough
  | succ n =>
    simp only [List.length_cons, List.length_append] at enough
    simp only [List.cons_append, List.append_assoc]
    have parsedP := readP n (by simp only [List.length_cons]; omega) tail
    have parsedS := readS n (by simp only [List.length_cons]; omega)
      (.word "(" :: (pTokens ++ tail))
    rw [readPat_application ok n parsedS (shape pTokens emitP tail) parsedP, made] <;> rfl

theorem application_symbol {name : String} (ordinary : logicalNames.contains name = false)
    (ss : List KSort) (args : List Pat) :
    application name ss args = pure (.app ⟨name, ss⟩ args) := by
  unfold application
  split
  all_goals first
    | simp only [ordinary, Bool.false_eq_true, ite_false] <;> rfl
    | subst_vars; exfalso; revert ordinary; decide

end KoreLean.Parser

namespace KoreLean.Parser

def PrintedPat (p : Pat) : Prop := Printed readPat p (Printer.pattern p)

variable {p q : Pat} {a s : KSort}

private theorem single {p : Pat} (hp : PrintedPat p) :
    ∀ q ∈ [p], Printed readPat q (Printer.pattern q) :=
  List.forall_mem_singleton.mpr hp

private theorem pair {p q : Pat} (hp : PrintedPat p) (hq : PrintedPat q) :
    ∀ r ∈ [p,q], Printed readPat r (Printer.pattern r) :=
  List.forall_mem_cons.mpr ⟨hp, single hq⟩

private theorem one_sort (hs : sortNamesOK s = true) :
    ∀ t ∈ [s], sortNamesOK t = true := List.forall_mem_singleton.mpr hs

private theorem two_sorts (ha : sortNamesOK a = true) (hs : sortNamesOK s = true) :
    ∀ t ∈ [a,s], sortNamesOK t = true := List.forall_mem_cons.mpr ⟨ha, one_sort hs⟩

theorem printed_top (hs : sortNamesOK s = true) : PrintedPat (.top s) :=
  printed_application "\\top" [s] [] (.top s) (by decide) (one_sort hs)
    (by simp) rfl (fun _ _ _ => rfl)

theorem printed_bot (hs : sortNamesOK s = true) : PrintedPat (.bot s) :=
  printed_application "\\bottom" [s] [] (.bot s) (by decide) (one_sort hs)
    (by simp) rfl (fun _ _ _ => rfl)

theorem printed_dv (hs : sortNamesOK s = true) (t : String) : PrintedPat (.dv s t) :=
  printed_application "\\dv" [s] [.lit t] (.dv s t) (by decide) (one_sort hs)
    (single (p := .lit t) (printed_literal t)) rfl (PrintedShape.dv t)

theorem printed_un (op : Unary) (hs : sortNamesOK s = true) (hp : PrintedPat p) :
    PrintedPat (.un op s p) := by
  cases op with
  | neg =>
    exact printed_application "\\not" [s] [p] (.un .neg s p) (by decide) (one_sort hs)
      (single hp) rfl (fun _ _ _ => rfl)
  | next =>
    exact printed_application "\\next" [s] [p] (.un .next s p) (by decide) (one_sort hs)
      (single hp) rfl (fun _ _ _ => rfl)

theorem printed_bin (op : Binary) (hs : sortNamesOK s = true)
    (hp : PrintedPat p) (hq : PrintedPat q) : PrintedPat (.bin op s p q) := by
  have name : symbolOK (Printer.binaryName op) = true := by cases op <;> decide
  have made : application (Printer.binaryName op) [s] [p,q] = pure (.bin op s p q) := by
    cases op <;> rfl
  exact printed_application (Printer.binaryName op) [s] [p,q] (.bin op s p q)
    name (one_sort hs) (pair hp hq) made (by cases op <;> exact fun _ _ _ => rfl)

theorem printed_test (op : TestOp) (ha : sortNamesOK a = true) (hs : sortNamesOK s = true)
    (hp : PrintedPat p) : PrintedPat (.test op a s p) := by
  cases op with
  | ceil =>
    exact printed_application "\\ceil" [a,s] [p] (.test .ceil a s p) (by decide)
      (two_sorts ha hs) (single hp) rfl (fun _ _ _ => rfl)
  | floor =>
    exact printed_application "\\floor" [a,s] [p] (.test .floor a s p) (by decide)
      (two_sorts ha hs) (single hp) rfl (fun _ _ _ => rfl)

theorem printed_cmp (op : CompareOp) (ha : sortNamesOK a = true) (hs : sortNamesOK s = true)
    (hp : PrintedPat p) (hq : PrintedPat q) : PrintedPat (.cmp op a s p q) := by
  cases op with
  | eq =>
    exact printed_application "\\equals" [a,s] [p,q] (.cmp .eq a s p q) (by decide)
      (two_sorts ha hs) (pair hp hq) rfl (fun _ _ _ => rfl)
  | mem =>
    exact printed_application "\\in" [a,s] [p,q] (.cmp .mem a s p q) (by decide)
      (two_sorts ha hs) (pair hp hq) rfl (fun _ _ _ => rfl)

theorem printed_bind (b : Binder) (x : Var) (name : identOK x.name = true)
    (varSort : sortNamesOK x.ty = true) (hs : sortNamesOK s = true)
    (kind : x.isSet = b.fixed) (ty : b.fixed = true → x.ty = s)
    (hp : PrintedPat p) : PrintedPat (.bind b s x p) := by
  have var : PrintedPat (.var x) := printed_variable name varSort
  let ss := if b.fixed then [] else [s]
  have sorts : ∀ t ∈ ss, sortNamesOK t = true := by
    unfold ss
    split
    · simp
    · exact one_sort hs
  have symbol : symbolOK (Printer.binderName b) = true := by cases b <;> decide
  have made : application (Printer.binderName b) ss [.var x,p] = pure (.bind b s x p) := by
    unfold ss
    cases b with
    | ex | all =>
      simp only [Printer.binderName, Binder.fixed, Bool.false_eq_true, ite_false]
      simp only [application, kind, Binder.fixed] <;> rfl
    | mu | nu =>
      have eq := ty rfl
      subst s
      simp only [Printer.binderName, Binder.fixed, ite_true]
      simp only [application, kind, Binder.fixed] <;> rfl
  exact printed_application (Printer.binderName b) ss [.var x,p] (.bind b s x p)
    symbol sorts (pair var hp) made (PrintedShape.binder b name varSort hp)

end KoreLean.Parser

namespace KoreLean.Parser

/-- These are representation conditions. The syntax of an ordinary
    application excludes reserved connective names, and a fixed point
    prints its bound variable's sort as its result sort. -/
def patternNodeOK : Pat → Bool
  | .var x => identOK x.name && sortNamesOK x.ty
  | .lit _ => true
  | .app h _ => symbolOK h.name && !logicalNames.contains h.name && h.sorts.all sortNamesOK
  | .bind b s x _ =>
    identOK x.name && sortNamesOK x.ty && sortNamesOK s &&
      x.isSet == b.fixed && (!b.fixed || x.ty == s)
  | .test _ a s _ | .cmp _ a s _ _ => sortNamesOK a && sortNamesOK s
  | .top s | .bot s | .un _ s _ | .bin _ s _ _ | .dv s _ => sortNamesOK s

def printable (p : Pat) : Bool := p.every patternNodeOK

theorem folded {α : Type} (f : Pat → List α → α) (ps : List Pat) :
    Pat.foldList f ps = ps.map (Pat.fold f) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [Pat.foldList, List.map_cons, ih]

theorem pattern_app (h : Head) (ps : List Pat) :
    Printer.pattern (.app h ps) = Printer.appText h.name h.sorts (ps.map Printer.pattern) := by
  simp only [Printer.pattern, Pat.fold, folded]

mutual
  theorem printed_pattern (p : Pat) (ok : printable p = true) : PrintedPat p := by
    cases p with
    | var x =>
      simp only [printable, Pat.every, Pat.fold, patternNodeOK, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at ok
      exact printed_variable ok.1 ok.2
    | lit s => exact printed_literal s
    | app h ps =>
      simp only [printable, Pat.every, Pat.fold, patternNodeOK, folded, List.all_eq_true,
        List.forall_mem_map, id_eq, Bool.and_eq_true, Bool.not_eq_true'] at ok
      have children := printed_patterns ps ok.2
      unfold PrintedPat
      rw [pattern_app]
      exact printed_application h.name h.sorts ps (.app h ps) ok.1.1.1 ok.1.2 children
        (application_symbol ok.1.1.2 _ _) (PrintedShape.ordinary ok.1.1.2 ps)
    | top s =>
      simp only [printable, Pat.every, Pat.fold, patternNodeOK, List.all_nil, Bool.and_true] at ok
      exact printed_top ok
    | bot s =>
      simp only [printable, Pat.every, Pat.fold, patternNodeOK, List.all_nil, Bool.and_true] at ok
      exact printed_bot ok
    | dv s t =>
      simp only [printable, Pat.every, Pat.fold, patternNodeOK, List.all_nil, Bool.and_true] at ok
      exact printed_dv ok t
    | un op s p =>
      simp only [printable, Pat.every, Pat.fold, patternNodeOK, List.all_cons, List.all_nil,
        id_eq, Bool.and_true, Bool.and_eq_true] at ok
      exact printed_un op ok.1 (printed_pattern p ok.2)
    | test op a s p =>
      simp only [printable, Pat.every, Pat.fold, patternNodeOK, List.all_cons, List.all_nil,
        id_eq, Bool.and_true, Bool.and_eq_true] at ok
      exact printed_test op ok.1.1 ok.1.2 (printed_pattern p ok.2)
    | bin op s p q =>
      simp only [printable, Pat.every, Pat.fold, patternNodeOK, List.all_cons, List.all_nil,
        id_eq, Bool.and_true, Bool.and_eq_true] at ok
      exact printed_bin op ok.1 (printed_pattern p ok.2.1) (printed_pattern q ok.2.2)
    | cmp op a s p q =>
      simp only [printable, Pat.every, Pat.fold, patternNodeOK, List.all_cons, List.all_nil,
        id_eq, Bool.and_true, Bool.and_eq_true] at ok
      exact printed_cmp op ok.1.1 ok.1.2 (printed_pattern p ok.2.1) (printed_pattern q ok.2.2)
    | bind b s x p =>
      simp only [printable, Pat.every, Pat.fold, patternNodeOK, List.all_cons, List.all_nil,
        id_eq, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at ok
      have ty : b.fixed = true → x.ty = s := by
        intro fixed
        simpa [fixed] using ok.1.2
      exact printed_bind b x ok.1.1.1.1.1 ok.1.1.1.1.2 ok.1.1.1.2 ok.1.1.2 ty
        (printed_pattern p ok.2)

  theorem printed_patterns (ps : List Pat) (ok : ∀ p ∈ ps, printable p = true) :
      ∀ p ∈ ps, PrintedPat p := by
    cases ps with
    | nil => exact fun _ h => False.elim (List.not_mem_nil h)
    | cons p ps =>
      rw [List.forall_mem_cons]
      exact ⟨printed_pattern p (ok p (.head _)),
        printed_patterns ps (fun q hq => ok q (.tail _ hq))⟩
end

theorem parse_pattern (p : Pat) (ok : printable p = true) :
    pattern (Printer.pattern p) = .ok p :=
  Printed.parse (printed_pattern p ok)

theorem pattern_injective {p q : Pat} (hp : printable p = true) (hq : printable q = true)
    (same : Printer.pattern p = Printer.pattern q) : p = q := by
  have h := congrArg pattern same
  rw [parse_pattern p hp, parse_pattern q hq] at h
  exact Except.ok.inj h

end KoreLean.Parser
