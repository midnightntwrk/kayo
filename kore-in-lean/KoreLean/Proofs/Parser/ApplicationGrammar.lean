import KoreLean.Proofs.Parser.Complete

namespace KoreLean.Parser

/-- Ordinary applications are a separate grammar production for attributes
    and the left side of alias declarations. The arguments may still use sugar. -/
inductive ApplicationSyntax : List Token → Pat → Prop where
  | app (name : String) (ss : List KSort) (parts : List (Fragment Pat))
      (headOK : symbolOK name = true) (ordinary : logicalNames.contains name = false)
      (sorts : ∀ s ∈ ss, sortNamesOK s = true)
      (children : ∀ child ∈ parts, PatternSyntax child.tokens child.value) :
      ApplicationSyntax (.word name :: (wrapped "{" "}" (ss.map sortTokens) ++
        wrapped "(" ")" (parts.map Fragment.tokens)))
        (.app ⟨name,ss⟩ (parts.map Fragment.value))

inductive AttrSyntax : List Token → Attrs → Prop where
  | list (parts : List (Fragment Pat))
      (good : ∀ v ∈ parts, ApplicationSyntax v.tokens v.value) :
      AttrSyntax (wrapped "[" "]" (parts.map Fragment.tokens)) (parts.map Fragment.value)

theorem applicationPattern_sound (n : Nat) (reason : String) :
    Produces (applicationPattern n reason) ApplicationSyntax := by
  intro ts p tail ok
  rw [applicationPattern, applicationPatternWith] at ok
  obtain ⟨t, rest, tok, after⟩ := bind_ok ok
  rw [next_ok tok]
  cases t with
  | literal _ => contradiction
  | word name =>
    change (do
      unless symbolOK name && !logicalNames.contains name do throw reason
      unless ← atWord "{" do throw reason
      let ss ← bracket (n+1) "{" "}" (readSort n)
      let ps ← bracket (n+1) "(" ")" (readPat n)
      return Pat.app ⟨name,ss⟩ ps : P Pat).run rest = .ok (p, tail) at after
    cases allowed : (symbolOK name && !logicalNames.contains name) with
    | false => rw [allowed] at after; contradiction
    | true =>
      rw [allowed] at after
      change (do
        unless ← atWord "{" do throw reason
        let ss ← bracket (n+1) "{" "}" (readSort n)
        let ps ← bracket (n+1) "(" ")" (readPat n)
        return Pat.app ⟨name,ss⟩ ps : P Pat).run rest = .ok (p, tail) at after
      rw [run_after (peek "{" rest)] at after
      cases found : (rest.head? == some (.word "{")) with
      | false => rw [found] at after; contradiction
      | true =>
        rw [found] at after
        change (do
          let ss ← bracket (n+1) "{" "}" (readSort n)
          let ps ← bracket (n+1) "(" ")" (readPat n)
          return Pat.app ⟨name,ss⟩ ps : P Pat).run rest = .ok (p, tail) at after
        obtain ⟨ss, mid, hss, later⟩ := bind_ok after
        obtain ⟨ps, post, hps, done⟩ := bind_ok later
        change (Except.ok (Pat.app ⟨name,ss⟩ ps, post) : Except String _) = .ok (p, tail) at done
        have pair := Prod.mk.inj (Except.ok.inj done)
        obtain ⟨sorts, pre⟩ := (readSort_sound n).bracket (n+1) "{" "}" rest ss mid hss
        obtain ⟨parts, eq, children, suf⟩ := (readPat_sound n).bracket (n+1) "(" ")" hps
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at allowed
        rw [← pair.1, ← pair.2, eq]
        refine ⟨_, .app name ss parts allowed.1 allowed.2 sorts children, ?_⟩
        rw [pre, suf, List.cons_append, List.append_assoc]

private theorem run_applicationPattern {name : String} {ss : List KSort} {ps : List Pat}
    {ts mid tail : List Token} {n : Nat}
    (ok : (symbolOK name && !logicalNames.contains name) = true)
    (readS : (bracket (n+1) "{" "}" (readSort n)).run (.word "{" :: ts) = .ok (ss, mid))
    (readP : (bracket (n+1) "(" ")" (readPat n)).run mid = .ok (ps, tail))
    (reason : String) :
    (applicationPattern n reason).run (.word name :: .word "{" :: ts) =
      .ok (.app ⟨name,ss⟩ ps, tail) := by
  rw [applicationPattern, applicationPatternWith, run_after (run_next _ _)]
  change (do
    unless symbolOK name && !logicalNames.contains name do throw reason
    unless ← atWord "{" do throw reason
    let sorts ← bracket (n+1) "{" "}" (readSort n)
    let args ← bracket (n+1) "(" ")" (readPat n)
    return Pat.app ⟨name, sorts⟩ args : P Pat).run (.word "{" :: ts) = _
  rw [ok]
  change (do
    let sorts ← bracket (n+1) "{" "}" (readSort n)
    let args ← bracket (n+1) "(" ")" (readPat n)
    return Pat.app ⟨name, sorts⟩ args : P Pat).run (.word "{" :: ts) = _
  rw [run_after readS, run_after readP] <;> rfl

theorem ApplicationSyntax.starts {ts : List Token} {p : Pat} (h : ApplicationSyntax ts p) :
    StartsItem ts := by
  cases h with
  | app _ _ _ name _ _ _ => exact (wordChars_symbol name).starts _

theorem ApplicationSyntax.accepts {ts : List Token} {p : Pat} (h : ApplicationSyntax ts p)
    (reason : String) (n : Nat) (enough : ts.length ≤ n) (tail : List Token) :
    (applicationPattern n reason).run (ts ++ tail) = .ok (p, tail) := by
  cases h with
  | app name ss parts good ordinary sorts children =>
    simp only [List.length_cons, List.length_append] at enough
    let mid := wrapped "(" ")" (parts.map Fragment.tokens) ++ tail
    have readS := accepts_sortGroup sorts (n := n) (by omega) mid
    have readP := accepts_args children (fun v hv => (children v hv).accepts) (n := n)
      (by omega) tail
    have ok : (symbolOK name && !logicalNames.contains name) = true := by rw [good, ordinary]; rfl
    rw [List.cons_append, List.append_assoc]
    exact run_applicationPattern (ts := (separated (ss.map sortTokens) ++ [.word "}"]) ++ mid)
      ok readS readP reason

theorem attrs_sound (n : Nat) : Produces (attrs n) AttrSyntax := by
  intro ts a tail ok
  unfold attrs attrsWith at ok
  obtain ⟨parts, rfl, syntaxOK, eq⟩ :=
    (applicationPattern_sound n "expected an attribute application").bracket n "[" "]" ok
  exact ⟨_, .list parts syntaxOK, eq⟩

theorem AttrSyntax.endSort {ts : List Token} {a : Attrs} (ok : AttrSyntax ts a)
    (tail : List Token) : SortEnd (ts ++ tail) := by
  cases ok
  rfl

theorem AttrSyntax.accepts {ts : List Token} {a : Attrs} (ok : AttrSyntax ts a)
    (n : Nat) (enough : ts.length ≤ n) (tail : List Token) :
    (attrs n).run (ts ++ tail) = .ok (a, tail) := by
  cases ok with
  | list parts good =>
    exact accepts_group (parser := fun n => applicationPattern n "expected an attribute application")
      (l := "[") (r := "]") (parts := parts) (.inr (.inr rfl)) (fun v hv => (good v hv).starts)
      (fun v hv n h tail _ => (good v hv).accepts _ n h tail) enough enough tail

end KoreLean.Parser
