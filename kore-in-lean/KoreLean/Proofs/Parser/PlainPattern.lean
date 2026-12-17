import KoreLean.Proofs.Parser.Plain

namespace KoreLean.Parser.Surface.Agrees

theorem args {p q : P Pat} (item : Agrees p q) (name : String) (n : Nat) :
    Agrees (readArguments name n p) (readArguments name n q) := by
  unfold readArguments
  apply getTokens.bind
  intro input
  cases h : argumentShape name input with
  | false => exact rejects _
  | true => exact item.group _ _ _

theorem build {name : String} (plain : isAssoc (.word name) = false)
    (ss : List KSort) (ps : List Pat) :
    Agrees (application name ss ps) (retain name ss ps) := by
  have eq : retain name ss ps = application name ss ps := by
    unfold retain
    split
    · subst_vars; contradiction
    · subst_vars; contradiction
    · rfl
  rw [eq]
  exact unchanged _ fun _ _ _ ok => (application_sound ok).2

private def varTail (n : Nat) (name : String) : P Pat := do
  expect ":"
  let (v, setVar) := extract name
  unless identOK v do throw "invalid variable name"
  return Pat.var ⟨v, ← readSort n, setVar⟩

private theorem variableBranch (n : Nat) (name : String) :
    Agrees (varTail n name) (varTail n name) := by
  unfold varTail
  apply (wants ":").bind
  intro _
  cases h : extract name with
  | mk v kind =>
    dsimp only
    cases allowed : identOK v with
    | false => exact rejects _
    | true =>
      apply (sort n).bind
      intro _
      exact returns _

theorem pattern (n : Nat) : Agrees (readPat n) (readPatWith retain n) := by
  induction n with
  | zero => exact rejects _
  | succ n ih =>
    rw [readPat]
    unfold readPatWith
    apply afterToken
    intro token plain
    cases token with
    | literal _ => exact returns _
    | word name =>
      apply (look ":").bind
      intro colon
      cases colon with
      | true => exact variableBranch n name
      | false =>
        cases allowed : symbolOK name with
        | false => exact rejects _
        | true =>
          apply ((sort n).group (n+1) "{" "}").bind
          intro ss
          apply (ih.args name n).bind
          intro ps
          exact build plain ss ps

theorem applicationPattern (n : Nat) (reason : String) :
    Agrees (Parser.applicationPattern n reason)
      (applicationPatternWith (readPatWith retain) n reason) := by
  rw [Parser.applicationPattern]
  unfold applicationPatternWith
  apply afterToken
  intro token _
  cases token with
  | literal _ => exact rejects _
  | word name =>
    dsimp only
    cases allowed : (symbolOK name && !logicalNames.contains name) with
    | false => exact rejects _
    | true =>
      apply (look "{").bind
      intro brace
      cases brace with
      | false => exact rejects _
      | true =>
        apply ((sort n).group (n+1) "{" "}").bind
        intro ss
        apply ((pattern n).group (n+1) "(" ")").bind
        intro ps
        exact returns _

end KoreLean.Parser.Surface.Agrees
