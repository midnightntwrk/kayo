import KoreLean.Proofs.Parser.PlainPattern

namespace KoreLean.Parser.Surface.Agrees

theorem attributes (n : Nat) : Agrees (attrs n) (attrsWith (readPatWith retain) n) :=
  (applicationPattern n "expected an attribute application").group n "[" "]"

theorem declaration (n : Nat) (key : String) :
    Agrees (readSymbol n key) (readSymbolWith (readPatWith retain) n key) := by
  rw [readSymbol]
  unfold readSymbolWith
  apply symbolName.bind
  intro name
  apply (identifier.group n "{" "}").bind
  intro params
  apply ((sort n).group n "(" ")").bind
  intro tys
  apply (wants ":").bind
  intro _
  apply (sort n).bind
  intro result
  cases aliasTag : (key == "alias") with
  | false =>
    apply (attributes n).bind
    intro a
    exact returns _
  | true =>
    apply (wants "where").bind
    intro _
    apply (applicationPattern n "kk:t419-alias-sentence").bind
    intro lhs
    apply (wants ":").bind
    intro _
    apply (wants "=").bind
    intro _
    apply (pattern n).bind
    intro rhs
    apply (attributes n).bind
    intro a
    exact returns _

theorem sentence (n : Nat) :
    Agrees (Parser.sentence n) (sentenceWith (readPatWith retain) n) := by
  rw [Parser.sentence]
  unfold sentenceWith
  apply tag.bind
  intro key
  split <;> subst_vars
  · apply identifier.bind
    intro name
    apply (attributes n).bind
    intro a
    exact returns _
  · apply identifier.bind
    intro name
    apply (identifier.group n "{" "}").bind
    intro params
    apply (attributes n).bind
    intro a
    exact returns _
  · apply identifier.bind
    intro name
    apply (identifier.group n "{" "}").bind
    intro params
    apply (attributes n).bind
    intro a
    exact returns _
  · exact declaration n "symbol"
  · exact declaration n "hooked-symbol"
  · exact declaration n "alias"
  · apply (identifier.group n "{" "}").bind
    intro params
    apply (pattern n).bind
    intro body
    apply (attributes n).bind
    intro a
    exact returns _
  · apply (identifier.group n "{" "}").bind
    intro params
    apply (pattern n).bind
    intro body
    apply (attributes n).bind
    intro a
    exact returns _
  · first
    | exact rejects _
    | split <;> subst_vars <;> first | contradiction | exact rejects _

theorem body (acc : List Sentence) (n : Nat) :
    Agrees (sentences acc n) (sentencesWith (readPatWith retain) acc n) := by
  induction n generalizing acc with
  | zero => exact rejects _
  | succ n ih =>
    rw [sentences]
    unfold sentencesWith
    apply (look "endmodule").bind
    intro done
    cases done with
    | true =>
      apply (wants "endmodule").bind
      intro _
      exact returns _
    | false =>
      apply (sentence n).bind
      intro s
      exact ih (s :: acc)

theorem modules (acc : List KModule) (n : Nat) :
    Agrees (Parser.modules acc n) (modulesWith (readPatWith retain) acc n) := by
  induction n generalizing acc with
  | zero => exact rejects _
  | succ n ih =>
    rw [Parser.modules]
    unfold modulesWith
    apply getTokens.bind
    intro ts
    cases empty : ts.isEmpty with
    | true => exact returns _
    | false =>
      apply (wants "module").bind
      intro _
      apply identifier.bind
      intro name
      apply (body [] n).bind
      intro ss
      apply (attributes n).bind
      intro a
      exact ih (⟨name, ss, a⟩ :: acc)

theorem definition (n : Nat) :
    Agrees (definitionBody readPat n) (definitionBody (readPatWith retain) n) := by
  unfold definitionBody
  apply (attributes n).bind
  intro a
  apply (modules [] n).bind
  intro ms
  cases empty : ms.isEmpty with
  | true => exact rejects _
  | false => exact returns _

end KoreLean.Parser.Surface.Agrees
