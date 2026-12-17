import KoreLean.SelfHost.Fidelity.Written.Parser

namespace KoreLean.SelfHost.Written.Fidelity.Gives

open KoreLean.SelfHost.Fidelity (AppFor AttrsFor SentenceFor ModuleFor DefinitionFor)
open Parser.Verbatim (reader)

theorem application (n : Nat) (reason : String) :
    Gives (Parser.applicationPatternWith reader n reason) (AppFor Good) := by
  unfold Parser.applicationPatternWith
  refine advance ?_
  intro token
  cases token with
  | literal _ => exact failure _
  | word name =>
    simp only
    cases allowed : (Parser.symbolOK name && !Parser.logicalNames.contains name) with
    | false => exact failure _
    | true =>
      refine advance ?_
      intro brace
      cases brace with
      | false => exact failure _
      | true =>
        refine advance ?_
        intro ss
        refine ((pattern n).group (n+1) "(" ")").bind ?_
        intro ps args
        refine pure_ok ?_
        exact args

theorem attributes (n : Nat) : Gives (Parser.attrsWith reader n) (AttrsFor Good) :=
  (application n "expected an attribute application").group n "[" "]"

theorem declaration (n : Nat) (tag : String) :
    Gives (Parser.readSymbolWith reader n tag) (SentenceFor Good) := by
  unfold Parser.readSymbolWith
  refine advance ?_
  intro name
  refine advance ?_
  intro params
  refine advance ?_
  intro args
  refine advance ?_
  intro _
  refine advance ?_
  intro result
  cases aliasTag : (tag == "alias") with
  | false =>
    refine (attributes n).bind ?_
    intro a attrs
    refine pure_ok ?_
    exact attrs
  | true =>
    refine advance ?_
    intro _
    refine (application n "kk:t419-alias-sentence").bind ?_
    intro lhs left
    refine advance ?_
    intro _
    refine advance ?_
    intro _
    refine (pattern n).bind ?_
    intro rhs right
    refine (attributes n).bind ?_
    intro a attrs
    refine pure_ok ?_
    exact ⟨rfl,left,right,attrs⟩

theorem sentence (n : Nat) : Gives (Parser.sentenceWith reader n) (SentenceFor Good) := by
  unfold Parser.sentenceWith
  refine advance ?_
  intro tag
  split <;> subst_vars
  · refine advance ?_
    intro name
    refine (attributes n).bind ?_
    intro a attrs
    refine pure_ok ?_
    exact attrs
  · refine advance ?_
    intro name
    refine advance ?_
    intro params
    refine (attributes n).bind ?_
    intro a attrs
    refine pure_ok ?_
    exact attrs
  · refine advance ?_
    intro name
    refine advance ?_
    intro params
    refine (attributes n).bind ?_
    intro a attrs
    refine pure_ok ?_
    exact attrs
  · exact declaration n "symbol"
  · exact declaration n "hooked-symbol"
  · exact declaration n "alias"
  · refine advance ?_
    intro params
    refine (pattern n).bind ?_
    intro body ok
    refine (attributes n).bind ?_
    intro a attrs
    refine pure_ok ?_
    exact ⟨ok,attrs⟩
  · refine advance ?_
    intro params
    refine (pattern n).bind ?_
    intro body ok
    refine (attributes n).bind ?_
    intro a attrs
    refine pure_ok ?_
    exact ⟨ok,attrs⟩
  · first
    | exact failure _
    | split <;> subst_vars <;> first | contradiction | exact failure _

theorem sentences (n : Nat) (acc : List Sentence) (ok : All (SentenceFor Good) acc) :
    Gives (Parser.sentencesWith reader acc n) (All (SentenceFor Good)) := by
  induction n generalizing acc with
  | zero => exact failure _
  | succ n ih =>
    rw [Parser.sentencesWith]
    refine advance ?_
    intro done
    cases done with
    | true =>
      refine advance ?_
      intro _
      refine pure_ok ?_
      exact fun s h => ok s (List.mem_reverse.mp h)
    | false =>
      refine (sentence n).bind ?_
      intro s valid
      exact ih (s :: acc) (List.forall_mem_cons.mpr ⟨valid,ok⟩)

theorem modules (n : Nat) (acc : List KModule) (ok : All (ModuleFor Good) acc) :
    Gives (Parser.modulesWith reader acc n) (All (ModuleFor Good)) := by
  induction n generalizing acc with
  | zero => exact failure _
  | succ n ih =>
    rw [Parser.modulesWith]
    refine advance ?_
    intro input
    cases empty : input.isEmpty with
    | true =>
      refine pure_ok ?_
      exact fun m h => ok m (List.mem_reverse.mp h)
    | false =>
      refine advance ?_
      intro _
      refine advance ?_
      intro name
      refine (sentences n [] (fun _ h => False.elim (List.not_mem_nil h))).bind ?_
      intro ss valid
      refine (attributes n).bind ?_
      intro a attrs
      apply ih
      exact List.forall_mem_cons.mpr ⟨⟨valid,attrs⟩,ok⟩

theorem definitionBody (n : Nat) :
    Gives (Parser.definitionBody reader n) (DefinitionFor Good) := by
  unfold Parser.definitionBody
  refine (attributes n).bind ?_
  intro a attrs
  refine (modules n [] (fun _ h => False.elim (List.not_mem_nil h))).bind ?_
  intro ms valid
  cases empty : ms.isEmpty with
  | true => exact failure _
  | false =>
    refine pure_ok ?_
    exact ⟨attrs,valid⟩

theorem definition {text : String} {d : Definition}
    (ok : Parser.Verbatim.definition text = .ok d) : DefinitionFor Good d := by
  unfold Parser.Verbatim.definition at ok
  cases scanned : Parser.Verbatim.tokens text with
  | error _ => rw [scanned] at ok; contradiction
  | ok ts =>
    rw [scanned] at ok
    exact tokens (reader := Parser.definitionBody reader) (ts := ts) definitionBody ok

end KoreLean.SelfHost.Written.Fidelity.Gives
