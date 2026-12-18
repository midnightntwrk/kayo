import KoreLean.Proofs.Parser.SurfaceComplete

/-! A small tactic for generated client bindings. Check the character
    list against the included source by UTF-8 encoding, then evaluate
    the lexer and grammar on lists. A stale literal fails the first
    equality even if its parsed tree has not changed. -/

namespace KoreLean.Proofs.SourceProof

/-- The literal is an untrusted witness emitted by a generator. The
    goal fixes the input independently, for instance via include_str. -/
scoped macro "kore_views " src:term:max " using " spelling:str : tactic => do
  let chars : Lean.Term := Lean.quote spelling.getString.toList
  `(tactic| (
    have eq : String.toList $src = $chars := by
      apply String.ofList_injective
      rw [String.ofList_toList]
      rfl
    first | rw [Parser.Surface.definitionViews] | rw [Parser.Surface.startViews]
    rw [Parser.Surface.views, Parser.lex, eq]
    rfl))

open Parser

/-- For ordinary inputs with identical written and normalized trees,
    separate the text proofs from P1 and the checks on written heads. -/
theorem accepted {text start : String} {x : Request}
    (body : Surface.definitionViews text = .ok ⟨x.definition, .ok x.definition⟩)
    (initial : Surface.startViews start = .ok ⟨x.start, .ok x.start⟩)
    (valid : P1.Answerable x)
    (aliases : x.definition.modules.all (fun m => m.sentences.all Surface.aliasArgs) = true)
    (decl : Surface.checkDefinition x.definition = none)
    (entry : Surface.checkStart x.signature x.start = none)
    (fresh : x.writtenCensus = [] := by rfl) (mode : x.evalMode = .auto := by rfl) :
    surfaceRequest text x.root start x.readings = .ok (.accepted x) := by
  obtain ⟨written, normalized⟩ := Surface.definitionViews_ok body
  obtain ⟨raw, parsed⟩ := Surface.startViews_ok initial
  apply Surface.complete _ valid
  · exact ⟨⟨_, written, fun m hm => List.all_eq_true.mp (List.all_eq_true.mp aliases m hm),
      Surface.checkDefinition_across decl⟩, _, raw, (Surface.checkStart_iff _ _).mp entry⟩
  · exact ⟨rfl, rfl, fresh, mode, (definition_source_iff _ _).mp normalized,
      (pattern_source_iff _ _).mp parsed⟩

end KoreLean.Proofs.SourceProof
