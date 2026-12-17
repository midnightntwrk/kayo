import KoreLean.SelfHost.Fidelity.Fields

namespace KoreLean.SelfHost.Fidelity

namespace Codec

variable (c : Codec)

def unAttrs : Pat → Attrs
  | .app _ [rows] => (unroll rows).map c.lhs
  | _ => []

theorem attrs_ok (a : Attrs) (ok : AttrsFor c.good a) :
    c.unAttrs (attrsWith c.emit a) = a := by
  change (unroll (seqOf "AppList" (a.map (applicationWith c.emit)))).map c.lhs = a
  rw [unroll_seq]
  exact map_recover (applicationWith c.emit) c.lhs c.lhs_ok a ok

private def unDecl (hooked : Bool) (h ts s a : Pat) : SymbolDecl :=
  let header := unHead h
  ⟨header.1, header.2, unSorts ts, unSort s, hooked, c.unAttrs a⟩

private def unSortDecl (hooked : Bool) (n ns a : Pat) : SortDecl :=
  ⟨unId n, unParams ns, hooked, c.unAttrs a⟩

def unSentence : Pat → Sentence
  | .app _ [n,a] => .imports (unId n) (c.unAttrs a)
  | .app h [x,y,a] =>
    if h.name == "Lblkore'Apos'Axiom" then .ax ⟨unParams x, c.body y, c.unAttrs a⟩
    else if h.name == "Lblkore'Apos'Claim" then .claim ⟨unParams x, c.body y, c.unAttrs a⟩
    else .sortDecl (unSortDecl c (h.name == "Lblkore'Apos'HookedSortDecl") x y a)
  | .app h [head,ts,s,a] =>
    .symbol (unDecl c (h.name == "Lblkore'Apos'HookedSymbolDecl") head ts s a)
  | .app _ [head,ts,s,l,r,a] => .aliasDecl (unDecl c false head ts s a) (c.lhs l) (c.body r)
  | _ => default

def unModule : Pat → KModule
  | .app _ [n,ss,a] => ⟨unId n, (unroll ss).map c.unSentence, c.unAttrs a⟩
  | _ => default

def unDefinition : Pat → Definition
  | .app _ [a,ms] => ⟨c.unAttrs a, (unroll ms).map c.unModule⟩
  | _ => default

private theorem unDecl_profile (d : SymbolDecl) (ok : AttrsFor c.good d.attrs) :
    unDecl c d.hooked (node "Head" [symbol d.name, params d.params])
      (seqOf "Sorts" (d.args.map sort)) (sort d.result) (attrsWith c.emit d.attrs) = d := by
  simp only [unDecl, unHead_head, unSorts_sorts, unSort_sort, c.attrs_ok _ ok] <;> rfl

private theorem unSortDecl_profile (d : SortDecl) (ok : AttrsFor c.good d.attrs) :
    unSortDecl c d.hooked (ident d.name) (params d.params) (attrsWith c.emit d.attrs) = d := by
  rw [unSortDecl, unId_ident, unParams_params, c.attrs_ok _ ok]

theorem unSentence_sentence (s : Sentence) (ok : SentenceFor c.good s) :
    c.unSentence (sentenceWith c.emit s) = s := by
  cases s with
  | imports n a =>
    change Sentence.imports n (c.unAttrs (attrsWith c.emit a)) = _
    rw [c.attrs_ok a ok]
  | sortDecl d =>
    have h := unSortDecl_profile c d ok
    cases d with
    | mk n ns hooked a =>
      cases hooked <;> exact congrArg Sentence.sortDecl h
  | symbol d =>
    have h := unDecl_profile c d ok
    cases d with
    | mk n ns args result hooked a =>
      cases hooked <;> exact congrArg Sentence.symbol h
  | aliasDecl d l r =>
    obtain ⟨off, left, right, atts⟩ := ok
    have decl := unDecl_profile c d atts
    rw [off] at decl
    change Sentence.aliasDecl
      (unDecl c false (node "Head" [symbol d.name, params d.params])
        (seqOf "Sorts" (d.args.map sort)) (sort d.result) (attrsWith c.emit d.attrs))
      (c.lhs (applicationWith c.emit l)) (c.body (c.emit r)) = _
    rw [decl, c.lhs_ok l left, c.body_ok r right]
  | ax f =>
    obtain ⟨body, atts⟩ := ok
    change Sentence.ax ⟨unParams (params f.params), c.body (c.emit f.body),
      c.unAttrs (attrsWith c.emit f.attrs)⟩ = _
    rw [unParams_params, c.body_ok _ body, c.attrs_ok _ atts]
  | claim f =>
    obtain ⟨body, atts⟩ := ok
    change Sentence.claim ⟨unParams (params f.params), c.body (c.emit f.body),
      c.unAttrs (attrsWith c.emit f.attrs)⟩ = _
    rw [unParams_params, c.body_ok _ body, c.attrs_ok _ atts]

theorem unModule_module (m : KModule) (ok : ModuleFor c.good m) :
    c.unModule (moduleWith c.emit m) = m := by
  change KModule.mk m.name
    ((unroll (seqOf "Sentences" (m.sentences.map (sentenceWith c.emit)))).map c.unSentence)
    (c.unAttrs (attrsWith c.emit m.attrs)) = m
  rw [unroll_seq, map_recover (sentenceWith c.emit) c.unSentence c.unSentence_sentence m.sentences ok.1,
    c.attrs_ok _ ok.2]

/-- Recovery does not filter by visibility or P1. Every sentence in every
    module survives, including claims, unimported modules and attributes. -/
theorem unDefinition_definition (d : Definition) (ok : DefinitionFor c.good d) :
    c.unDefinition (definitionWith c.emit d) = d := by
  change Definition.mk (c.unAttrs (attrsWith c.emit d.attrs))
    ((unroll (seqOf "Modules" (d.modules.map (moduleWith c.emit)))).map c.unModule) = d
  rw [unroll_seq, map_recover (moduleWith c.emit) c.unModule c.unModule_module d.modules ok.2,
    c.attrs_ok _ ok.1]


end Codec

abbrev unDefinition := normal.unDefinition

theorem unDefinition_definition (d : Definition) (ok : DefinitionOK d) :
    unDefinition (definition d) = d :=
  normal.unDefinition_definition d ok

end KoreLean.SelfHost.Fidelity
