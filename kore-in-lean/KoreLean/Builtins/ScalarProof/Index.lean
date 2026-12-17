import KoreLean.Builtins.Interface
import KoreLean.Proofs.Scope.Lookup

namespace KoreLean.Builtin

/-- The concrete syntax permits a hooked symbol, never a hooked alias.
    No order or uniqueness assumption on declarations is needed here. -/
theorem HookIndex.ofSentences {ss : List Sentence}
    (aliases : ∀ d l r, Sentence.aliasDecl d l r ∈ ss → d.hooked = false) :
    HookIndex (Signature.ofSentences ss) := by
  intro n d found hooked
  obtain ⟨origin, name⟩ := Signature.symbol_origin found
  refine ⟨?_, name⟩
  rw [Signature.mem_declarations, Signature.sentences_ofSentences]
  rcases origin with sym | ⟨l, r, aliasMem⟩
  · exact sym
  · rw [aliases d l r aliasMem] at hooked
    contradiction

theorem HookIndex.ofModule {defn : Definition} {root : String}
    (aliases : ∀ d l r, Sentence.aliasDecl d l r ∈ (Signature.ofModule defn root).sentences →
      d.hooked = false) : HookIndex (Signature.ofModule defn root) := by
  unfold Signature.ofModule at *
  rw [Signature.sentences_ofSentences] at aliases
  exact .ofSentences aliases

end KoreLean.Builtin
