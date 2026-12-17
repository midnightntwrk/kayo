import KoreLean.Builtins.Collections.Roles
import KoreLean.Proofs.Scope.Lookup

namespace KoreLean.Builtin.Collections

/-- A model of a concrete definition need only supply the graphs of its
    declared operations. Check all modules, including those outside the scope. -/
theorem Named.inSource {x : Request} {h ts s k}
    (present : Named x.signature h ts s k) :
    x.definition.modules.any (fun m => m.sentences.any fun
      | .symbol d => hookName? d.attrs == some k
      | _ => false) = true := by
  obtain ⟨d,⟨decl,_,_,_⟩,hook⟩ := present
  rw [Request.signature,Signature.declarations,Signature.ofModule,Signature.sentences_ofSentences] at decl
  obtain ⟨sentence,mem,eq⟩ := List.mem_filterMap.mp decl
  obtain ⟨m,scope,found⟩ := List.mem_flatMap.mp mem
  refine List.any_eq_true.mpr ⟨m,(List.mem_filter.mp scope).1, List.any_eq_true.mpr
    ⟨sentence,found,?_⟩⟩
  cases sentence <;> try contradiction
  cases eq
  exact beq_iff_eq.mpr hook

end KoreLean.Builtin.Collections
