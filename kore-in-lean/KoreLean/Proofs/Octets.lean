import KoreLean.Proofs.Cardinality
import KoreLean.Builtins.Octets.Conversions

namespace KoreLean.Builtin.Octets

/-- The argument exists independently of the byte conversion graphs. -/
theorem Enumerated.nullary {x : Request} {std : Standard} {w : Frame} {s : KSort} {h : Head}
    (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled x.signature ⟨h,[],s⟩)
    (evidence : Enumerated x.signature w.choice s h) : ∃ v, Nullary w.M h v := by
  have laws : AttributeLaws x.signature w.choice w.M := hw.2.1 ▸ hw.2.2.2.text.attributes
  have one : Cardinality.OneValue w.M ⟨h,[],s⟩ := by
    obtain ⟨d,decl,reason⟩ := evidence
    rcases reason with ⟨ctor,mode⟩|⟨fn,mode⟩|written
    · exact Cardinality.oneValue_iff.mpr (laws.ctorCount d _ decl ctor mode)
    · exact Cardinality.oneValue_iff.mpr (laws.functional d _ decl fn mode)
    · obtain ⟨f,mem,ok⟩ := List.any_eq_true.mp written
      obtain ⟨fact,body⟩ := Bool.and_eq_true_iff.mp ok
      refine Cardinality.written valid hw typed mem (Bool.and_eq_true_iff.mp fact).1 ?_
      split at body <;> try contradiction
      next _ v _ _ y g eq =>
        simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at body
        obtain ⟨⟨⟨⟨elem,rfl⟩,_⟩,_⟩,rfl⟩ := body
        have ground : g.sorts.all KSort.ground = true :=
          List.all_eq_true.mpr fun t ht => x.signature.sortOK_ground t (List.all_eq_true.mp typed.2 t ht)
        rw [eq]
        simp [Exec.writtenFunction?,Exec.simpleVars?,elem,ground,guard]
  obtain ⟨v,rel⟩ := one [] trivial
  exact ⟨v,fun z => (rel z).trans eq_comm⟩

end KoreLean.Builtin.Octets
