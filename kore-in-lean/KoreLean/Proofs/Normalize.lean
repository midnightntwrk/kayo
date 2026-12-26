import KoreLean.Proofs.Sweep.Expand
import KoreLean.Proofs.Normalize.Reduction
import KoreLean.Proofs.EquationIndex

namespace KoreLean.Exec.Normalize

variable {x : Request} {std : Standard} {w : Frame} {host : Builtin.Host}

/-- Each written closed equality holds in the model, and completion
    only rewrites a side by equalities already held. -/
theorem ties (valid : P1.Answerable x) (hw : w.Realizes std x) :
    ∀ e ∈ (Context.make x host).info.ties, TieLaw x.signature w.M e := by
  apply Tie.complete
  intro e listed
  obtain ⟨f, picked, hit⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp listed)
  obtain ⟨source, ok⟩ := List.mem_filter.mp picked
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨_, kept⟩, safe⟩ := ok
  obtain ⟨eqn, option, sides⟩ := List.mem_filterMap.mp hit
  refine Tie.sides ?_ sides
  rcases List.mem_append.mp option with front | back
  · rcases List.mem_append.mp front with written | later
    · exact Equation.candidate_supported valid hw (Signature.mem_axioms.mp source) kept safe
        (Option.mem_toList.mp written)
    · exact Equation.derived_supported valid hw source kept safe later
  · exact Equation.mirrored_supported valid hw source kept safe back

theorem indexes (valid : P1.Answerable x) (hw : w.Realizes std x) :
    Equations (Context.make x host) w.M where
  normal := fun _ _ found _ mem => Context.equation_sound valid hw found mem
  overload := fun _ _ found _ _ mem => Context.coercion_sound valid hw found mem
  ties := ties valid hw
  covers := fun _ _ mem => ((Written.Indexed.of_frame valid hw).noJunk mem).1

theorem of_basis (valid : P1.Answerable x) (hw : w.Realizes std x)
    (b : Basis (Context.make x host) w.M) :
    Preserves x.signature w.M (Context.make x host).normalize :=
  normalize b (separates valid hw b.tokens) (indexes valid hw)

/-- All supported equation and overload reductions are derived from the
    written theory. No totality or completeness of the host is needed. -/
theorem default_host (valid : P1.Answerable x) (hw : w.Realizes std x)
    (laws : Builtin.defaultPlugin.spec x.signature w.choice w.M) :
    Preserves x.signature w.M (Context.make x Builtin.defaultHost).normalize :=
  of_basis valid hw (Basis.default_host valid hw laws)

theorem source (valid : P1.Answerable x) (hw : w.Realizes std x)
    (laws : Builtin.defaultPlugin.spec x.signature w.choice w.M)
    {η : Valuation w.M} (sorted : η.Sorted w.sig KSort.var) (s : KSort) :
    Sweep.Normalizes (Context.make x Builtin.defaultHost) w s η := by
  have good : Preserves w.sig w.M (Context.make x Builtin.defaultHost).normalize := by
    rw [hw.2.1]
    exact default_host valid hw laws
  exact good.sources sorted

end KoreLean.Exec.Normalize
