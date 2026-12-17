import KoreLean.Registry.Witness
import KoreLean.Proofs.Boolean

namespace KoreLean.Registry

theorem Valid.satisfiable {rs : Readings} (valid : Valid parameters rs) :
    Registry.satisfiable parameters rs = true :=
  satisfiable_iff.mpr valid.has_assignment

theorem empty_satisfiable : satisfiable parameters [] = true :=
  satisfiable_iff.mpr (by
    obtain ⟨c, h⟩ := admits
    exact ⟨c, fun _ _ mem => by contradiction, h⟩)

end KoreLean.Registry

namespace KoreLean.Backend

/-- For every legal assignment, the shipped model checker produces an
    affirmative result and the backend supplies its compiled hook laws.
    The signature may be polymorphic and its rewrite rules may branch. -/
theorem constructor_free {x : Request}
    (valid : P1.Answerable x) (legal : Registry.Valid Registry.parameters x.readings)
    (clear : unopposed x.signature = true) (absent : Builtin.noDomains x.signature = true)
    (noneMarked : SingletonModel.noConstructors x.signature = true)
    (static : GeneratedModel.staticRules x.signature = true)
    (priority : Choice → Formula → Option Nat) :
    runtimeModel? Registry.parameters x = some true ∧
      ∃ w : Frame, w.Realizes (runtime.registryStandard Registry.parameters priority) x ∧
        (runtime.compile x).spec x.signature w.choice w.M := by
  have check : SingletonModel.supports x = true :=
    decide_eq_true_iff.mpr ⟨(P1.refusal_none x).mpr valid, clear, static, Or.inl noneMarked⟩
  have yes : runtimeModel? Registry.parameters x = some true := by
    simp [runtimeModel?, constructorModel?, absent, check, legal.satisfiable]
  exact ⟨yes, runtimeModel?_compiled priority yes⟩

end KoreLean.Backend
