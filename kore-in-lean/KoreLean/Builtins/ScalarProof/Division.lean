import KoreLean.Builtins.ScalarProof.Tokens

namespace KoreLean.Builtin.Division

open CheckedCall

theorem ofKey?_key {k : String} {op : Division} (ok : ofKey? k = some op) :
    k = op.spec.key := by
  unfold ofKey? at ok
  split at ok <;> first
    | contradiction
    | (rw [← Option.some.inj ok] <;> first | rfl | assumption)

variable {sig : Signature} {c : Call} {M : Model}

/-- The same relational equality proves both value equality and absence
    of any denotation when division is undefined. -/
theorem correct (laws : ScalarLaws sig M) (ρ : Valuation M)
    (checked : CheckedCall sig c) {result : Result}
    (ok : call? sig c = some result) : CorrectResult M ρ c result := by
  unfold call? at ok
  obtain ⟨op, selected, rest⟩ := bind_some ok
  dsimp (config := { failIfUnchanged := false }) only at rest
  split at rest
  next =>
    obtain ⟨_, rest⟩ := guard_some rest
    obtain ⟨names, rest⟩ := guard_some rest
    simp only [Bool.and_eq_true, beq_iff_eq] at names
    obtain ⟨⟨left, right⟩, out⟩ := names
    obtain ⟨x, hx, rest⟩ := bind_some rest
    obtain ⟨y, hy, rest⟩ := bind_some rest
    dsimp (config := { failIfUnchanged := false }) only at rest
    have inputs : Scalar.Inputs sig c integers x y :=
      .of_tokens checked left right (.int hx) (.int hy) (by assumption)
    obtain ⟨_, _, ra, rb, rc, law, app⟩ :=
      inputs.realize (laws.division op) laws.ints laws.ints out (ofKey?_key selected)
    have graph := fun z => (app ρ z).trans (op.graph_iff law x y z)
    cases hv : op.eval x y with
    | none =>
      rw [hv] at rest
      have eq : Result.undefined = result := Option.some.inj rest
      rw [← eq]
      rintro ⟨z, hz⟩
      obtain ⟨_, he, _⟩ := (graph z).mp hz
      rw [hv] at he
      contradiction
    | some v =>
      rw [hv] at rest
      have eq : Result.value (.dv c.op.result (toString v)) = result := Option.some.inj rest
      rw [← eq]
      intro z
      refine (graph z).trans (Iff.trans ?_ ((Scalar.Spells.printInt v).denotes rc ρ z).symm)
      constructor
      · rintro ⟨w, hw, enc⟩
        have same := Option.some.inj (hw.symm.trans hv)
        rw [same] at enc
        exact enc
      · exact fun enc => ⟨v, hv, enc⟩
  next => contradiction

end KoreLean.Builtin.Division
