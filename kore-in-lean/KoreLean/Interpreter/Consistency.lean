import KoreLean.Rulings.Empty

namespace KoreLean.Exec

/-- Sufficient tests for the universal emptiness in t840. A failed
    test makes no claim about consistency. -/
def voidPattern : Pat → Bool
  | .bot _ => true
  | .bind .mu _ x p => x.isSet && p == .var x
  | .bin .conj s p q =>
    q == .un .neg s p || p == .un .neg s q || voidPattern p || voidPattern q
  | .bin .disj _ p q => voidPattern p && voidPattern q
  | .un .next _ p | .bind .ex _ _ p | .test .ceil _ _ p => voidPattern p
  | _ => false

theorem voidPattern_sound (p : Pat) (ok : voidPattern p = true) :
    Rulings.AlwaysEmpty p := by
  intro M σ ρ z h
  cases p with
  | bot _ => exact h
  | bin o s a b =>
    cases o with
    | conj =>
      simp only [voidPattern, Bool.or_eq_true, beq_iff_eq] at ok
      change M.denote σ ρ a z ∧ M.denote σ ρ b z at h
      rcases ok with ((eq | eq) | l) | r
      · subst b
        exact h.2.2 h.1
      · subst a
        exact h.1.2 h.2
      · exact voidPattern_sound a l M σ ρ z h.1
      · exact voidPattern_sound b r M σ ρ z h.2
    | disj =>
      rw [voidPattern, Bool.and_eq_true] at ok
      change M.denote σ ρ a z ∨ M.denote σ ρ b z at h
      exact h.elim (voidPattern_sound a ok.1 M σ ρ z) (voidPattern_sound b ok.2 M σ ρ z)
    | _ => contradiction
  | un o _ a =>
    cases o with
    | next =>
      obtain ⟨y, _, hy⟩ := h
      exact voidPattern_sound a ok M σ ρ y hy
    | _ => contradiction
  | bind o _ x a =>
    cases o with
    | mu =>
      simp only [voidPattern, Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨set,rfl⟩ := ok
      apply h (fun _ => False)
      intro y hy
      have hit : M.denote σ (ρ.putSet x (fun v => M.carrier (x.ty.subst σ) v ∧ False))
          (.var x) y := hy.2
      simp [Model.denote, Valuation.putSet, set] at hit
    | ex =>
      obtain ⟨y, _, hy⟩ := h
      exact voidPattern_sound a ok M σ (ρ.put x y) z hy
    | _ => contradiction
  | test o _ _ a =>
    cases o with
    | ceil =>
      obtain ⟨_, y, hy⟩ := h
      exact voidPattern_sound a ok M σ ρ y hy
    | _ => contradiction
  | _ => contradiction

def bottomCheck (sig : Signature) (f : Formula) : Bool :=
  asserted f && f.params.isEmpty && voidPattern f.body &&
    (CellErratum.retained sig f && (EquationOrder.lhs? f.body).isNone) &&
    (sig.result? f.body).any (fun s => sig.sortOK [] (s.subst KSort.var))

theorem bottomCheck_sound {sig : Signature} {f : Formula} (mem : f ∈ sig.axioms)
    (ok : bottomCheck sig f = true) : Rulings.EmptyAxiom sig f := by
  simp only [bottomCheck, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  refine ⟨mem, ok.1.1.1.1, CellErratum.kept_of_retained ok.1.2.1, ok.1.2.2,
    List.isEmpty_iff.mp ok.1.1.1.2, ?_, voidPattern_sound _ ok.1.1.2⟩
  cases out : sig.result? f.body with
  | none => simp [out] at ok
  | some s => exact ⟨s, rfl, by simpa only [out, Option.any_some] using ok.2⟩

end KoreLean.Exec

namespace KoreLean.Exec


def inconsistent? (sig : Signature) : Option Formula := sig.axioms.find? (bottomCheck sig)

/-- For an arbitrary nonempty sort there is an environment for all variables.
    The fallback value is used only at ill-sorted indices. -/
theorem valuation_exists {M : Model} {sig : Signature} (hm : M.Sorted sig)
    (σ : SortEnv) (z : M.Val) : ∃ ρ : Valuation M, ρ.Sorted sig σ := by
  classical
  let elem := fun x : Var =>
    if h : sig.sortOK [] (x.ty.subst σ) = true then
      Classical.choose (hm.nonempty _ h)
    else z
  refine ⟨⟨elem, fun _ _ => False⟩, ?_⟩
  intro x hx
  constructor
  · change M.carrier _ (elem x)
    simp only [elem, dite_eq_left hx]
    exact Classical.choose_spec (hm.nonempty _ hx)
  · exact fun _ h => False.elim h

theorem bottom_impossible {std : Standard} {sig : Signature} {c : Choice} {M : Model}
    {unstated : Formula → Nat} (hm : ModelsText std sig c unstated M)
    {f : Formula} (hf : f ∈ sig.axioms)
    (hc : bottomCheck sig f = true) : False := by
  obtain ⟨_, enters, kept, ordinary, closed, ⟨s, out, sort⟩, empty⟩ := bottomCheck_sound hf hc
  obtain ⟨z, hz⟩ := hm.sorted.nonempty _ sort
  obtain ⟨ρ, hρ⟩ := valuation_exists hm.sorted KSort.var z
  have ground : GroundEnv sig f.params KSort.var := by
    intro n hn
    rw [closed] at hn
    exact False.elim (List.not_mem_nil hn)
  have sat := (hm.sentences f hf enters kept).other ordinary
  exact empty M KSort.var ρ z (sat s out KSort.var ground ρ hρ z hz)

theorem inconsistent_sound {std : Standard} {req : Request} {f : Formula}
    (h : inconsistent? req.signature = some f) : ¬ P3 std req := by
  rintro ⟨M, c, _, _, hw⟩
  unfold inconsistent? at h
  exact bottom_impossible hw.text (List.mem_of_find?_eq_some h) (List.find?_some h)

end KoreLean.Exec
