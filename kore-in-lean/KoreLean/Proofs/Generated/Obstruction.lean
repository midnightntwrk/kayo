import KoreLean.Proofs.Generated.Saturation

namespace KoreLean.GeneratedModel

variable {sig : Signature} {s : KSort} {M : Model} {c : Choice}
  {x : Request} {std : Standard} {f : Operation}

/-- The token base of finite generation depends on the sort keyword,
    independently of which builtin domain graphs are present. -/
def noHookedSorts (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => !d.hooked
    | _ => true

theorem no_token_base (absent : noHookedSorts sig = true) (v : M.Val) :
    ¬ tokenBase sig M s v := by
  rintro ⟨_, mem, d, rfl, hooked, _⟩
  unfold noHookedSorts at absent
  have notHooked := List.all_eq_true.mp absent _ mem
  change (!d.hooked) = true at notHooked
  rw [hooked] at notHooked
  contradiction

/-- Forgetting the values in a generated derivation leaves a well-sorted
    constructor tree. This implication also applies to polymorphic
    profiles. No assumption about the evaluation strategy is involved. -/
theorem seed_of_generated (clear : unopposed sig = true)
    (absent : noHookedSorts sig = true) {v : M.Val}
    (finite : M.Generated (isGenerator sig c) (tokenBase sig M) s v) :
    ∃ z, Built sig s z := by
  refine finite (fun t _ => ∃ z, Built sig t z) ?_ ?_
  · intro t a base
    exact False.elim (no_token_base (M := M) (s := t) absent a base)
  · intro op generator xs typed children _ _
    rcases generator with ctor | ⟨_, _, below, _⟩
    · exact build ctor.raw (all_args (P := fun t => ∃ z, Built sig t z)
        (typed_iff.mp typed).1 children)
    · exact False.elim (unopposed_no_below clear below)

theorem required_seed (clear : unopposed sig = true) (absent : noHookedSorts sig = true)
    (sorted : M.Sorted sig) (laws : AttributeLaws sig c M)
    (meaning : c Point.constructorMeaning.key = "constructors-for-sort")
    (generation : c Point.finiteTerms.key = "generated")
    (ctor : isConstructor sig f) (checked : sig.sortOK [] f.result = true) :
    ∃ z, Built sig f.result z := by
  obtain ⟨v, hv⟩ := sorted.nonempty _ checked
  exact seed_of_generated clear absent (laws.finite f (.of_clear clear ctor) meaning generation (.inl clear) v hv)

def finiteReading (rs : Readings) : Bool :=
  decide ((Point.constructorMeaning.key, "constructors-for-sort") ∈ rs ∧
    (Point.finiteTerms.key, "generated") ∈ rs)

theorem model_seed (model : P3 std x) (reading : finiteReading x.readings = true)
    (clear : unopposed x.signature = true) (absent : noHookedSorts x.signature = true)
    (ctor : isConstructor x.signature f) (checked : x.signature.sortOK [] f.result = true) :
    ∃ z, Built x.signature f.result z := by
  obtain ⟨_, _, _, assign, lawful⟩ := model
  unfold finiteReading at reading
  obtain ⟨meaning, generated⟩ := of_decide_eq_true reading
  exact required_seed clear absent lawful.text.sorted lawful.text.attributes
    (assign _ _ meaning) (assign _ _ generated) ctor checked

theorem ctor_of_empty {d : SymbolDecl} (mem : d ∈ sig.declarations)
    (params : d.params = []) (mark : bare d.attrs "constructor" = true) :
    isConstructor sig (d.operation []) := by
  refine ⟨d, ⟨mem, ?_, rfl, rfl⟩, mark⟩
  change ([] : List KSort).length = d.params.length
  simp [params]

/-- Look for one result sort on which finite generation is required.
    An unrelated sort without any constructor is not such a witness. -/
def missingResult (sig : Signature) : Bool :=
  let known := productive sig
  sig.declarations.any fun d =>
    decide (d.params = [] ∧ bare d.attrs "constructor" = true ∧
      sig.sortOK [] (d.operation []).result = true ∧ (d.operation []).result ∉ known)

def seedConflict (x : Request) : Bool :=
  decide (finiteReading x.readings = true ∧ unopposed x.signature = true ∧
    noHookedSorts x.signature = true ∧ monomorphic x.signature = true ∧
    missingResult x.signature = true)

/-- The inconsistency holds for any extra laws or hook backend. The
    check makes no assertion about which diagnostic to display. -/
theorem seedConflict_sound (conflict : seedConflict x = true) (theory : Standard) :
    ¬ P3 theory x := by
  intro model
  unfold seedConflict at conflict
  obtain ⟨reading, clear, absent, mono, missing⟩ := of_decide_eq_true conflict
  unfold missingResult at missing
  obtain ⟨d, mem, test⟩ := List.any_eq_true.mp missing
  obtain ⟨params, mark, checked, unseeded⟩ := of_decide_eq_true test
  have ctor := ctor_of_empty mem params mark
  exact unseeded ((productive_iff mono).mpr (model_seed model reading clear absent ctor checked))

end KoreLean.GeneratedModel
