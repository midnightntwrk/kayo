import KoreLean.Proofs.EquationCandidate
import KoreLean.Proofs.Sorting
import KoreLean.Proofs.EquationOrigin

namespace KoreLean.Exec.Equation

variable {sig : Signature} {M : Model} {σ : SortEnv} {z : M.Val}

private theorem put_self (ρ : Valuation M) (x : Var) : ρ.put x (ρ.elem x) = ρ := by
  cases ρ with
  | mk e s =>
    unfold Valuation.put
    congr 1
    funext y
    by_cases same : y = x
    · subst same
      simp
    · simp [same]

/-- Equality is symmetric, also below a premise. -/
theorem swap_entails {ρ : Valuation M} (p : Pat) :
    M.denote σ ρ p z → M.denote σ ρ (swapEq p) z := by
  induction p using swapEq.induct with
  | case1 a t l r =>
    intro holds
    rw [swapEq]
    exact ⟨holds.1, fun v => (holds.2 v).symm⟩
  | case2 s c q ih =>
    intro holds
    rw [swapEq]
    exact ⟨holds.1, fun hc => ih (holds.2 hc)⟩
  | case3 p notEq notImp =>
    intro holds
    rw [swapEq]
    · exact holds
    all_goals first
      | exact notEq
      | exact notImp

theorem side_inside (hm : M.Sorted sig) {ρ : Valuation M} (sorted : ρ.Sorted sig σ)
    {s : KSort} {p : Pat} (ok : sideOK sig s p = true) :
    Included (M.denote σ ρ p) (M.carrier (s.subst σ)) := by
  simp only [sideOK, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨ground, out⟩, typed⟩ := ok
  rw [KSort.subst_ground σ s ground]
  exact Model.Sorted.of_patternOK hm typed out sorted

/-- Peeling a side keeps its denotation in a sorted model. -/
theorem peel_denote (hm : M.Sorted sig) {ρ : Valuation M} (sorted : ρ.Sorted sig σ) (p : Pat) :
    M.denote σ ρ (peel sig p) = M.denote σ ρ p := by
  induction p using peel.induct sig with
  | case1 s t p ok ih =>
    rw [peel, ite_eq_left_of_eq_true _ _ (eq_true ok), ih]
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, side⟩ := ok
    funext z
    apply propext
    change _ ↔ (M.carrier (t.subst σ) z ∧ (M.carrier (t.subst σ) z → M.denote σ ρ p z))
    exact ⟨fun h => ⟨side_inside hm sorted side z h, fun _ => h⟩, fun h => h.2 h.1⟩
  | case2 s t p ok =>
    rw [peel, ite_eq_right_of_eq_false _ _ (eq_false ok)]
  | case3 s p t ok ih =>
    rw [peel, ite_eq_left_of_eq_true _ _ (eq_true ok), ih]
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, side⟩ := ok
    funext z
    apply propext
    change _ ↔ (M.denote σ ρ p z ∧ M.carrier (t.subst σ) z)
    exact ⟨fun h => ⟨h, side_inside hm sorted side z h⟩, fun h => h.1⟩
  | case4 s p t ok =>
    rw [peel, ite_eq_right_of_eq_false _ _ (eq_false ok)]
  | case5 s t p notTop ok ih =>
    rw [peel, ite_eq_left_of_eq_true _ _ (eq_true ok), ih]
    · simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨rfl, side⟩ := ok
      funext z
      apply propext
      change _ ↔ (M.carrier (t.subst σ) z ∧ M.denote σ ρ p z)
      exact ⟨fun h => ⟨side_inside hm sorted side z h, h⟩, fun h => h.2⟩
    · exact notTop
  | case6 s t p notTop ok =>
    rw [peel, ite_eq_right_of_eq_false _ _ (eq_false ok)]
    exact notTop
  | case7 s p t ih =>
    rw [peel, ih]
    funext z
    apply propext
    change _ ↔ (M.denote σ ρ p z ∨ False)
    simp
  | case8 s t p notBot ih =>
    rw [peel, ih]
    · funext z
      apply propext
      change _ ↔ (False ∨ M.denote σ ρ p z)
      simp
    · exact notBot
  | case9 p a b c d e =>
    rw [peel] <;> assumption

theorem emptyUnion_empty {ρ : Valuation M} {p : Pat} (h : emptyUnion p = true) :
    ¬ M.denote σ ρ p z := by
  induction p using emptyUnion.induct with
  | case1 t => exact id
  | case2 t a b iha ihb =>
    rw [emptyUnion, Bool.and_eq_true] at h
    rintro (ha | hb)
    · exact iha h.1 ha
    · exact ihb h.2 hb
  | case3 p notBot notDisj =>
    rw [emptyUnion] at h
    · contradiction
    · exact notBot
    · exact notDisj

/-- Each reading holds wherever its sentence does, at the same valuation. -/
theorem readings_entail (hm : M.Sorted sig) {ρ : Valuation M} (sorted : ρ.Sorted sig σ) (p : Pat) :
    ∀ r ∈ readings sig p, M.denote σ ρ p z → M.denote σ ρ r z := by
  induction p using readings.induct sig with
  | case1 s x p ok ih =>
    intro r mem holds
    rw [readings, ite_eq_left ok] at mem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨_, ground⟩, typed⟩ := ok
    have carrier := (sorted x (by rw [KSort.subst_ground σ _ ground]; exact typed)).1
    have inst := holds.2 (ρ.elem x) carrier
    rw [put_self] at inst
    exact ih r mem inst
  | case2 s x p ok =>
    intro r mem _
    rw [readings, ite_eq_right ok] at mem
    cases mem
  | case3 s a b iha ihb =>
    intro r mem holds
    rw [readings] at mem
    rcases List.mem_append.mp mem with left | right
    · exact iha r left holds.1
    · exact ihb r right holds.2
  | case4 s a b empty ih =>
    intro r mem holds
    rw [readings, ite_eq_left_of_eq_true _ _ (eq_true empty)] at mem
    rcases holds with left | right
    · exact ih r mem left
    · exact absurd right (emptyUnion_empty empty)
  | case5 s a b full empty ih =>
    intro r mem holds
    rw [readings, ite_eq_right_of_eq_false _ _ (eq_false full), ite_eq_left_of_eq_true _ _ (eq_true empty)] at mem
    rcases holds with left | right
    · exact absurd left (emptyUnion_empty empty)
    · exact ih r mem right
  | case6 s a b full other =>
    intro r mem _
    rw [readings, ite_eq_right_of_eq_false _ _ (eq_false full), ite_eq_right_of_eq_false _ _ (eq_false other)] at mem
    cases mem
  | case7 s c q found =>
    intro r mem holds
    rw [readings, found] at mem
    rcases List.mem_singleton.mp mem with rfl
    exact swap_entails _ holds
  | case8 s c q found =>
    intro r mem holds
    rw [readings, found] at mem
    rcases List.mem_singleton.mp mem with rfl
    exact holds
  | case9 s c q found =>
    intro r mem _
    rw [readings, found] at mem
    cases mem
  | case10 s c q found ih =>
    intro r mem holds
    rw [readings, found] at mem
    obtain ⟨r0, picked, rfl⟩ := List.mem_map.mp mem
    have step := ih r0 picked
    obtain ⟨carrier, imp⟩ := holds
    split
    · rename_i t d e
      refine ⟨carrier, fun both => ?_⟩
      exact (step (imp both.1)).2 both.2
    · exact ⟨carrier, fun hc => step (imp hc)⟩
  | case11 a t l e =>
    intro r mem holds
    rw [readings] at mem
    rcases List.mem_singleton.mp mem with rfl
    have holds' : M.denote σ ρ (.cmp .eq a t (peel sig l) (peel sig e)) z := by
      simp only [Model.denote, peel_denote hm sorted] at holds ⊢
      exact holds
    unfold orient
    split
    · exact ⟨holds'.1, fun v => (holds'.2 v).symm⟩
    · exact holds'
  | case12 p notAll notConj notDisj notImp notEq =>
    intro r mem _
    rw [readings] at mem
    · cases mem
    all_goals first
      | exact notAll
      | exact notConj
      | exact notDisj
      | exact notImp
      | exact notEq

/-- Each derived body holds wherever its sentence does. -/
theorem bodies_entail {consult : Priority.Consult} (hm : M.Sorted sig) {ρ : Valuation M}
    (sorted : ρ.Sorted sig σ) (f : Formula) :
    ∀ b ∈ derivedBodies sig consult f, M.denote σ ρ f.body z → M.denote σ ρ b z := by
  intro b mem holds
  unfold derivedBodies at mem
  split at mem
  · cases mem
  split at mem
  · rcases List.mem_singleton.mp mem with rfl
    exact swap_entails _ holds
  split at mem
  · cases mem
  exact readings_entail hm sorted f.body b mem holds

variable {x : Request} {w : Frame} {std : Standard} {eqn : Equation}
  {consult : Priority.Consult}

theorem derived_supported (valid : P1.Answerable x) (hw : w.Realizes std x)
    {f : Formula} (source : f ∈ x.signature.axioms)
    (keep : CellErratum.retained x.signature f = true)
    (safe : EquationOrder.usable x.readings (EquationOrder.families x.signature) (.ax f) = true)
    (found : eqn ∈ derived x.signature consult f) : Supported eqn x.signature w.M := by
  unfold derived at found
  obtain ⟨b, reading, picked⟩ := List.mem_filterMap.mp found
  have active : asserted f = true := by
    cases h : asserted f
    · simp [derivedBodies, h] at reading
    · rfl
  split at picked
  · rename_i checks
    simp only [Bool.and_eq_true, beq_iff_eq] at checks
    obtain ⟨sameSort, ok⟩ := checks
    have text := hw.2.2.2.text
    rw [hw.2.1] at text
    have sat : w.M.Satisfies x.signature f :=
      (text.sentences f source active (CellErratum.kept_of_retained keep)).direct hw.2.2.1 safe
    refine equality_supported (f := ⟨f.params, b, f.attrs⟩) valid hw ok ?_ picked
    intro _ s out σ ground ρ sorted z hz
    have hs : x.signature.result? f.body = some s := sameSort ▸ out
    have whole := sat s hs σ ground ρ sorted z hz
    exact bodies_entail text.sorted sorted f b reading whole
  · cases picked

theorem mirrored_supported (valid : P1.Answerable x) (hw : w.Realizes std x)
    {f : Formula} (source : f ∈ x.signature.axioms)
    (keep : CellErratum.retained x.signature f = true)
    (safe : EquationOrder.usable x.readings (EquationOrder.families x.signature) (.ax f) = true)
    (found : eqn ∈ mirrored x.signature consult f) : Supported eqn x.signature w.M := by
  unfold mirrored at found
  have active : asserted f = true := by
    cases h : asserted f
    · simp [h] at found
    · rfl
  rw [active] at found
  obtain ⟨b, reading, picked⟩ := List.mem_filterMap.mp found
  dsimp only at picked
  split at picked
  · rename_i checks
    simp only [Bool.and_eq_true, beq_iff_eq] at checks
    obtain ⟨sameSort, ok⟩ := checks
    have text := hw.2.2.2.text
    rw [hw.2.1] at text
    have sat : w.M.Satisfies x.signature f :=
      (text.sentences f source active (CellErratum.kept_of_retained keep)).direct hw.2.2.1 safe
    refine equality_supported (f := ⟨f.params, swapEq b, f.attrs⟩) valid hw ok ?_ picked
    intro _ s out σ ground ρ sorted z hz
    have hs : x.signature.result? f.body = some s := sameSort ▸ out
    have whole := sat s hs σ ground ρ sorted z hz
    apply swap_entails
    rcases List.mem_cons.mp reading with rfl | later
    · exact whole
    · exact readings_entail text.sorted sorted f.body b later whole
  · cases picked

end KoreLean.Exec.Equation

namespace KoreLean.Exec.Context

open Guards

variable {x : Request} {host : Builtin.Host} {std : Standard} {w : Frame}
  {eqn : Equation} {name : String}

theorem equation_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    {entries : List Equation} (found : (make x host).info.equations[name]? = some entries)
    (mem : eqn ∈ entries) :
    ∃ t s, eqn.ValidAt x.signature w.M t ∧ eqn.Bound ∧
      Checked x.signature [] s (.app eqn.head eqn.args) ∧ Checked x.signature [] s eqn.rhs ∧
      (∀ p, eqn.premise = some p → Checked x.signature [] t p) := by
  rcases Equation.index_origin (sig := x.signature) (rs := x.readings) (name := name) found mem
      with ⟨f, source, checked, picked⟩ | ⟨sent, source, kept, prepared, compiled, picked⟩ |
        ⟨f, source, kept, safe, picked⟩
  · have text := hw.2.2.2.text
    rw [hw.2.1] at text
    exact Equation.equality_supported valid hw checked (fun _ => text.units f source checked) picked
  · exact Equation.prepared_supported valid hw source kept compiled picked
  · exact Equation.derived_supported valid hw (Signature.mem_axioms.mpr source) kept safe picked

/-- Even on the overload path an actual instance of a written equality
    justifies each entry. The choice of a meet is irrelevant to this law. -/
theorem coercion_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    {entries : List (String × Equation)} {small : String}
    (found : (make x host).info.coercions[name]? = some entries) (mem : (small, eqn) ∈ entries) :
    ∃ t s, eqn.ValidAt x.signature w.M t ∧ eqn.Bound ∧
      Checked x.signature [] s (.app eqn.head eqn.args) ∧ Checked x.signature [] s eqn.rhs ∧
      (∀ p, eqn.premise = some p → Checked x.signature [] t p) := by
  obtain ⟨f, source, kept, safe, picked⟩ :=
    Equation.overload_origin (sig := x.signature) (rs := x.readings) (name := name) found mem
  unfold Equation.overloadOptions at picked
  rcases List.mem_append.mp picked with front | back
  · rcases List.mem_append.mp front with written | later
    · exact Equation.candidate_supported valid hw (Signature.mem_axioms.mp source) kept safe
        (Option.mem_toList.mp written)
    · exact Equation.derived_supported valid hw source kept safe later
  · exact Equation.mirrored_supported valid hw source kept safe back

end KoreLean.Exec.Context
