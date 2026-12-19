import KoreLean.Proofs.ContextFacts

namespace KoreLean.Exec.Context

private theorem injection_origin {ctx : Context} {a b : Head}
    (check : ctx.injectionApart a b = true) :
    ctx.info.uniqueCast = true ∧ ∃ s u t, a = (injection s t).head ∧ b = (injection u t).head ∧
      s ≠ t ∧ u ≠ t ∧ ctx.sig.profile? a = some ([s], t) ∧
      ctx.sig.profile? b = some ([u], t) ∧ s ∈ lower ctx.info.subsorts t ∧
      u ∈ lower ctx.info.subsorts t ∧ ctx.commonLower s u = some [] := by
  unfold injectionApart at check
  split at check <;> subst_vars
  · simp only [isDescendant, descendants, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.contains_iff_mem] at check
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨unique, eq⟩, ns⟩, nu⟩, left⟩, right⟩, ls⟩, lu⟩, disjoint⟩ := check
    cases eq
    exact ⟨unique, _, _, _, rfl, rfl, ns, nu, left, right, ls, lu, disjoint⟩
  · contradiction

private theorem as_injection {sig : Signature} {op : Operation} {s t : KSort}
    (typed : Written.Profiled sig op) (same : op.head = (injection s t).head)
    (profile : sig.profile? op.head = some ([s], t)) : op = injection s t := by
  have prof : Written.Profiled sig (injection s t) := by
    constructor
    · rw [← same]
      exact profile
    · rw [← same]
      exact typed.2
  exact typed.unique prof same

private theorem from_cast {M : Model} {s t : KSort} {z : M.Val} (strict : s ≠ t)
    (value : M.Produces (injection s t) z) :
    ∃ v, M.carrier s v ∧ M.Cast s t v z := by
  obtain ⟨xs, typed, rel⟩ := value
  change M.TypedArgs [s] xs at typed
  cases xs with
  | nil => exact False.elim typed
  | cons x xs =>
    cases xs with
    | nil => exact ⟨x, typed.1, .inr ⟨strict, rel⟩⟩
    | cons _ _ => exact False.elim typed.2

variable {x : Request} {host : Builtin.Host} {std : Standard} {w : Frame} {a b : Operation}

/-- A successful empty-intersection check is conclusive because both
    traversals are complete and both profiles are the injection profiles. -/
theorem injectionApart_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (left : Written.Profiled w.sig a) (right : Written.Profiled w.sig b)
    (check : (make x host).injectionApart a.head b.head = true) : w.M.Disjoint a b := by
  obtain ⟨unique, s, u, t, ha, hb, ns, nu, pa, pb, ls, lu, empty⟩ := injection_origin check
  rw [hw.2.1] at left right
  have eqA := as_injection left ha pa
  have eqB := as_injection right hb pb
  obtain ⟨ground, intersection⟩ := commonLower_sound valid empty
  have first := ((lower_iff valid ground).mp ls).resolve_left ns
  have second := ((lower_iff valid ground).mp lu).resolve_left nu
  have apart : ∀ r, LeSort x.signature r s → LeSort x.signature r u → False :=
    fun r f g => List.not_mem_nil ((intersection r).mpr ⟨f, g⟩)
  have laws := hw.2.2.2.text.injections
  rw [hw.2.1] at laws
  rw [eqA, eqB]
  intro z l r
  obtain ⟨i, hi, ci⟩ := from_cast ns l
  obtain ⟨j, hj, cj⟩ := from_cast nu r
  exact Model.no_common_source laws unique first second apart hi hj ci cj

private theorem written_disjoint (valid : P1.Answerable x) (hw : w.Realizes std x)
    (left : Written.Profiled w.sig a) (right : Written.Profiled w.sig b)
    (listed : (a.head, b.head) ∈ (make x host).info.apart) : w.M.Disjoint a b := by
  rw [hw.2.1] at left right
  have fact := (Written.Indexed.of_frame valid hw).disjoint (h := a.head) (k := b.head)
    listed
  exact (fact.apply left).apply right

theorem castConstructor_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (left : Written.Profiled w.sig a) (right : Written.Profiled w.sig b)
    (same : a.result = b.result)
    (check : (make x host).castConstructor a.head b.head = true) : w.M.Disjoint a b := by
  rw [hw.2.1] at left right
  unfold castConstructor at check
  split at check
  next s t eq =>
    rw [eq] at check
    simp only [directInjection, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at check
    obtain ⟨⟨⟨⟨⟨path, profile⟩, unique⟩, ctor⟩, term⟩, rev⟩ := check
    have op := as_injection left (s := s) (t := t) eq (by rw [eq]; exact profile)
    rw [op] at same ⊢
    have fixed : GroundEdges (make x host) := (Bool.and_eq_true_iff.mp path).1
    have laws := hw.2.2.2.text.injections
    rw [hw.2.1] at laws
    refine laws.apartCtor s t (strictlyBelow_sound valid path) unique ?_ b same.symm
      (defaultConstructor_sound valid hw right ctor).2.2 ?_
    · intro bad
      have mem := (lower_iff valid fixed).mpr bad
      rw [isDescendant, descendants, List.contains_iff_mem.mpr mem] at rev
      contradiction
    · obtain ⟨d, hit, ok⟩ := (Option.any_eq_true _ _).mp term
      exact ⟨d, plain_declared valid right hit, ok⟩
  · contradiction

/-- t407 (5). The member is the constructor side of the law. -/
theorem castMember_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (left : Written.Profiled w.sig a) (right : Written.Profiled w.sig b)
    (same : a.result = b.result) (ne : a.head.name ≠ b.head.name)
    (check : (make x host).castMember a.head b.head = true) : w.M.Disjoint a b := by
  rw [hw.2.1] at left right
  unfold castMember at check
  split at check
  next s t eq =>
    rw [eq] at check
    simp only [directInjection, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at check
    obtain ⟨⟨⟨⟨⟨path, profile⟩, unique⟩, member⟩, top⟩, rev⟩ := check
    have op := as_injection left (s := s) (t := t) eq (by rw [eq]; exact profile)
    have fixed : GroundEdges (make x host) := (Bool.and_eq_true_iff.mp path).1
    obtain ⟨ctor, family⟩ := familyMember_sound (host := host) valid hw right member
    have strict : StrictCast x.signature a := by
      refine ⟨unique, s, t, strictlyBelow_sound valid path, ?_, top, op⟩
      intro bad
      have mem := (lower_iff valid fixed).mpr bad
      rw [isDescendant, descendants, List.contains_iff_mem.mpr mem] at rev
      contradiction
    have attr := hw.2.2.2.text.attributes
    rw [hw.2.1] at attr
    intro z l r
    exact attr.apartAt b a (.inl ctor) (.inr strict) (.inl (.inr ⟨family, .inr (.inl strict)⟩))
      (.inl ⟨strict, family⟩) (fun e => ne e.symm) same.symm z r l
  · contradiction

/-- t401 (1). The scoped production is the first side of the law. -/
theorem castScoped_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (left : Written.Profiled w.sig a) (right : Written.Profiled w.sig b)
    (same : a.result = b.result) (ne : a.head.name ≠ b.head.name)
    (check : (make x host).castScoped a.head b.head = true) : w.M.Disjoint a b := by
  rw [hw.2.1] at left right
  unfold castScoped at check
  split at check
  next s t eq =>
    rw [eq] at check
    simp only [directInjection, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at check
    obtain ⟨⟨⟨⟨⟨⟨path, profile⟩, unique⟩, _⟩, top⟩, rev⟩, scope⟩ := check
    have op := as_injection left (s := s) (t := t) eq (by rw [eq]; exact profile)
    have fixed : GroundEdges (make x host) := (Bool.and_eq_true_iff.mp path).1
    obtain ⟨d, hit, ok⟩ := (Option.any_eq_true _ _).mp scope
    have strict : StrictCast x.signature a := by
      refine ⟨unique, s, t, strictlyBelow_sound valid path, ?_, top, op⟩
      intro bad
      have mem := (lower_iff valid fixed).mpr bad
      rw [isDescendant, descendants, List.contains_iff_mem.mpr mem] at rev
      contradiction
    have plain : PlainCast x.signature b a := ⟨⟨d, plain_declared valid right hit, ok⟩, strict⟩
    have attr := hw.2.2.2.text.attributes
    rw [hw.2.1] at attr
    intro z l r
    exact attr.apartAt b a (.inr plain) (.inr strict) (.inr plain) (.inr (.inr plain))
      (fun e => ne e.symm) same.symm z r l
  · contradiction

theorem memberApart_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (left : Written.Profiled w.sig a) (right : Written.Profiled w.sig b)
    (same : a.result = b.result) (ne : a.head.name ≠ b.head.name)
    (check : (make x host).memberApart a.head b.head = true) : w.M.Disjoint a b := by
  rw [hw.2.1] at left right
  simp only [memberApart, Bool.and_eq_true, Bool.or_eq_true] at check
  obtain ⟨member, other⟩ := check
  obtain ⟨ctor, family⟩ := familyMember_sound (host := host) valid hw left member
  have attr := hw.2.2.2.text.attributes
  rw [hw.2.1] at attr
  rcases other with outside | ⟨⟨second, forward⟩, back⟩
  · obtain ⟨plain, law, normal⟩ := defaultConstructor_sound (host := host) valid hw right outside
    have mode := hw.2.2.1.of_selected (eq_of_beq (Bool.and_eq_true_iff.mp outside).1)
    exact attr.apartAt a b (.inl ctor) (.inl plain) (.inl (.inr ⟨family, .inl ⟨mode, normal⟩⟩))
      (.inr (.inl ⟨plain, .inl law⟩)) ne same
  · obtain ⟨plain, kin⟩ := familyMember_sound (host := host) valid hw right second
    exact attr.apartAt a b (.inl ctor) (.inl plain) (.inl (.inr ⟨family, .inr (.inr forward)⟩))
      (.inr (.inl ⟨plain, .inr ⟨kin, .inr (.inr back)⟩⟩)) ne same

theorem outsideRoot_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (left : Written.Profiled w.sig a) (right : Written.Profiled w.sig b)
    (same : a.result = b.result)
    (check : (make x host).outsideRoot a.head b.head = true) : w.M.Disjoint a b := by
  simp only [outsideRoot,Bool.and_eq_true,beq_iff_eq] at check
  obtain ⟨⟨⟨⟨_,ctor⟩,choice⟩,on⟩,apart⟩ := check
  have attr := hw.2.2.2.text.attributes
  rw [hw.2.1] at left right attr
  exact (attr.presentation on b (constructorHead_sound valid hw right ctor)).roots
    (hw.2.2.1.of_selected choice) a b apart left.1 right.1 same

/-- Separation via a written contradiction works at arbitrary result sorts.
    The fallback constructor law requires the two results to agree. -/
theorem separated_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (left : Written.Profiled w.sig a) (right : Written.Profiled w.sig b)
    (same : a.result = b.result)
    (check : (make x host).separated a.head b.head = true) : w.M.Disjoint a b := by
  unfold separated at check
  split at check
  · rename_i written
    rw [Bool.or_eq_true, Std.HashSet.contains_iff_mem, Std.HashSet.contains_iff_mem] at written
    cases written with
    | inl f => exact written_disjoint valid hw left right f
    | inr f => exact fun z l r => written_disjoint valid hw right left f z r l
  · split at check
    next mixed =>
      rcases Bool.or_eq_true_iff.mp mixed with h | h
      · exact castConstructor_sound valid hw left right same h
      · exact fun z l r => castConstructor_sound valid hw right left same.symm h z r l
    split at check
    · rename_i casts
      exact injectionApart_sound valid hw left right casts
    · obtain ⟨ne,reason⟩ := Bool.and_eq_true_iff.mp check
      simp only [Bool.or_eq_true] at reason
      rcases reason with ((((((((global | perHead) | first) | second) | cast) | cast) | scope) | scope) | root) | root
      rotate_left 2
      · exact memberApart_sound valid hw left right same (bne_iff_ne.mp ne) first
      · exact fun z l r => memberApart_sound valid hw right left same.symm
          (fun e => bne_iff_ne.mp ne e.symm) second z r l
      · exact castMember_sound valid hw left right same (bne_iff_ne.mp ne) cast
      · exact fun z l r => castMember_sound valid hw right left same.symm
          (fun e => bne_iff_ne.mp ne e.symm) cast z r l
      · exact castScoped_sound valid hw left right same (bne_iff_ne.mp ne) scope
      · exact fun z l r => castScoped_sound valid hw right left same.symm
          (fun e => bne_iff_ne.mp ne e.symm) scope z r l
      · exact outsideRoot_sound valid hw left right same root
      · exact fun z l r => outsideRoot_sound valid hw right left same.symm root z r l
      · exact constructors_disjoint valid hw left right same (bne_iff_ne.mp ne) global
      · rw [hw.2.1] at left right
        obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp perHead
        obtain ⟨ca,ra⟩ := freeConstructor_cases valid hw left first
        obtain ⟨cb,rb⟩ := freeConstructor_cases valid hw right second
        have attr := hw.2.2.2.text.attributes
        rw [hw.2.1] at attr
        exact attr.apartAt a b (.inl ca) (.inl cb) (.inl (.inl (.inr ra))) (.inr (.inl ⟨cb, .inl (.inr rb)⟩))
          (bne_iff_ne.mp ne) same

end KoreLean.Exec.Context
