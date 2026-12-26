import KoreLean.Proofs.Requirement
import KoreLean.Interpreter.Normalize.Values

/-! Set operations used by the priority loop. The interpretation of top
    and complement is relative to the carrier of the result sort. -/

namespace KoreLean.Exec.Guards

structure SortedAt (sig : Signature) (M : Model) (σ : SortEnv) (ρ : Valuation M)
    (s : KSort) (p : Pat) : Prop where
  ty : sig.result? p = some s
  inside : Included (M.denote σ ρ p) (M.carrier (s.subst σ))

variable {sig : Signature} {M : Model} {σ : SortEnv} {ρ : Valuation M}
  {s : KSort} {a b : Pat}

theorem sorted_top : SortedAt sig M σ ρ s (.top s) :=
  ⟨rfl, fun _ h => h⟩

theorem sorted_bot : SortedAt sig M σ ρ s (.bot s) :=
  ⟨rfl, fun _ h => False.elim h⟩

theorem bot_empty (h : isBot a = true) (z : M.Val) : ¬ M.denote σ ρ a z := by
  cases a <;> simp [isBot, Model.denote] at h ⊢

theorem top_full (ha : SortedAt sig M σ ρ s a) (h : isTop a = true)
    {z : M.Val} (hz : M.carrier (s.subst σ) z) : M.denote σ ρ a z := by
  cases a with
  | top t =>
    have eq : t = s := Option.some.inj ha.ty
    subst t
    exact hz
  | _ => simp [isTop] at h

/-- The test is conservative if both operands are negated. Only its
    positive result is used to change the represented set. -/
theorem complement_shape (h : complement a b = true) :
    (∃ t, a = .un .neg t b) ∨ (∃ t, b = .un .neg t a) := by
  unfold complement at h
  split at h
  · exact .inl ⟨_, congrArg (Pat.un .neg _) (eq_of_beq h)⟩
  · exact .inr ⟨_, congrArg (Pat.un .neg _) (eq_of_beq h).symm⟩
  · contradiction

theorem complement_excludes (h : complement a b = true) (z : M.Val) :
    M.denote σ ρ a z → M.denote σ ρ b z → False := by
  rcases complement_shape h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · intro h₁ h₂
    rw [Model.denote, Model.unary] at h₁
    exact h₁.2 h₂
  · intro h₁ h₂
    rw [Model.denote, Model.unary] at h₂
    exact h₂.2 h₁

theorem complement_covers (ha : SortedAt sig M σ ρ s a) (hb : SortedAt sig M σ ρ s b)
    (h : complement a b = true) {z : M.Val} (hz : M.carrier (s.subst σ) z) :
    M.denote σ ρ a z ∨ M.denote σ ρ b z := by
  rcases complement_shape h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have eq : t = s := Option.some.inj ha.ty
    subst t
    by_cases member : M.denote σ ρ b z
    · exact .inr member
    · exact .inl ⟨hz, member⟩
  · have eq : t = s := Option.some.inj hb.ty
    subst t
    by_cases member : M.denote σ ρ a z
    · exact .inl member
    · exact .inr ⟨hz, member⟩

theorem conjoin_iff (ha : SortedAt sig M σ ρ s a) (hb : SortedAt sig M σ ρ s b)
    (z : M.Val) :
    M.denote σ ρ (conjoin s a b) z ↔ M.denote σ ρ a z ∧ M.denote σ ρ b z := by
  unfold conjoin
  split
  next h =>
    change False ↔ _
    refine ⟨False.elim, ?_⟩
    rintro ⟨h₁, h₂⟩
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (left | right) | opposite
    · exact bot_empty left z h₁
    · exact bot_empty right z h₂
    · exact complement_excludes opposite z h₁ h₂
  next =>
    split
    next h => exact ⟨fun h₂ => ⟨top_full ha h (hb.inside z h₂), h₂⟩, And.right⟩
    next =>
      split
      next h =>
        refine ⟨fun h₁ => ⟨h₁, ?_⟩, And.left⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with (top | eq) | ⟨hit, bound⟩
        · exact top_full hb top (ha.inside z h₁)
        · exact eq ▸ h₁
        · rw [← Plain.alpha_denote_of_every (fun _ _ _ _ ok => eq_of_beq ok) bound hit]
          exact h₁
      next => exact Iff.rfl

theorem disjoin_iff (ha : SortedAt sig M σ ρ s a) (hb : SortedAt sig M σ ρ s b)
    (z : M.Val) :
    M.denote σ ρ (disjoin s a b) z ↔ M.denote σ ρ a z ∨ M.denote σ ρ b z := by
  unfold disjoin
  split
  next h =>
    change M.carrier (s.subst σ) z ↔ _
    refine ⟨?_, fun h' => Or.elim h' (ha.inside z) (hb.inside z)⟩
    intro hz
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (left | right) | opposite
    · exact .inl (top_full ha left hz)
    · exact .inr (top_full hb right hz)
    · exact complement_covers ha hb opposite hz
  next =>
    split
    next h =>
      refine ⟨Or.inr, ?_⟩
      exact fun h' => h'.resolve_left (bot_empty h z)
    next =>
      split
      next h =>
        refine ⟨Or.inl, ?_⟩
        rw [Bool.or_eq_true, beq_iff_eq] at h
        cases h with
        | inl bot => exact fun h' => h'.resolve_right (bot_empty bot z)
        | inr eq =>
          subst b
          exact fun h' => h'.elim id id
      next => exact Iff.rfl

theorem sorted_conjoin (ha : SortedAt sig M σ ρ s a) (hb : SortedAt sig M σ ρ s b) :
    SortedAt sig M σ ρ s (conjoin s a b) := by
  constructor
  · unfold conjoin
    split
    · rfl
    · split
      · exact hb.ty
      · split
        · exact ha.ty
        · rfl
  · exact fun z hz => ha.inside z ((conjoin_iff ha hb z).mp hz).1

theorem sorted_disjoin (ha : SortedAt sig M σ ρ s a) (hb : SortedAt sig M σ ρ s b) :
    SortedAt sig M σ ρ s (disjoin s a b) := by
  constructor
  · unfold disjoin
    split
    · rfl
    · split
      · exact hb.ty
      · split
        · exact ha.ty
        · rfl
  · exact fun z hz => ((disjoin_iff ha hb z).mp hz).elim (ha.inside z) (hb.inside z)

/-- Simplifying double negation exposes a child. Its denotation must
    lie inside the same carrier for the simplification to be sound. -/
def NegBody (sig : Signature) (M : Model) (σ : SortEnv) (ρ : Valuation M)
    (s : KSort) (p : Pat) : Prop :=
  ∀ t q, p = .un .neg t q → SortedAt sig M σ ρ s q

theorem bot_negBody : NegBody sig M σ ρ s (.bot s) := by
  intro t q eq
  cases eq

theorem disjoin_negBody (ha : NegBody sig M σ ρ s a) (hb : NegBody sig M σ ρ s b) :
    NegBody sig M σ ρ s (disjoin s a b) := by
  unfold disjoin
  split
  · intro t q eq
    cases eq
  · split
    · exact hb
    · split
      · exact ha
      · intro t q eq
        cases eq

theorem neg_iff (ha : SortedAt sig M σ ρ s a) (child : NegBody sig M σ ρ s a)
    (z : M.Val) :
    M.denote σ ρ (neg s a) z ↔ M.carrier (s.subst σ) z ∧ ¬ M.denote σ ρ a z := by
  cases a with
  | top t =>
    have eq : t = s := Option.some.inj ha.ty
    subst t
    change False ↔ M.carrier (s.subst σ) z ∧ ¬ M.carrier (s.subst σ) z
    exact ⟨False.elim, fun h => h.2 h.1⟩
  | bot _ =>
    change M.carrier (s.subst σ) z ↔ M.carrier (s.subst σ) z ∧ ¬ False
    exact ⟨fun h => ⟨h, id⟩, And.left⟩
  | un op t p =>
    cases op with
    | next => exact Iff.rfl
    | neg =>
      have eq : t = s := Option.some.inj ha.ty
      subst t
      have hp := child s p rfl
      change M.denote σ ρ p z ↔ M.carrier (s.subst σ) z ∧
        ¬ (M.carrier (s.subst σ) z ∧ ¬ M.denote σ ρ p z)
      constructor
      · exact fun h => ⟨hp.inside z h, fun h' => h'.2 h⟩
      · exact fun h => Classical.byContradiction fun hn => h.2 ⟨h.1, hn⟩
  | _ => exact Iff.rfl

theorem sorted_neg (ha : SortedAt sig M σ ρ s a) (child : NegBody sig M σ ρ s a) :
    SortedAt sig M σ ρ s (neg s a) := by
  constructor
  · cases a with
    | un op t p =>
      cases op with
      | next => rfl
      | neg => exact (child t p rfl).ty
    | _ => rfl
  · exact fun z hz => ((neg_iff ha child z).mp hz).1

variable {ctx : Context}

/-- The recognizer may fail on disjoint regions. Only a successful
    separation test needs evidence, in whichever direction it succeeds. -/
def ApartSound (ctx : Context) (M : Model) (σ : SortEnv) (ρ : Valuation M)
    (p q : Pat) : Prop :=
  ctx.apart p q = true → ∀ z, M.denote σ ρ p z → M.denote σ ρ q z → False

theorem both_iff (ha : SortedAt sig M σ ρ s a) (hb : SortedAt sig M σ ρ s b)
    (ab : ApartSound ctx M σ ρ a b) (ba : ApartSound ctx M σ ρ b a)
    (z : M.Val) :
    M.denote σ ρ (ctx.both s a b) z ↔ M.denote σ ρ a z ∧ M.denote σ ρ b z := by
  unfold Context.both
  split
  next h =>
    change False ↔ _
    refine ⟨False.elim, ?_⟩
    rintro ⟨h₁, h₂⟩
    rw [Bool.or_eq_true] at h
    exact h.elim (fun h' => ab h' z h₁ h₂) (fun h' => ba h' z h₂ h₁)
  next => exact conjoin_iff ha hb z

theorem sorted_both (ha : SortedAt sig M σ ρ s a) (hb : SortedAt sig M σ ρ s b) :
    SortedAt sig M σ ρ s (ctx.both s a b) := by
  unfold Context.both
  split
  · exact sorted_bot
  · exact sorted_conjoin ha hb

/-- The priority boundary in Context.expand removes the blocked region
    from the remaining one. No assumption of disjoint rules is needed. -/
theorem subtract_iff (ha : SortedAt sig M σ ρ s a) (hb : SortedAt sig M σ ρ s b)
    (child : NegBody sig M σ ρ s b)
    (ab : ApartSound ctx M σ ρ a (neg s b)) (ba : ApartSound ctx M σ ρ (neg s b) a)
    (z : M.Val) :
    M.denote σ ρ (ctx.both s a (neg s b)) z ↔ M.denote σ ρ a z ∧ ¬ M.denote σ ρ b z := by
  rw [both_iff ha (sorted_neg hb child) ab ba z, neg_iff hb child z]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.inside z h.1, h.2⟩⟩

theorem defined_iff (nonempty : ctx.inhabited a = true → Inhabits (M.denote σ ρ a))
    (t s : KSort) (z : M.Val) :
    M.denote σ ρ (ctx.defined t s a) z ↔ M.carrier (s.subst σ) z ∧ Inhabits (M.denote σ ρ a) := by
  unfold Context.defined
  split
  next h =>
    change False ↔ _
    refine ⟨False.elim, ?_⟩
    rintro ⟨_, y, hy⟩
    exact bot_empty h y hy
  next =>
    split
    next h => exact ⟨fun hz => ⟨hz, nonempty h⟩, And.left⟩
    next => exact Iff.rfl

theorem sorted_defined (t : KSort) : SortedAt sig M σ ρ s (ctx.defined t s a) := by
  unfold Context.defined
  split
  · exact sorted_bot
  · split
    · exact sorted_top
    · exact ⟨rfl, fun _ h => h.1⟩

end KoreLean.Exec.Guards
