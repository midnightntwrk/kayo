import KoreLean.Obligations

/-! Finite one-path reachability is expressible in KORE as μX.(q ∨ next X).
    The proof uses the actual pattern denotation, independently of how a
    transition relation was obtained. -/

namespace KoreLean

def Pat.diamond (x : Var) (q : Pat) : Pat :=
  .bind .mu x.ty x (.bin .disj x.ty q (.un .next x.ty (.var x)))

namespace Model

variable {M : Model} {s : KSort} {target : Region M.Val}

def CanReach (M : Model) (s : KSort) (target : Region M.Val) : Region M.Val :=
  fun z => ∃ y, Path (M.step s) z y ∧ target y

def reachBody (M : Model) (s : KSort) (target a : Region M.Val) : Region M.Val :=
  fun z => M.carrier s z ∧
    (target z ∨ ∃ y, M.step s z y ∧ M.carrier s y ∧ a y)

theorem reachBody_mono : Fix.Monotone (M.reachBody s target) := by
  rintro a b hab z ⟨hz, h⟩
  refine ⟨hz, ?_⟩
  rcases h with endHere | ⟨y, step, hy, ha⟩
  · exact .inl endHere
  · exact .inr ⟨y, step, hy, hab y ha⟩

theorem reach_least_iff (steps : ∀ a b, M.step s a b → M.carrier s b)
    {z : M.Val} (hz : M.carrier s z) :
    Fix.least (M.reachBody s target) z ↔ M.CanReach s target z := by
  constructor
  · intro least
    refine least (M.CanReach s target) ?_
    rintro a ⟨_, h⟩
    rcases h with here | ⟨b, step, _, y, path, done⟩
    · exact ⟨a, .refl a, here⟩
    · exact ⟨y, .cons step path, done⟩
  · rintro ⟨y, path, done⟩ a closed
    revert hz done
    induction path with
    | refl => exact fun ha hd => closed _ ⟨ha, .inl hd⟩
    | cons h _ ih =>
      intro hz done
      have hb := steps _ _ h
      exact closed _ ⟨hz, .inr ⟨_, h, hb, ih hb done⟩⟩

/-- Semantic freshness is sufficient. A free-variable analysis can
    discharge this once, uniformly over all models of a given text. -/
def IgnoresSet (M : Model) (σ : SortEnv) (ρ : Valuation M) (x : Var) (q : Pat) : Prop :=
  ∀ a, M.denote σ (ρ.putSet x a) q = M.denote σ ρ q

theorem diamond_denote {σ : SortEnv} {ρ : Valuation M} {x : Var} {q : Pat}
    (setVar : x.isSet = true) (fresh : M.IgnoresSet σ ρ x q) :
    M.denote σ ρ (Pat.diamond x q) =
      Fix.least (M.reachBody (x.ty.subst σ) (M.denote σ ρ q)) := by
  unfold IgnoresSet at fresh
  have lookup : ∀ a, (ρ.putSet x a).sets x = a := by
    intro a
    simp [Valuation.putSet]
  simp only [Pat.diamond, denote, quantify, binary, unary, fresh, setVar,
    ite_true, lookup]
  rfl

theorem diamond_iff {sig : Signature} (sorted : M.Sorted sig)
    {σ : SortEnv} {ρ : Valuation M} {x : Var} {q : Pat}
    (setVar : x.isSet = true) (fresh : M.IgnoresSet σ ρ x q)
    {z : M.Val} (hz : M.carrier (x.ty.subst σ) z) :
    M.denote σ ρ (Pat.diamond x q) z ↔
      M.CanReach (x.ty.subst σ) (M.denote σ ρ q) z := by
  rw [diamond_denote setVar fresh]
  exact reach_least_iff (fun _ _ h => (sorted.steps _ _ _ h).2) hz

end Model

/-- The symbolic one-path obligation is denotational inclusion of the
    start in a concrete KORE fixed-point pattern under each valuation. -/
theorem P4.iff_diamond {std : Standard} {req : Request} {q : Pat} {x : Var}
    (setVar : x.isSet = true) (ty : req.signature.result? req.start = some (x.ty.subst KSort.var))
    (fresh : ∀ w : Frame, w.Realizes std req → ∀ η : Valuation w.M, η.Sorted w.sig KSort.var →
      w.M.IgnoresSet KSort.var η x q)
    (typed : ∀ w : Frame, w.Realizes std req → ∀ η : Valuation w.M, η.Sorted w.sig KSort.var →
      Included (w.M.denotes η req.start) (w.M.carrier (x.ty.subst KSort.var))) :
    P4 std req q ↔
      ∀ w : Frame, w.Realizes std req → ∀ η : Valuation w.M, η.Sorted w.sig KSort.var →
        Included (w.M.denotes η req.start) (w.M.denotes η (Pat.diamond x q)) := by
  constructor
  · intro h w hw η hη z hz
    exact (Model.diamond_iff hw.2.2.2.text.sorted setVar (fresh w hw η hη)
      (typed w hw η hη z hz)).mpr (h w hw _ ty η hη z hz)
  · intro h w hw s hs η hη z hz
    have eq := Option.some.inj (hs.symm.trans ty)
    subst s
    exact (Model.diamond_iff hw.2.2.2.text.sorted setVar (fresh w hw η hη)
      (typed w hw η hη z hz)).mp (h w hw η hη z hz)

end KoreLean
