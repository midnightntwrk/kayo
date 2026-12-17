import KoreLean.Bridge.Progress
import KoreLean.Proofs.FreeVars

/-! All-path reachability with progress, expressed in actual KORE syntax.
    The least fixed point excludes an infinite branch avoiding the goal.
    A stuck state outside the goal fails the next(top) conjunct. -/

namespace KoreLean

inductive MustReach {α : Type} (R : α → α → Prop) (q : Region α) : α → Prop where
  | now {a} : q a → MustReach R q a
  | later {a} : (∃ b, R a b) → (∀ b, R a b → MustReach R q b) → MustReach R q a

theorem Bridge.Within.mustReach {α : Type} {R : α → α → Prop} {q : Region α}
    {n : Nat} {a : α} (h : Bridge.Within R q n a) : MustReach R q a := by
  induction h with
  | now hit => exact .now hit
  | later live _ ih => exact .later live ih

/-- To refute inevitability, it suffices to have a region disjoint from
    the target with one internal successor from each of its states. -/
theorem MustReach.excludes {α : Type} {R : α → α → Prop} {q trap : Region α}
    (avoid : ∀ z, trap z → ¬ q z) (stay : ∀ z, trap z → ∃ y, R z y ∧ trap y)
    {z : α} (h : MustReach R q z) : ¬ trap z := by
  induction h with
  | now hit => exact fun hz => avoid _ hz hit
  | later _ _ ih =>
    intro hz
    obtain ⟨y, edge, hy⟩ := stay _ hz
    exact ih y edge hy

def Pat.inevitable (x : Var) (q : Pat) : Pat :=
  .bind .mu x.ty x (.bin .disj x.ty q
    (.bin .conj x.ty (.un .next x.ty (.top x.ty))
      (.un .neg x.ty (.un .next x.ty (.un .neg x.ty (.var x))))))

namespace Model

def mustBody (M : Model) (s : KSort) (q a : Region M.Val) : Region M.Val :=
  fun z => M.carrier s z ∧
    (q z ∨ (∃ y, M.step s z y ∧ M.carrier s y) ∧
      M.carrier s z ∧ ¬ ∃ y, M.step s z y ∧ M.carrier s y ∧ ¬ (M.carrier s y ∧ a y))

variable {M : Model} {s : KSort} {target : Region M.Val}

theorem must_least_iff (steps : ∀ z y, M.step s z y → M.carrier s y)
    {z : M.Val} (hz : M.carrier s z) :
    Fix.least (M.mustBody s target) z ↔ MustReach (M.step s) target z := by
  constructor
  · intro h
    refine h (MustReach (M.step s) target) ?_
    rintro a ⟨_, hit | ⟨⟨b, edge, _⟩, _, box⟩⟩
    · exact .now hit
    · refine .later ⟨b, edge⟩ ?_
      intro y step
      apply Classical.byContradiction
      intro miss
      exact box ⟨y, step, steps _ _ step, fun p => miss p.2⟩
  · intro h a closed
    revert hz
    induction h with
    | now hit => exact fun hz => closed _ ⟨hz, .inl hit⟩
    | later live _ ih =>
      intro hz
      obtain ⟨b, edge⟩ := live
      refine closed _ ⟨hz, .inr ⟨⟨b, edge, steps _ _ edge⟩, hz, ?_⟩⟩
      rintro ⟨y, step, hy, miss⟩
      exact miss ⟨hy, ih y step hy⟩

theorem inevitable_denote {σ : SortEnv} {ρ : Valuation M} {x : Var} {q : Pat}
    (setVar : x.isSet = true) (fresh : M.IgnoresSet σ ρ x q) :
    M.denote σ ρ (Pat.inevitable x q) =
      Fix.least (M.mustBody (x.ty.subst σ) (M.denote σ ρ q)) := by
  unfold IgnoresSet at fresh
  have lookup : ∀ a, (ρ.putSet x a).sets x = a := by
    intro a
    simp [Valuation.putSet]
  simp only [Pat.inevitable, denote, quantify, binary, unary, fresh, setVar,
    ite_true, lookup]
  rfl

theorem inevitable_iff {sig : Signature} (sorted : M.Sorted sig)
    {σ : SortEnv} {ρ : Valuation M} {x : Var} {q : Pat}
    (setVar : x.isSet = true) (fresh : M.IgnoresSet σ ρ x q)
    {z : M.Val} (hz : M.carrier (x.ty.subst σ) z) :
    M.denote σ ρ (Pat.inevitable x q) z ↔
      MustReach (M.step (x.ty.subst σ)) (M.denote σ ρ q) z := by
  rw [inevitable_denote setVar fresh]
  exact must_least_iff (fun _ _ h => (sorted.steps _ _ _ h).2) hz

end Model

theorem Bridge.AllWithin.inevitable {std : Standard} {req : Request} {q : Pat} {x : Var} {n : Nat}
    (progress : Bridge.AllWithin std req n q) (valid : P1.Answerable req)
    (out : req.signature.result? req.start = some x.ty)
    (target : P1.patternOK req.signature [] q = true)
    (setVar : x.isSet = true) (fresh : x ∉ q.freeVars)
    (w : Frame) (hw : w.Realizes std req) (η : Valuation w.M) (sorted : η.Sorted w.sig KSort.var) :
    Included (w.M.denotes η req.start) (w.M.denotes η (Pat.inevitable x q)) := by
  have ty : req.signature.result? req.start = some (x.ty.subst KSort.var) := by
    rw [KSort.subst_id]
    exact out
  intro z hz
  exact (Model.inevitable_iff hw.2.2.2.text.sorted setVar
    (Model.ignoresSet_of_fresh _ η (P1.binderKinds_of_patternOK target) fresh)
    (hw.start_sorted valid ty sorted z hz)).mpr
    (progress w hw _ ty η sorted z hz).mustReach

end KoreLean
