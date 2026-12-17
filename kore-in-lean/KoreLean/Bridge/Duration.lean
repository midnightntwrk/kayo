import KoreLean.Bridge.Client

/-! Exact observations of rewrite count. Cost here counts transitions
    in the model. Normalization passes and worklist visits are invisible. -/

namespace KoreLean.Bridge

inductive Steps {α : Type} (R : α → α → Prop) : Nat → α → α → Prop where
  | zero (a : α) : Steps R 0 a a
  | cons {n : Nat} {a b c : α} : R a b → Steps R n b c → Steps R (n+1) a c

variable {α : Type} {R : α → α → Prop} {a b : α} {n : Nat}

theorem Steps.count (p : Path R a b) : ∃ m, Steps R m a b := by
  induction p with
  | refl => exact ⟨0, .zero _⟩
  | cons edge _ ih =>
    obtain ⟨m, tail⟩ := ih
    exact ⟨m+1, .cons edge tail⟩

theorem Steps.length (p : Steps R n a b) (rank : α → Nat)
    (unit : ∀ i j, R i j → rank i = rank j + 1) : rank a = rank b + n := by
  induction p with
  | zero => rfl
  | cons edge _ ih =>
    rw [unit _ _ edge, ih] <;> rfl

def HasStart (std : Standard) (x : Request) : Prop :=
  ∃ w : Frame, w.Realizes std x ∧
    ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧ Inhabits (w.M.denotes ρ x.start)

/-- Observable length of a terminating execution. An applicable rule
    with no successor does not, by itself, give a final observation. -/
def Duration (std : Standard) (x : Request) (n : Nat) : Prop :=
  ∃ w : Frame, w.Realizes std x ∧
    ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧
      ∃ s, x.signature.result? x.start = some s ∧
        ∃ z y, w.M.denotes ρ x.start z ∧ Steps (w.M.step s) n z y ∧ w.Final s y

variable {d : Presentation α} {w : Frame} {ρ : Valuation w.M} {z y : w.M.Val}
  {std : Standard} {x : Request} {terminal : α → Prop}

theorem Presentation.Covers.steps (cov : d.Covers w ρ)
    (p : Steps (w.M.step d.ty) n z y) (start : d.Represents w ρ a z) :
    ∃ b, Steps d.step n a b ∧ d.Represents w ρ b y := by
  induction p generalizing a with
  | zero => exact ⟨a, .zero _, start⟩
  | cons edge _ ih =>
    obtain ⟨q, first, rep⟩ := cov _ _ start _ edge
    obtain ⟨b, tail, last⟩ := ih rep
    exact ⟨b, .cons first tail, last⟩

theorem Presentation.Lifts.steps (liftStep : d.Lifts w ρ)
    (p : Steps d.step n a b) (start : d.Represents w ρ a z) :
    ∃ y, Steps (w.M.step d.ty) n z y ∧ d.Represents w ρ b y := by
  induction p generalizing z with
  | zero => exact ⟨_, .zero _, start⟩
  | cons edge _ ih =>
    obtain ⟨u, first, rep⟩ := liftStep _ _ edge _ start
    obtain ⟨y, tail, last⟩ := ih rep
    exact ⟨y, .cons first tail, last⟩

/-- Only existence of one represented start is needed in the lifting
    direction. The forward direction covers every possible run. -/
theorem Simulation.duration_iff (c : Simulation d std x a)
    (final : ∀ v : Frame, v.Realizes std x → ∀ η : Valuation v.M,
      η.Sorted v.sig KSort.var → d.ReflectsFinal v η terminal)
    (seed : HasStart std x) (n : Nat) :
    Duration std x n ↔ ∃ b, Steps d.step n a b ∧ terminal b := by
  constructor
  · rintro ⟨v, hv, η, sorted, s, ty, u, t, start, path, done⟩
    have eq := Option.some.inj (ty.symm.trans c.typed)
    subst s
    rw [c.start] at start
    obtain ⟨q, hp, rep⟩ := (c.covers v hv η sorted).steps (a := a) path start
    exact ⟨q, hp, (final v hv η sorted q t rep).mpr done⟩
  · rintro ⟨q, path, done⟩
    obtain ⟨v, hv, η, sorted, u, start⟩ := seed
    have rep : d.Represents v η a u := by
      rw [c.start] at start
      exact start
    obtain ⟨t, hp, last⟩ := (c.lifts v hv η sorted).steps path rep
    exact ⟨v, hv, η, sorted, d.ty, c.typed, u, t, start, hp,
      (final v hv η sorted q t last).mp done⟩

/-- A path to a terminal witnesses that the claimed time is attainable.
    A unit decrease along *every* edge excludes other observations. -/
theorem Client.duration_rank (c : Client d std x a terminal) (seed : HasStart std x)
    (rank : α → Nat) (unit : ∀ i j, d.step i j → rank i = rank j + 1)
    (stop : ∀ i, terminal i → rank i = 0) (finish : ∃ q, d.EndsAt terminal a q)
    (n : Nat) : Duration std x n ↔ n = rank a := by
  rw [c.toSimulation.duration_iff c.reflects seed n]
  have exactTime : ∀ m q, Steps d.step m a q → terminal q → m = rank a := by
    intro m q path done
    have eq := path.length rank unit
    rw [stop q done, Nat.zero_add] at eq
    exact eq.symm
  constructor
  · rintro ⟨q, path, done⟩
    exact exactTime n q path done
  · rintro rfl
    obtain ⟨q, path, done⟩ := finish
    obtain ⟨m, timed⟩ := Steps.count path
    rw [← exactTime m q timed done]
    exact ⟨q, timed, done⟩

end KoreLean.Bridge
