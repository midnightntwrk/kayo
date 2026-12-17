import KoreLean.Obligations

/-! A client can keep its own state type and transition relation. Each transfer
    theorem asks only for the direction of correspondence that it uses. -/

namespace KoreLean.Bridge

structure Presentation (α : Type) where
  ty : KSort
  encode : α → Pat
  step : α → α → Prop

variable {α : Type}

def Preserved (R : α → α → Prop) (I : α → Prop) : Prop :=
  ∀ a b, R a b → I a → I b

theorem preserve_path {R : α → α → Prop} {I : α → Prop}
    (pres : Preserved R I) {a b : α} (path : Path R a b) (ha : I a) : I b := by
  induction path with
  | refl => exact ha
  | cons hr _ ih => exact ih (pres _ _ hr ha)

namespace Presentation

variable (d : Presentation α)

def Represents (w : Frame) (ρ : Valuation w.M) (a : α) : Region w.M.Val :=
  w.M.denotes ρ (d.encode a)

/-- Required for safety. Every model step from a represented state has a
    corresponding client step, including all nondeterministic branches. -/
def Covers (w : Frame) (ρ : Valuation w.M) : Prop :=
  ∀ a z, d.Represents w ρ a z → ∀ y, w.M.step d.ty z y →
    ∃ b, d.step a b ∧ d.Represents w ρ b y

/-- Required for one-path claims. A typed step must be possible from
    each represented element. No determinism or unique decoding is needed. -/
def Lifts (w : Frame) (ρ : Valuation w.M) : Prop :=
  ∀ a b, d.step a b → ∀ z, d.Represents w ρ a z →
    ∃ y, w.M.step d.ty z y ∧ d.Represents w ρ b y

/-- Applicability is an independent observation. Even two simulations of
    the step relation cannot distinguish blocking from finality. -/
def ReflectsFinal (w : Frame) (ρ : Valuation w.M) (terminal : α → Prop) : Prop :=
  ∀ a z, d.Represents w ρ a z → (terminal a ↔ w.Final d.ty z)

variable {d} {w : Frame} {ρ : Valuation w.M}

theorem Covers.path (cover : d.Covers w ρ) {z y : w.M.Val}
    (p : Path (w.M.step d.ty) z y) {a : α} (ha : d.Represents w ρ a z) :
    ∃ b, Path d.step a b ∧ d.Represents w ρ b y := by
  induction p generalizing a with
  | refl => exact ⟨a, .refl a, ha⟩
  | cons h _ ih =>
    obtain ⟨b, hb, repr⟩ := cover _ _ ha _ h
    obtain ⟨c, hp, hc⟩ := ih repr
    exact ⟨c, .cons hb hp, hc⟩

theorem Lifts.path (liftStep : d.Lifts w ρ) {a b : α} (p : Path d.step a b)
    {z : w.M.Val} (hz : d.Represents w ρ a z) :
    ∃ y, Path (w.M.step d.ty) z y ∧ d.Represents w ρ b y := by
  induction p generalizing z with
  | refl => exact ⟨z, .refl z, hz⟩
  | cons h _ ih =>
    obtain ⟨u, hu, repr⟩ := liftStep _ _ h _ hz
    obtain ⟨y, hp, hy⟩ := ih repr
    exact ⟨y, .cons hu hp, hy⟩

theorem safe_reachable {a : α} {I : α → Prop} (cover : d.Covers w ρ)
    (pres : Preserved d.step I) (init : I a)
    {safe : Region w.M.Val} (read : ∀ b y, d.Represents w ρ b y → I b → safe y) :
    Included (w.Reachable d.ty (d.Represents w ρ a)) safe := by
  rintro y ⟨z, hz, path⟩
  obtain ⟨b, hb, repr⟩ := Covers.path cover path hz
  exact read b y repr (preserve_path pres hb init)

variable {std : Standard} {x : Request} {a : α}

/-- Prove a symbolic reachability claim directly against the models.
    No execution certificate, termination or converse simulation is used. -/
theorem one_path {b : α} (start : x.start = d.encode a)
    (typed : x.signature.result? x.start = some d.ty)
    (liftStep : ∀ v : Frame, v.Realizes std x →
      ∀ η : Valuation v.M, η.Sorted v.sig KSort.var → d.Lifts v η)
    (path : Path d.step a b) : P4 std x (d.encode b) := by
  intro v hv s hs η hη z hz
  have eq := Option.some.inj (hs.symm.trans typed)
  subst s
  rw [start] at hz
  exact Lifts.path (liftStep v hv η hη) path hz

/-- Every element of every reported final satisfies the user's observation
    when the answer is exact, the representation covers the steps and the
    typed invariant implies the observation. -/
theorem safe_outputs {fs : List Pat} {I : α → Prop}
    (start : x.start = d.encode a) (typed : x.signature.result? x.start = some d.ty)
    (answer : P2 std x fs) (hw : w.Realizes std x) (hρ : ρ.Sorted w.sig KSort.var)
    (cover : d.Covers w ρ) (pres : Preserved d.step I) (init : I a)
    {safe : Region w.M.Val} (read : ∀ b y, d.Represents w ρ b y → I b → safe y) :
    Included (w.M.unionOf ρ fs) safe := by
  intro y hy
  have reach := ((answer w hw d.ty typed ρ hρ y).mp hy).1
  rw [start] at reach
  exact safe_reachable cover pres init read y reach

end Presentation
end KoreLean.Bridge
