import KoreLean.Bridge

/-! A typed state can stand for several elements of one model. To obtain
    exact output sets we need every represented endpoint to have a history. -/

namespace KoreLean.Bridge.Presentation

variable {α : Type} (d : Presentation α)

def Fills (w : Frame) (ρ : Valuation w.M) : Prop :=
  ∀ a b, d.step a b → ∀ y, d.Represents w ρ b y →
    ∃ z, d.Represents w ρ a z ∧ w.M.step d.ty z y

def EndsAt (terminal : α → Prop) (a b : α) : Prop :=
  Path d.step a b ∧ terminal b

variable {d} {w : Frame} {ρ : Valuation w.M} {terminal : α → Prop}

theorem Fills.path (fill : d.Fills w ρ) {a b : α} (p : Path d.step a b)
    {y : w.M.Val} (hy : d.Represents w ρ b y) :
    w.Reachable d.ty (d.Represents w ρ a) y := by
  induction p with
  | refl => exact ⟨y, hy, .refl y⟩
  | cons h _ ih =>
    obtain ⟨u, hu, tail⟩ := ih hy
    obtain ⟨z, hz, head⟩ := fill _ _ h _ hu
    exact ⟨z, hz, .cons head tail⟩

/-- For nonempty singleton encodings a forward simulation already suffices. -/
theorem Lifts.fills (liftStep : d.Lifts w ρ)
    (existsRep : ∀ a, Inhabits (d.Represents w ρ a))
    (unique : ∀ b y z, d.Represents w ρ b y → d.Represents w ρ b z → y = z) :
    d.Fills w ρ := by
  intro a b h y hy
  obtain ⟨z, hz⟩ := existsRep a
  obtain ⟨u, step, hu⟩ := liftStep _ _ h z hz
  exact ⟨z, hz, (unique b u y hu hy) ▸ step⟩

theorem finals_iff (cover : d.Covers w ρ) (fill : d.Fills w ρ)
    (final : d.ReflectsFinal w ρ terminal) (a : α) (y : w.M.Val) :
    w.Fin d.ty (d.Represents w ρ a) y ↔
      ∃ b, d.EndsAt terminal a b ∧ d.Represents w ρ b y := by
  constructor
  · rintro ⟨⟨z, hz, path⟩, hf⟩
    obtain ⟨b, hp, hb⟩ := Covers.path cover path hz
    exact ⟨b, ⟨hp, (final b y hb).mpr hf⟩, hb⟩
  · rintro ⟨b, ⟨path, hf⟩, hb⟩
    exact ⟨Fills.path fill path hb, (final b y hb).mp hf⟩

/-- A client can prove P2 by characterizing its typed finals. The list
    may have duplicates and the encoding need not be injective. -/
theorem exact_outputs {std : Standard} {x : Request} {a : α} {bs : List α}
    (start : x.start = d.encode a)
    (typed : x.signature.result? x.start = some d.ty)
    (corr : ∀ v : Frame, v.Realizes std x → ∀ η : Valuation v.M, η.Sorted v.sig KSort.var →
      d.Covers v η ∧ d.Fills v η ∧ d.ReflectsFinal v η terminal)
    (ends : ∀ b, b ∈ bs ↔ d.EndsAt terminal a b) :
    P2 std x (bs.map d.encode) := by
  intro v hv s hs η hη y
  have eq := Option.some.inj (hs.symm.trans typed)
  subst s
  obtain ⟨cover, fill, final⟩ := corr v hv η hη
  rw [start]
  change v.M.unionOf η (bs.map d.encode) y ↔ v.Fin d.ty (d.Represents v η a) y
  rw [finals_iff cover fill final]
  constructor
  · rintro ⟨p, hp, hy⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    exact ⟨b, (ends b).mp hb, hy⟩
  · rintro ⟨b, hb, hy⟩
    exact ⟨d.encode b, List.mem_map.mpr ⟨b, (ends b).mpr hb, rfl⟩, hy⟩

end KoreLean.Bridge.Presentation
