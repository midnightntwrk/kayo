import KoreLean.Interpreter.Certificate
import KoreLean.Obligations

namespace KoreLean.Exec

/-- One local equality for terminal contributions and one for the complete
    image of the source. A row can contribute both. -/
structure Exact (w : Frame) (s : KSort) (ρ : Valuation w.M) (r : Row) : Prop where
  terminal : ∀ z, w.M.unionOf ρ r.result.finals z ↔
    w.M.denotes ρ r.source z ∧ w.Final s z
  image : ∀ y, w.M.unionOf ρ r.result.successors y ↔
    ∃ z, w.M.denotes ρ r.source z ∧ w.M.step s z y

/-- A leaf may discharge the entire remaining search. It introduces no
    successor, so every recorded discovery still witnesses a real path. -/
def SoundRow (w : Frame) (s : KSort) (ρ : Valuation w.M) (r : Row) : Prop :=
  Exact w s ρ r ∨ (r.result.successors = [] ∧
    SameRegion (w.M.unionOf ρ r.result.finals) (w.Fin s (w.M.denotes ρ r.source)))

def Covered (rows : Certificate) (p : Pat) : Prop := ∃ r ∈ rows, r.source = p

section
variable {w : Frame} {s : KSort} {ρ : Valuation w.M} {root : Pat}

def FromRoot (w : Frame) (s : KSort) (ρ : Valuation w.M) (root p : Pat) : Prop :=
  Included (w.M.denotes ρ p) (w.Reachable s (w.M.denotes ρ root))

theorem child_reachable {r : Row} (hr : SoundRow w s ρ r)
    (src : FromRoot w s ρ root r.source) {p : Pat} (hp : p ∈ r.result.successors) :
    FromRoot w s ρ root p := by
  rcases hr with hr | ⟨empty, _⟩
  case inr => rw [empty] at hp; contradiction
  intro y hy
  obtain ⟨z, hz, hstep⟩ := (hr.image y).mp ⟨p, hp, hy⟩
  obtain ⟨x, hx, path⟩ := src z hz
  exact ⟨x, hx, path.trans (.cons hstep (.refl y))⟩

theorem sources_reachable (rows : Certificate)
    (localOK : ∀ r ∈ rows, SoundRow w s ρ r) (known : List Pat)
    (seen : ∀ p ∈ known, FromRoot w s ρ root p) (ok : discovered known rows = true) :
    ∀ r ∈ rows, FromRoot w s ρ root r.source := by
  induction rows generalizing known with
  | nil => simp
  | cons r rs ih =>
    rw [discovered, Bool.and_eq_true, List.contains_iff_mem] at ok
    have src := seen _ ok.1
    have hr := localOK r (.head _)
    have next : ∀ p ∈ r.result.successors ++ known, FromRoot w s ρ root p := by
      intro p hp
      cases List.mem_append.mp hp with
      | inl h => exact child_reachable hr src h
      | inr h => exact seen p h
    intro row hrow
    cases List.mem_cons.mp hrow with
    | inl h => exact h.symm ▸ src
    | inr h => exact ih (fun q hq => localOK q (.tail _ hq)) _ next ok.2 row h

theorem cover_path {rows : Certificate}
    (localOK : ∀ r ∈ rows, Exact w s ρ r)
    (closed : ∀ r ∈ rows, ∀ p ∈ r.result.successors, Covered rows p)
    {x z : w.M.Val} (path : Path (w.M.step s) x z)
    (p : Pat) (hp : Covered rows p) (hx : w.M.denotes ρ p x) :
    ∃ q, Covered rows q ∧ w.M.denotes ρ q z := by
  induction path generalizing p with
  | refl => exact ⟨p, hp, hx⟩
  | cons hstep _ ih =>
    obtain ⟨r, hr, rfl⟩ := hp
    obtain ⟨q, hq, hv⟩ := ((localOK r hr).image _).mpr ⟨_, hx, hstep⟩
    exact ih q (closed r hr q hq) hv

theorem complete_path {rows : Certificate}
    (localOK : ∀ r ∈ rows, SoundRow w s ρ r)
    (closed : ∀ r ∈ rows, ∀ p ∈ r.result.successors, Covered rows p)
    {x z : w.M.Val} (path : Path (w.M.step s) x z) (final : w.Final s z)
    (p : Pat) (hp : Covered rows p) (hx : w.M.denotes ρ p x) :
    w.M.unionOf ρ (outputs rows) z := by
  induction path generalizing p with
  | refl x =>
    obtain ⟨r, hr, rfl⟩ := hp
    have hit : w.M.unionOf ρ r.result.finals x := by
      rcases localOK r hr with h | ⟨_, h⟩
      · exact (h.terminal x).mpr ⟨hx, final⟩
      · exact (h x).mpr ⟨⟨x, hx, .refl x⟩, final⟩
    obtain ⟨q, hq, hv⟩ := hit
    exact ⟨q, List.mem_flatMap.mpr ⟨r, hr, hq⟩, hv⟩
  | @cons x y z step tail ih =>
    obtain ⟨r, hr, rfl⟩ := hp
    rcases localOK r hr with h | ⟨_, h⟩
    · obtain ⟨q, hq, hv⟩ := (h.image y).mpr ⟨x, hx, step⟩
      exact ih final q (closed r hr q hq) hv
    · obtain ⟨q, hq, hv⟩ := (h z).mpr ⟨⟨x, hx, .cons step tail⟩, final⟩
      exact ⟨q, List.mem_flatMap.mpr ⟨r, hr, hq⟩, hv⟩

theorem checked_exact {step : Stepper} {rows : Certificate}
    (localOK : ∀ r, replayRow step r = true → SoundRow w s ρ r)
    (ok : check step root rows = true) :
    SameRegion (w.M.unionOf ρ (outputs rows)) (w.Fin s (w.M.denotes ρ root)) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.mem_map] at ok
  have hexact : ∀ r ∈ rows, SoundRow w s ρ r := fun r hr => localOK r (ok.2 r hr).1
  have seen : ∀ p ∈ [root], FromRoot w s ρ root p := by
    intro p h
    have e := List.mem_singleton.mp h
    subst p
    exact fun x hx => ⟨x, hx, .refl x⟩
  have forward := sources_reachable rows hexact [root] seen ok.1.1
  intro z
  constructor
  · rintro ⟨p, hp, hz⟩
    obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp hp
    rcases hexact r hr with h | ⟨_, h⟩
    · have terminal := (h.terminal z).mp ⟨p, hpr, hz⟩
      exact ⟨forward r hr z terminal.1, terminal.2⟩
    · obtain ⟨⟨y, hy, tail⟩, final⟩ := (h z).mp ⟨p, hpr, hz⟩
      obtain ⟨x, hx, path⟩ := forward r hr y hy
      exact ⟨⟨x, hx, path.trans tail⟩, final⟩
  · rintro ⟨⟨x, hx, path⟩, hf⟩
    exact complete_path hexact (fun r hr => (ok.2 r hr).2) path hf root ok.1.2 hx

end

theorem check_sound {std : Standard} {req : Request} {step : Stepper}
    {rows : Certificate} (ok : check step req.start rows = true)
    (localOK : ∀ w : Frame, w.Realizes std req →
      ∀ s, req.signature.result? req.start = some s →
      ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
      ∀ r, replayRow step r = true → SoundRow w s ρ r) :
    P2 std req (outputs rows) :=
  fun w hw s hs ρ hρ => checked_exact (localOK w hw s hs ρ hρ) ok

end KoreLean.Exec
