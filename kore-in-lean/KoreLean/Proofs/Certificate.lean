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

def SuccessorClosed (rows : Certificate) : Prop :=
  ∀ r ∈ rows, ∀ p ∈ r.result.successors, Covered rows p

section
variable {w : Frame} {s : KSort} {ρ : Valuation w.M} {root : Pat}

def FromRoot (w : Frame) (s : KSort) (ρ : Valuation w.M) (root p : Pat) : Prop :=
  Included (w.M.denotes ρ p) (w.Reachable s (w.M.denotes ρ root))

structure RootedGraph (w : Frame) (s : KSort) (ρ : Valuation w.M)
    (root : Pat) (rows : Certificate) : Prop where
  rootCovered : Covered rows root
  closed : SuccessorClosed rows
  reachable : ∀ r ∈ rows, FromRoot w s ρ root r.source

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

theorem graph_exact {rows : Certificate}
    (localOK : ∀ r ∈ rows, SoundRow w s ρ r)
    (graph : RootedGraph w s ρ root rows) :
    SameRegion (w.M.unionOf ρ (outputs rows)) (w.Fin s (w.M.denotes ρ root)) := by
  intro z
  constructor
  · rintro ⟨p, hp, hz⟩
    obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp hp
    rcases localOK r hr with h | ⟨_, h⟩
    · have terminal := (h.terminal z).mp ⟨p, hpr, hz⟩
      exact ⟨graph.reachable r hr z terminal.1, terminal.2⟩
    · obtain ⟨⟨y, hy, tail⟩, final⟩ := (h z).mp ⟨p, hpr, hz⟩
      obtain ⟨x, hx, path⟩ := graph.reachable r hr y hy
      exact ⟨⟨x, hx, path.trans tail⟩, final⟩
  · rintro ⟨⟨x, hx, path⟩, hf⟩
    exact complete_path localOK graph.closed path hf root graph.rootCovered hx

theorem graph_exact_of_discovered {rows : Certificate}
    (localOK : ∀ r ∈ rows, SoundRow w s ρ r)
    (disc : discovered [root] rows = true)
    (rootOK : Covered rows root) (closed : SuccessorClosed rows) :
    SameRegion (w.M.unionOf ρ (outputs rows)) (w.Fin s (w.M.denotes ρ root)) := by
  have seen : ∀ p ∈ [root], FromRoot w s ρ root p := by
    intro p h
    have e := List.mem_singleton.mp h
    subst p
    exact fun x hx => ⟨x, hx, .refl x⟩
  exact graph_exact localOK ⟨rootOK, closed, sources_reachable rows localOK [root] seen disc⟩

theorem checked_exact {step : Stepper} {rows : Certificate}
    (localOK : ∀ r, replayRow step r = true → SoundRow w s ρ r)
    (ok : check step root rows = true) :
    SameRegion (w.M.unionOf ρ (outputs rows)) (w.Fin s (w.M.denotes ρ root)) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.mem_map] at ok
  exact graph_exact_of_discovered (fun r hr => localOK r (ok.2 r hr).1)
    ok.1.1 ok.1.2 (fun r hr => (ok.2 r hr).2)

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

namespace KoreLean

structure SemanticGraph (std : Standard) (x : Request) (fs : List Pat)
    (rows : Exec.Certificate) : Prop where
  input : P1.Answerable x
  writes : Writable x fs
  outputs : fs = Exec.outputs rows
  discovered : Exec.discovered [x.start] rows = true
  covered : Exec.Covered rows x.start
  closed : Exec.SuccessorClosed rows
  localOK : ∀ w : Frame, w.Realizes std x →
    ∀ s, x.signature.result? x.start = some s →
    ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
    ∀ r ∈ rows, Exec.SoundRow w s ρ r

theorem SemanticGraph.p2 {std : Standard} {x : Request} {fs : List Pat}
    {rows : Exec.Certificate} (g : SemanticGraph std x fs rows) : P2 std x fs := by
  rw [g.outputs]
  intro w hw s hs ρ sorted
  exact Exec.graph_exact_of_discovered (g.localOK w hw s hs ρ sorted)
    g.discovered g.covered g.closed

end KoreLean
