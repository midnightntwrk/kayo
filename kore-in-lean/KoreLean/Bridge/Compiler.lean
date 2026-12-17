import KoreLean.Bridge.Client

/-! Source-language boundary. The source step relation can be independent
    of KORE and of the typed language view. One source step may take zero
    or many target steps. This direction transports safety, not deadlines. -/

namespace KoreLean.Bridge

variable {S α : Type}

/-- The compiler obligation concerns every source step, including
    nondeterministic choices. The request and its initial state are
    bound by Simulation separately. -/
def Compiles (R : S → S → Prop) (d : Presentation α) (lower : S → α) : Prop :=
  ∀ a b, R a b → Path d.step (lower a) (lower b)

variable {R : S → S → Prop} {d : Presentation α} {lower : S → α} {a b : S}
  {std : Standard} {x : Request}

theorem Compiles.path (compiler : Compiles R d lower) (route : Path R a b) :
    Path d.step (lower a) (lower b) := by
  induction route with
  | refl => exact .refl _
  | cons edge _ ih => exact (compiler _ _ edge).trans ih

theorem Compiles.reaches (compiler : Compiles R d lower)
    (adapter : Simulation d std x (lower a)) (route : Path R a b) :
    P4 std x (d.encode (lower b)) :=
  adapter.onePath (compiler.path route)

/-- Apply a model theorem to source-language executions. The selected
    frame, valuation and initial element rule out vacuity from either an
    inconsistent theory or an empty initial pattern. -/
theorem Compiles.safety (compiler : Compiles R d lower)
    (adapter : Simulation d std x (lower a))
    {w : Frame} {ρ : Valuation w.M} (hw : w.Realizes std x)
    (sorted : ρ.Sorted w.sig KSort.var) (live : Inhabits (w.M.denotes ρ x.start))
    {obs : Region w.M.Val} {good : S → Prop}
    (safe : Included (w.Reachable d.ty (w.M.denotes ρ x.start)) obs)
    (read : ∀ t y, d.Represents w ρ (lower t) y → obs y → good t)
    (route : Path R a b) : good b := by
  obtain ⟨z, hz⟩ := live
  obtain ⟨y, path, hit⟩ :=
    compiler.reaches adapter route w hw d.ty adapter.typed ρ sorted z hz
  exact read b y hit (safe y ⟨z, hz, path⟩)

end KoreLean.Bridge
