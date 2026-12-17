import KoreLean.Bridge.Finals
import KoreLean.Bridge.Progress

/-! The adapter supplies these proofs once for the selected request.
    A safety-only adapter needs neither an execution engine nor totality. -/

namespace KoreLean.Bridge

variable {α : Type}

structure Coverage (d : Presentation α) (std : Standard) (x : Request) (a : α) : Prop where
  start : x.start = d.encode a
  typed : x.signature.result? x.start = some d.ty
  covers : ∀ w : Frame, w.Realizes std x → ∀ ρ : Valuation w.M,
    ρ.Sorted w.sig KSort.var → d.Covers w ρ

structure Simulation (d : Presentation α) (std : Standard) (x : Request) (a : α) : Prop
    extends Coverage d std x a where
  lifts : ∀ w : Frame, w.Realizes std x → ∀ ρ : Valuation w.M,
    ρ.Sorted w.sig KSort.var → d.Lifts w ρ

structure Client (d : Presentation α) (std : Standard) (x : Request)
    (a : α) (terminal : α → Prop) : Prop extends Simulation d std x a where
  fills : ∀ w : Frame, w.Realizes std x → ∀ ρ : Valuation w.M,
    ρ.Sorted w.sig KSort.var → d.Fills w ρ
  reflects : ∀ w : Frame, w.Realizes std x → ∀ ρ : Valuation w.M,
    ρ.Sorted w.sig KSort.var → d.ReflectsFinal w ρ terminal

variable {d : Presentation α} {std : Standard} {x : Request} {a b : α}
  {w : Frame} {ρ : Valuation w.M} {I terminal : α → Prop} {fs : List Pat}

/-- The existential witness is a compatible decoding of this particular
    element. A property of *all* decodings would need extra evidence. -/
def Presentation.Image (d : Presentation α) (w : Frame) (ρ : Valuation w.M)
    (I : α → Prop) : Region w.M.Val :=
  fun y => ∃ b, d.Represents w ρ b y ∧ I b

theorem Coverage.reachable (c : Coverage d std x a)
    (pres : Preserved d.step I) (init : I a)
    (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var) :
    Included (w.Reachable d.ty (w.M.denotes ρ x.start)) (d.Image w ρ I) := by
  rw [c.start]
  exact Presentation.safe_reachable (a := a) (c.covers w hw ρ sorted) pres init
    (fun b _ rep hb => ⟨b, rep, hb⟩)

theorem Coverage.reported (c : Coverage d std x a)
    (pres : Preserved d.step I) (init : I a) (exactSet : P2 std x fs)
    (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var) :
    Included (w.M.unionOf ρ fs) (d.Image w ρ I) :=
  fun y hy => c.reachable pres init hw sorted y
    ((exactSet w hw d.ty c.typed ρ sorted y).mp hy).1

theorem Simulation.onePath (c : Simulation d std x a) (path : Path d.step a b) :
    P4 std x (d.encode b) :=
  Presentation.one_path (a := a) (b := b) c.start c.typed c.lifts path

theorem Simulation.allPaths (c : Simulation d std x a) {n : Nat}
    (progress : Within d.step (fun q => q = b) n a) :
    AllWithin std x n (d.encode b) := by
  intro v hv s hs η hη z hz
  have eq := Option.some.inj (hs.symm.trans c.typed)
  subst s
  rw [c.start] at hz
  refine Presentation.within (c.covers v hv η hη) (c.lifts v hv η hη) progress ?_ hz
  intro q y rep same
  subst q
  exact rep

theorem Client.finals (c : Client d std x a terminal) {bs : List α}
    (ends : ∀ q, q ∈ bs ↔ d.EndsAt terminal a q) : P2 std x (bs.map d.encode) :=
  Presentation.exact_outputs (a := a) c.start c.typed
    (fun v hv η hη => ⟨c.covers v hv η hη, c.fills v hv η hη, c.reflects v hv η hη⟩) ends

end KoreLean.Bridge
