import KoreLean.Bridge.Client
import KoreLean.Proofs.Results

namespace KoreLean.Bridge

/-- An external producer may supply the entire graph. Only the verified
    answer and its correspondence to this request enter the conclusion. -/
theorem Coverage.replay {α : Type} {d : Presentation α} {std : Standard}
    {x : Request} {a : α} {I : α → Prop} {fs : List Pat} {rows : Exec.Certificate}
    {w : Frame} {ρ : Valuation w.M} {b : Backend}
    (c : Coverage d std x a) (pres : Preserved d.step I) (init : I a)
    (sound : b.Sound) (laws : b.Supports std)
    (verified : Exec.verify (b.host x) x ⟨.finals fs, .graph rows⟩ = true)
    (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var) :
    Included (w.M.unionOf ρ fs) (d.Image w ρ I) :=
  c.reported pres init (sound.graph laws verified).2.2 hw sorted

end KoreLean.Bridge
