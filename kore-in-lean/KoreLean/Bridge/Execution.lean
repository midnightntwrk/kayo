import KoreLean.Bridge
import KoreLean.Proofs.Answers

namespace KoreLean.Bridge.Presentation

variable {α : Type} {d : Presentation α} {std : Standard} {host : Exec.HostCompiler}
  {x : Request} {a : α} {fs : List Pat} {w : Frame} {ρ : Valuation w.M}

/-- Join the interpreter and client routes. The first premise is the
    local semantic proof owed by KoreLean. The rest concerns a single
    observation and the client's simulation and invariant. -/
theorem safe_run {I : α → Prop} {safe : Region w.M.Val}
    (sound : ∀ step, Exec.prepare x (host x) = .ok step → Exec.StepSound std x step)
    (run : Answers (Exec.evaluator host) x (.finals fs))
    (start : x.start = d.encode a) (typed : x.signature.result? x.start = some d.ty)
    (hw : w.Realizes std x) (hρ : ρ.Sorted w.sig KSort.var)
    (cover : d.Covers w ρ) (pres : Preserved d.step I) (init : I a)
    (read : ∀ b y, d.Represents w ρ b y → I b → safe y) :
    Included (w.M.unionOf ρ fs) safe :=
  safe_outputs start typed (Exec.finals_sound sound run).2 hw hρ cover pres init read

end KoreLean.Bridge.Presentation
