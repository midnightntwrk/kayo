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
    (verified : Exec.verify b.host x ⟨.finals fs, .graph rows⟩ = true)
    (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var) :
    Included (w.M.unionOf ρ fs) (d.Image w ρ I) :=
  c.reported pres init (sound.graph laws verified).2.2 hw sorted

/-- Executable exact-expansion certificate verifier over an acyclic derivation store
    paired with a (possibly cyclic) state expansion graph. -/
def verifyExact (host : Exec.HostCompiler) (x : Request) (cert : Exec.ExactCertificate) : Bool :=
  match P1.refusal x with
  | some _ => false
  | none =>
    match Exec.prepare x (host x) with
    | .error _ => false
    | .ok step =>
      writable x cert.allFinals && Exec.checkExact step x.start cert

/-- Kernel soundness bridge: an accepted `verifyExact = true` run implies `Exec.verify = true`
    on the projected base graph. -/
theorem verifyExact_implies_verify {host : Exec.HostCompiler} {x : Request}
    {cert : Exec.ExactCertificate} (ok : verifyExact host x cert = true) :
    Exec.verify host x ⟨.finals cert.allFinals, .graph cert.toCertificate⟩ = true := by
  unfold verifyExact at ok
  cases hv : P1.refusal x with
  | some _ => simp [hv] at ok
  | none =>
    cases hp : Exec.prepare x (host x) with
    | error _ => simp [hv, hp] at ok
    | ok step =>
      simp only [hv, hp, Bool.and_eq_true] at ok
      unfold Exec.verify
      simp only [hv, hp, Bool.and_eq_true, beq_iff_eq]
      exact ⟨ok.1, Exec.checkExact_implies_check ok.2, rfl⟩

/-- Kernel `ValidGraph` theorem from an accepted `ExactCertificate` (including cyclic
    state graphs `a -> b -> a` and equal-priority branching `a -> b, a -> c`). -/
theorem exact_verify_implies_validGraph {b : Backend} {x : Request}
    {cert : Exec.ExactCertificate} (ok : verifyExact b.host x cert = true) :
    Backend.ValidGraph b x cert.allFinals cert.toCertificate :=
  Backend.validGraph (verifyExact_implies_verify ok)

/-- End-to-end invariant transfer from an accepted `ExactCertificate`. -/
theorem Coverage.replayExact {α : Type} {d : Presentation α} {std : Standard}
    {x : Request} {a : α} {I : α → Prop} {cert : Exec.ExactCertificate}
    {w : Frame} {ρ : Valuation w.M} {b : Backend}
    (c : Coverage d std x a) (pres : Preserved d.step I) (init : I a)
    (sound : b.Sound) (laws : b.Supports std)
    (verified : verifyExact b.host x cert = true)
    (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var) :
    Included (w.M.unionOf ρ cert.allFinals) (d.Image w ρ I) :=
  c.replay pres init sound laws (verifyExact_implies_verify verified) hw sorted

end KoreLean.Bridge
