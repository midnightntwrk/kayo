import KoreLean.Proofs.CellSourceShapes
import KoreLean.Proofs.Results

namespace KoreLean.CellErratum.Source

/-- Paired entry point. The evaluator still consumes the ordinary request.
    Keep the exact-syntax evidence alongside the result, including when a
    finite budget gives no observation. -/
def run (b : Backend) (text root start : String) (rs : Readings) (budget : Nat) :
    Except String (Input × Option Exec.Report) := do
  let x ← read text root start rs
  return (x, Exec.runValid (b.host x.request) x.request budget)

variable {b : Backend} {text root start : String} {rs : Readings} {budget : Nat}
    {x : Input} {report : Exec.Report} {fs : List Pat} {base : Standard}

theorem observed {answer : Option Exec.Report}
    (ran : run b text root start rs budget = .ok (x, answer)) :
    FromText text root start rs x ∧ b.runSource text root start rs budget = .ok answer := by
  unfold run at ran
  cases got : read text root start rs with
  | error _ => rw [got] at ran; contradiction
  | ok y =>
    rw [got] at ran
    have eq : (y, Exec.runValid (b.host y.request) y.request budget) = (x, answer) :=
      Except.ok.inj ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have loaded := from_text got
    exact ⟨loaded, by rw [Backend.runSource, Exec.runSourceWith, loaded.normal] <;> rfl⟩

/-- Positive answers give exact finals in every model of the source
    standard. No model existence conclusion follows just from replay. -/
theorem finals (sound : b.Sound) (supports : b.Supports base)
    (ran : run b text root start rs budget = .ok (x, some report))
    (answer : report.answer = .finals fs) :
    FromText text root start rs x ∧
    (∃ rows, report = ⟨.finals fs, .graph rows⟩) ∧
    b.verifySource text root start rs report = true ∧
    P1.Spec.Admissible x.request ∧ Writable x.request fs ∧ P2 (x.standard base) x.request fs := by
  obtain ⟨input, seen⟩ := observed ran
  have hooks : b.Supports (x.standard base) := supports
  obtain ⟨y, cert, source, _, graph, checked, valid, writes, exactSet⟩ :=
    sound.source hooks seen answer
  have eq := source.unique input.source.1
  subst y
  exact ⟨input, ⟨cert, graph⟩, checked, valid, writes, exactSet⟩

/-- The same strengthened standard can be used directly with a
    certificate produced independently of the search. -/
theorem graph {rows : Exec.Certificate} (sound : b.Sound) (supports : b.Supports base)
    (input : FromText text root start rs x)
    (checked : b.verifySource text root start rs ⟨.finals fs, .graph rows⟩ = true) :
    P1.Spec.Admissible x.request ∧ Writable x.request fs ∧ P2 (x.standard base) x.request fs := by
  rw [Backend.verifySource, Exec.verifySourceWith, input.normal] at checked
  exact sound.graph (std := x.standard base) supports checked

end KoreLean.CellErratum.Source
