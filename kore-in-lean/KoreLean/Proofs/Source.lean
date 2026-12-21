import KoreLean.Source
import KoreLean.Proofs.Parser
import KoreLean.Proofs.Ground.Reach

namespace KoreLean.Exec

variable {text root start : String} {rs : Readings} {x : Request} {id : String}
  {budget : Nat} {host : Exec.HostCompiler}

theorem runSource_accepted (ok : Parser.surfaceRequest text root start rs = .ok (.accepted x)) :
    runSource text root start rs budget host = .ok (run host x budget) := by
  have valid := (Parser.surfaceRequest_accepted ok).2.1
  rw [runSource, runSourceWith, ok, run, (P1.refusal_none x).mpr valid]

theorem verifySource_accepted (ok : Parser.surfaceRequest text root start rs = .ok (.accepted x))
    (r : Report) : verifySource text root start rs r host = verify host x r := by
  rw [verifySource, verifySourceWith, ok]

theorem runSource_refused (ok : Parser.surfaceRequest text root start rs = .ok (.refused id)) :
    runSource text root start rs budget host = .ok (some ⟨.refused id, .diagnostic⟩) ∧
    verifySource text root start rs ⟨.refused id, .diagnostic⟩ host = true := by
  simp [runSource, runSourceWith, verifySource, verifySourceWith, ok]

theorem Ground.source_complete (std : Standard) {s : KSort}
    (accepted : Parser.surfaceRequest text root start rs = .ok (.accepted x))
    (ok : Ground.supports x s = true) :
    Parser.RequestSyntax text root start rs x ∧ Parser.Surface.Checked text start x ∧
    Ground.budget? x = some (Ground.budget x) ∧ ∃ rows,
      runSource text root start rs (Ground.budget x) host = .ok (some (Ground.report rows)) ∧
      verifySource text root start rs (Ground.report rows) host = true ∧
      Ground.Certified std host x rows := by
  obtain ⟨syntaxOK, valid, written⟩ := Parser.surfaceRequest_syntax accepted
  obtain ⟨rows, runs, cert⟩ := Ground.run_complete std host valid ok
  refine ⟨syntaxOK, written, Ground.budget_eq ok, rows, ?_, ?_, cert⟩
  · rw [runSource_accepted accepted, runs _ (Nat.le_refl _)]
  · rw [verifySource_accepted accepted]
    exact cert.replay

end KoreLean.Exec
