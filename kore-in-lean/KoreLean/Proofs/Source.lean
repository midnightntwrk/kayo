import KoreLean.Source
import KoreLean.Proofs.Parser
import KoreLean.Proofs.Ground.Reach

namespace KoreLean.Exec

variable {text root start : String} {rs : Readings} {x : Request} {id : String}
  {budget : Nat} {host : Exec.HostCompiler}

theorem runSource_accepted (ok : Parser.surfaceRequest text root start rs = .ok (.accepted x)) :
    runSourceWith host text root start rs budget = .ok (run host x budget) := by
  have valid := (Parser.surfaceRequest_accepted ok).2.1
  rw [runSourceWith, ok, run, (P1.refusal_none x).mpr valid]

theorem verifySource_accepted (ok : Parser.surfaceRequest text root start rs = .ok (.accepted x))
    (r : Report) : verifySourceWith host text root start rs r = verify host x r := by
  rw [verifySourceWith, ok]

theorem runSource_refused (ok : Parser.surfaceRequest text root start rs = .ok (.refused id)) :
    runSourceWith host text root start rs budget = .ok (some ⟨.refused id, .diagnostic⟩) ∧
    verifySourceWith host text root start rs ⟨.refused id, .diagnostic⟩ = true := by
  simp [runSourceWith, verifySourceWith, ok]

theorem Ground.source_sound (std : Standard) {s : KSort} {report : Report} {fs : List Pat}
    (accepted : Parser.surfaceRequest text root start rs = .ok (.accepted x))
    (ok : Ground.supports x s = true)
    (ran : runSourceWith host text root start rs budget = .ok (some report))
    (answer : report.answer = .finals fs) :
    P1.Answerable x ∧ Writable x fs ∧ P2 std x fs := by
  rw [runSource_accepted accepted] at ran
  exact ⟨(Parser.surfaceRequest_accepted accepted).2.1, Ground.answer_sound std (host := host) ok
    ⟨budget, Option.map_eq_some_iff.mpr ⟨report, Except.ok.inj ran, answer⟩⟩⟩

theorem Ground.source_complete (std : Standard) {s : KSort}
    (accepted : Parser.surfaceRequest text root start rs = .ok (.accepted x))
    (ok : Ground.supports x s = true) :
    Parser.RequestSyntax text root start rs x ∧ Parser.Surface.Checked text start x ∧
    Ground.budget? x = some (Ground.budget x) ∧ ∃ rows,
      runSourceWith host text root start rs (Ground.budget x) = .ok (some (Ground.report rows)) ∧
      verifySourceWith host text root start rs (Ground.report rows) = true ∧
      Ground.Certified std host x rows := by
  obtain ⟨syntaxOK, valid, written⟩ := Parser.surfaceRequest_syntax accepted
  obtain ⟨rows, runs, cert⟩ := Ground.run_complete std host valid ok
  refine ⟨syntaxOK, written, Ground.budget_eq ok, rows, ?_, ?_, cert⟩
  · rw [runSource_accepted accepted, runs _ (Nat.le_refl _)]
  · rw [verifySource_accepted accepted]
    exact cert.replay

end KoreLean.Exec
