import KoreLean.Proofs.TotalFunction
import KoreLean.Proofs.Generated.Registry
import KoreLean.Rulings.Catalogue
import KoreLean.Proofs.Generated.Finite

/-! Connect the declaration-level t465 proof to the shipped evaluator,
    its P3 checker, certificate replay and inhabited final states. -/

namespace KoreLean.Cardinality.TotalFunction

open Exec

private theorem rules (full : Bool) : (request full).signature.rules = [] := by
  rw [Signature.rules, noAxioms] <;> rfl

theorem checked_model (full : Bool) :
    Backend.runtimeModel? Registry.parameters (request full) = some true ∧
    ∃ w : Frame, w.Realizes (Backend.runtime.registryStandard Registry.parameters (fun _ _ => none)) (request full) ∧
      (Backend.runtime.compile (request full)).spec (request full).signature w.choice w.M := by
  apply Backend.constructor_free (valid full) _ (clear full) (noDomains full)
    _ _ (fun _ _ => none)
  · exact ⟨List.nodup_nil, fun _ h => by contradiction⟩
  · rw [SingletonModel.noConstructors, decls]
    cases full <;> rfl
  · rw [GeneratedModel.staticRules, rules] <;> rfl

private theorem runs (host : Exec.HostCompiler) (silent : refute? host (request true) = none) :
    ∃ rows, run host (request true) 2 = some ⟨.finals [(request true).start], .graph rows⟩ ∧
      verify host (request true) ⟨.finals [(request true).start], .graph rows⟩ = true := by
  have consistent : inconsistent? (request true).signature = none := by
    rw [inconsistent?, noAxioms] <;> rfl
  have idle : inert (request true) = true := by
    simp only [inert, clear, decls] <;> rfl
  have hf : (request true).start.finalForm = true := rfl
  have eq : stationaryTerms? (request true) (host (request true)) = .ok [(request true).start] := by
    simp [stationaryTerms?, hf, idle]
  have result := stationary_run host (valid true) consistent silent (rules true) hf eq
  exact ⟨_, result⟩

private theorem live (host : Builtin.Host) :
    (Context.make (request true) host).inhabited (request true).start = true := by
  have hit := recognized true host
  change (true && ((Context.make (request true) host).total op.head ||
    (Context.make (request true) host).hostSingleton op.head [.top s])) = true
  unfold Context.functional at hit
  rw [Context.total, hit] <;> rfl

/-- This uses the actual runtime catalogue. The output pattern denotes
    at least one final state in a realizing model. It need not designate
    the same carrier element in different models. -/
theorem replayed :
    let x := request true
    let std := Backend.runtime.registryStandard Registry.parameters (fun _ _ => none)
    let host := Backend.runtime.host
    P3 std x ∧ (∀ w : Frame, w.Realizes std x → OneValue w.M op) ∧
    (∃ rows, run host x 2 = some ⟨.finals [x.start], .graph rows⟩ ∧
      verify host x ⟨.finals [x.start], .graph rows⟩ = true) ∧
    P2 std x [x.start] ∧
    ∃ w : Frame, w.Realizes std x ∧ ∃ t, x.signature.result? x.start = some t ∧
      ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧ Inhabits (w.Fin t (w.M.denotes ρ x.start)) := by
  let x := request true
  let host := Backend.runtime.host
  have laws := Backend.runtime.supports_standard (Registry.Admissible Registry.parameters) (fun _ _ _ => True) (fun _ _ => none)
  have silent : refute? host x = none := by
    cases found : refute? host x with
    | none => rfl
    | some r =>
      exact False.elim (refute_sound Backend.runtime_sound laws (valid true) found corrected.1)
  have runCheck := runs host silent
  obtain ⟨_, _, replay⟩ := runCheck
  have p2 := (Backend.runtime_sound.graph laws replay).2.2
  refine ⟨corrected.1, corrected.2, runs host silent, p2, ?_⟩
  obtain ⟨w, hw, _⟩ := (checked_model true).2
  obtain ⟨t, result, good⟩ := (valid true).start_sort
  have basis := Backend.runtime_sound.basis laws (valid true) w hw
  obtain ⟨y, _⟩ := basis.model.nonempty t good
  obtain ⟨ρ, sorted⟩ := valuation_exists basis.model KSort.var y
  have start := (valid true).start_checked
  simp only [P1.patternOK, Bool.and_eq_true] at start
  obtain ⟨z, hz⟩ := basis.inhabited ρ sorted _ start.1.2 (live (host x))
  have sorted' : ρ.Sorted w.sig KSort.var := by rw [hw.2.1]; exact sorted
  exact ⟨w, hw, t, result, ρ, sorted', z,
    (p2 w hw t result ρ sorted' z).mp ⟨_, .head _, hz⟩⟩

end KoreLean.Cardinality.TotalFunction
