import KoreLean.Proofs.Parser.Views
import KoreLean.Proofs.Parser.Written

namespace KoreLean.Parser
namespace Surface

/-- The auxiliary parser retains the written heads that desugaring can
    erase, under the same root and original pair of source strings. -/
def Checked (text start : String) (x : Request) : Prop :=
  (∃ d, readDefinition text = .ok d ∧
    (∀ m ∈ d.modules, ∀ s ∈ m.sentences, aliasArgs s = true) ∧
    P1.Across d fun sig s =>
      ∀ p ∈ P1.patterns s, ∀ c ∈ chains p, ValidChain sig s.params c) ∧
  ∃ p, readStart start = .ok p ∧ ∀ c ∈ chains p, ValidChain x.signature [] c

theorem beforeStart_ok {written d : Definition} {root : String}
    (ok : beforeStart written d root = none) :
    P1.Valid d ∧ ∀ m ∈ written.modules, ∀ s ∈ m.sentences, aliasArgs s = true := by
  unfold beforeStart at ok
  cases first : P1.firstFailure (P1.definitionChecks d) with
  | some _ => rw [first] at ok; contradiction
  | none =>
    refine ⟨(P1.definitionChecks_iff d).mp ((P1.firstFailure_none _).mp first), ?_⟩
    cases h : written.modules.all (fun m => m.sentences.all aliasArgs) with
    | true => exact fun m hm => List.all_eq_true.mp (List.all_eq_true.mp h m hm)
    | false => rw [first, h] at ok; contradiction

theorem finish_ok {x y : Request} (ok : finish y = .accepted x) :
    y = x ∧ P1.Passes (P1.requestChecks x) := by
  unfold finish at ok
  cases first : P1.firstFailure (P1.requestChecks y) with
  | some _ => rw [first] at ok; contradiction
  | none =>
    rw [first] at ok
    have eq := SurfaceResult.accepted.inj ok
    subst x
    exact ⟨rfl, (P1.firstFailure_none _).mp first⟩

theorem accepted {text root start : String} {r : Readings} {x : Request}
    (ok : surfaceRequest text root start r = .ok (.accepted x)) :
    request text root start r = .ok x ∧ P1.Answerable x ∧ Checked text start x := by
  rw [surfaceRequest_accepts] at ok
  unfold surfaceCore at ok
  obtain ⟨defs, got, step⟩ := read_ok ok
  obtain ⟨keep, shared⟩ := definitionViews_ok got
  cases defCheck : checkDefinition defs.written with
  | some stop =>
    rw [defCheck] at step
    have impossible : stop.result = .accepted x := Except.ok.inj step
    cases stop <;> cases impossible
  | none =>
    rw [defCheck] at step
    obtain ⟨d, normal, afterDef⟩ := read_ok (p := defs.normalized) step
    have parsed := shared.trans normal
    cases header : beforeStart defs.written d root with
    | some entry =>
      rw [header] at afterDef
      have impossible : SurfaceResult.refused entry = .accepted x := Except.ok.inj afterDef
      cases impossible
    | none =>
      rw [header] at afterDef
      obtain ⟨starts, gotStart, continueStart⟩ := read_ok (p := startViews start) afterDef
      obtain ⟨keptStart, sharedStart⟩ := startViews_ok gotStart
      cases startCheck : checkStart (Signature.ofModule d root) starts.written with
      | some stop =>
        rw [startCheck] at continueStart
        have impossible : stop.result = .accepted x := Except.ok.inj continueStart
        cases stop <;> cases impossible
      | none =>
        rw [startCheck] at continueStart
        obtain ⟨p, normalStart, last⟩ := read_ok (p := starts.normalized) continueStart
        have ordinary := sharedStart.trans normalStart
        change (Except.ok (finish ⟨d, root, p, r, [], .auto⟩) : Except String _) = .ok (.accepted x) at last
        obtain ⟨eq, requestOK⟩ := finish_ok (Except.ok.inj last)
        subst x
        obtain ⟨valid, left⟩ := beforeStart_ok header
        refine ⟨?_, ⟨valid, requestOK⟩, ⟨defs.written, keep, left, checkDefinition_across defCheck⟩,
          ⟨starts.written, keptStart, (checkStart_iff _ _).mp startCheck⟩⟩
        rw [request, parsed, ordinary] <;> rfl

end Surface

theorem surfaceRequest_accepted {text root start : String} {r : Readings} {x : Request}
    (ok : surfaceRequest text root start r = .ok (.accepted x)) :
    request text root start r = .ok x ∧ P1.Answerable x ∧ Surface.Checked text start x :=
  Surface.accepted ok

theorem surfaceRequest_syntax {text root start : String} {r : Readings} {x : Request}
    (ok : surfaceRequest text root start r = .ok (.accepted x)) :
    RequestSyntax text root start r x ∧ P1.Answerable x ∧ Surface.Checked text start x := by
  obtain ⟨parsed, more⟩ := surfaceRequest_accepted ok
  exact ⟨(parse_request_iff _ _ _ _ _).mp parsed, more⟩

end KoreLean.Parser
