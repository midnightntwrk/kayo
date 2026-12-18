import KoreLean.Proofs.Parser.Refusal

namespace KoreLean.Parser.Surface

/-- A witness carries the actual views read up to the point of refusal.
    No successful parse of a later phase is demanded. At each reached
    phase, a first failing check justifies the precise diagnostic. -/
inductive CoreRefusal (text root start : String) (r : Readings) (id : String) : Prop where
  | writtenDefinition {defs : Views Definition}
      (got : definitionViews text = .ok defs)
      (fails : ¬ AllChains defs.written)
      (first : P1.First (definitionChecks defs.written (uses defs.written)) id)
  | header {defs : Views Definition} {d : Definition}
      (got : definitionViews text = .ok defs)
      (chainsOK : AllChains defs.written)
      (normal : defs.normalized = .ok d)
      (first : P1.First (headerChecks defs.written d root) id)
  | writtenStart {defs : Views Definition} {d : Definition} {starts : Views Pat}
      (got : definitionViews text = .ok defs)
      (chainsOK : AllChains defs.written)
      (normal : defs.normalized = .ok d)
      (passed : P1.Passes (headerChecks defs.written d root))
      (initial : startViews start = .ok starts)
      (fails : InvalidWrittenStart (Signature.ofModule d root) starts.written)
      (entry : id = "kk:t463-start-not-valid-pattern")
  | request {defs : Views Definition} {d : Definition} {starts : Views Pat} {p : Pat}
      (got : definitionViews text = .ok defs)
      (chainsOK : AllChains defs.written)
      (normal : defs.normalized = .ok d)
      (passed : P1.Passes (headerChecks defs.written d root))
      (initial : startViews start = .ok starts)
      (valid : ∀ c ∈ chains starts.written, ValidChain (Signature.ofModule d root) [] c)
      (pgm : starts.normalized = .ok p)
      (first : P1.First (P1.requestChecks ⟨d, root, p, r, [], .auto⟩) id)

private theorem refused_stop {stop : Stop} {id : String} (eq : stop.result = .refused id) :
    stop = .refused id := by
  cases stop with
  | refused i => exact congrArg Stop.refused (SurfaceResult.refused.inj eq)
  | unsupported _ => contradiction

variable {text root start id : String} {r : Readings}

theorem refused (ok : surfaceCore text root start r = .ok (.refused id)) :
    CoreRefusal text root start r id := by
  unfold surfaceCore at ok
  obtain ⟨defs, got, step⟩ := read_ok ok
  cases defCheck : checkDefinition defs.written with
  | some stop =>
    rw [defCheck] at step
    have eq : stop.result = .refused id := Except.ok.inj step
    have reason := (checkDefinition_refused_iff _ _).mp
      (defCheck.trans (congrArg some (refused_stop eq)))
    exact .writtenDefinition got reason.1 reason.2
  | none =>
    rw [defCheck] at step
    have chainsOK := checkDefinition_across defCheck
    obtain ⟨d, normal, afterDef⟩ := read_ok (p := defs.normalized) step
    cases header : beforeStart defs.written d root with
    | some entry =>
      rw [header] at afterDef
      have eq : SurfaceResult.refused entry = .refused id := Except.ok.inj afterDef
      have first := (beforeStart_refused_iff _ _ _ _).mp
        (header.trans (congrArg some (SurfaceResult.refused.inj eq)))
      exact .header got chainsOK normal first
    | none =>
      rw [header] at afterDef
      have passed := (beforeStart_none_iff _ _ _).mp header
      obtain ⟨starts, initial, afterStart⟩ := read_ok (p := startViews start) afterDef
      cases startCheck : checkStart (Signature.ofModule d root) starts.written with
      | some stop =>
        rw [startCheck] at afterStart
        have eq : stop.result = .refused id := Except.ok.inj afterStart
        have reason := (checkStart_refused_iff _ _ _).mp
          (startCheck.trans (congrArg some (refused_stop eq)))
        exact .writtenStart got chainsOK normal passed initial reason.1 reason.2
      | none =>
        rw [startCheck] at afterStart
        obtain ⟨p, pgm, last⟩ := read_ok (p := starts.normalized) afterStart
        have eq : finish ⟨d, root, p, r, [], .auto⟩ = .refused id := Except.ok.inj last
        exact .request got chainsOK normal passed initial
          ((checkStart_iff _ _).mp startCheck) pgm ((finish_refused_iff _ _).mp eq)

private theorem after_read {α β : Type} (x : α) (f : α → Except String β) :
    ((Except.ok x) >>= f) = f x := rfl

theorem CoreRefusal.run (h : CoreRefusal text root start r id) :
    surfaceCore text root start r = .ok (.refused id) := by
  cases h with
  | @writtenDefinition defs got fails first =>
    have check := (checkDefinition_refused_iff defs.written id).mpr ⟨fails, first⟩
    simp only [surfaceCore, got, after_read, check] <;> rfl
  | @header defs d got chainsOK normal first =>
    have check := (checkDefinition_across_iff defs.written).mpr chainsOK
    have header := (beforeStart_refused_iff defs.written d root id).mpr first
    simp only [surfaceCore, got, after_read, check, normal, header] <;> rfl
  | @writtenStart defs d starts got chainsOK normal passed initial fails entry =>
    have check := (checkDefinition_across_iff defs.written).mpr chainsOK
    have header := (beforeStart_none_iff defs.written d root).mpr passed
    have startCheck := (checkStart_refused_iff (Signature.ofModule d root) starts.written id).mpr
      ⟨fails, entry⟩
    simp only [surfaceCore, got, after_read, check, normal, header, initial, startCheck] <;> rfl
  | @request defs d starts p got chainsOK normal passed initial valid pgm first =>
    have check := (checkDefinition_across_iff defs.written).mpr chainsOK
    have header := (beforeStart_none_iff defs.written d root).mpr passed
    have startCheck := (checkStart_iff (Signature.ofModule d root) starts.written).mpr valid
    have last := (finish_refused_iff ⟨d, root, p, r, [], .auto⟩ id).mpr first
    simp only [surfaceCore, got, after_read, check, normal, header, initial, startCheck, pgm,
      last] <;> rfl

theorem refused_iff (text root start : String) (r : Readings) (id : String) :
    surfaceCore text root start r = .ok (.refused id) ↔ CoreRefusal text root start r id :=
  ⟨refused, CoreRefusal.run⟩

end KoreLean.Parser.Surface
