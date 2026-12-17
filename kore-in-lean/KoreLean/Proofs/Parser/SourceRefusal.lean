import KoreLean.Proofs.Parser.CoreRefusal

namespace KoreLean.Parser

namespace LiteralFault

/-- A control character wins only in the absence of raw non-ASCII
    characters anywhere in the same input. -/
def Primary (ts : List Token) : LiteralFault → Prop
  | .nonASCII => Present .nonASCII ts
  | .control => ¬ Present .nonASCII ts ∧ Present .control ts

theorem primary_iff (ts : List Token) (bad : LiteralFault) :
    first ts = some bad ↔ Primary ts bad := by
  cases bad with
  | nonASCII => exact first_nonASCII ts
  | control => exact first_control ts

def Raw {α : Type} (parser : Nat → P α) (text : String) (bad : LiteralFault) : Prop :=
  ∃ ts v, Verbatim.tokens text = .ok ts ∧ parseTokens parser ts = .ok v ∧ Primary ts bad

theorem raw_iff {α : Type} (parser : Nat → P α) (text : String) (bad : LiteralFault) :
    classify parser text = some bad ↔ Raw parser text bad := by
  simp only [classify_iff, Raw, primary_iff]

/-- Only lexical faults in a source accepted by the corresponding
    verbatim grammar can be cited. The policy concerns starts alone. -/
def Diagnostic (policy : StartLiteralPolicy) (text start reason : String)
    (bad : LiteralFault) : Prop :=
  isFault reason = true ∧
    match lex text with
    | .error _ => Raw (definitionBody Verbatim.reader) text bad
    | .ok _ => policy = .useLiteralEntry ∧ Raw Verbatim.reader start bad

theorem diagnostic_iff (policy : StartLiteralPolicy) (text start reason : String)
    (bad : LiteralFault) :
    literalFailure policy text start reason = some bad ↔ Diagnostic policy text start reason bad := by
  unfold literalFailure Diagnostic
  cases isFault reason <;> cases lex text <;> cases policy <;> simp [raw_iff]

end LiteralFault

/-- Four ordinary phases, plus lexical refusals in a successfully
    recognized native input. A grammar failure without either witness
    cannot become a refusal. -/
def Refusal (policy : StartLiteralPolicy) (text root start : String) (r : Readings)
    (id : String) : Prop :=
  Surface.CoreRefusal text root start r id ∨
    ∃ reason bad, surfaceCore text root start r = .error reason ∧
      LiteralFault.Diagnostic policy text start reason bad ∧ bad.entry = id

theorem surfaceRequestWith_refusal (policy : StartLiteralPolicy) (text root start : String)
    (r : Readings) (id : String) :
    surfaceRequestWith policy text root start r = .ok (.refused id) ↔
      Refusal policy text root start r id := by
  simp only [surfaceRequestWith_refused_iff, Refusal, Surface.refused_iff,
    LiteralFault.diagnostic_iff]

theorem surfaceRequest_refused_iff (text root start : String) (r : Readings) (id : String) :
    surfaceRequest text root start r = .ok (.refused id) ↔
      Refusal .useLiteralEntry text root start r id :=
  surfaceRequestWith_refusal .useLiteralEntry text root start r id

/-- A single set of inputs cannot justify two distinct refusal IDs. -/
theorem Refusal.unique {policy : StartLiteralPolicy} {text root start a b : String} {r : Readings}
    (ha : Refusal policy text root start r a) (hb : Refusal policy text root start r b) : a = b := by
  have x := (surfaceRequestWith_refusal _ _ _ _ _ _).mpr ha
  have y := (surfaceRequestWith_refusal _ _ _ _ _ _).mpr hb
  exact SurfaceResult.refused.inj (Except.ok.inj (x.symm.trans y))

end KoreLean.Parser
