import KoreLean.Parser.Surface

namespace KoreLean.Parser.LiteralFault

/-- Source order is irrelevant to this fact. Delimiters and raw escape
    spellings are kept, so a spelled escape such as backslash-x-8-0 does
    not witness a raw character. -/
def Present (kind : LiteralFault) (ts : List Token) : Prop :=
  ∃ raw : String, Token.literal raw ∈ ts ∧ ∃ c ∈ raw.toList, kind.matchesChar c = true

theorem present_iff (kind : LiteralFault) (ts : List Token) :
    Present kind ts ↔ ts.any (occurs kind) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨raw, h, witness⟩
    exact ⟨.literal raw, h, List.any_eq_true.mpr witness⟩
  · rintro ⟨t, h, seen⟩
    cases t with
    | word _ => contradiction
    | literal raw => exact ⟨raw, h, List.any_eq_true.mp seen⟩

theorem first_nonASCII (ts : List Token) :
    first ts = some .nonASCII ↔ Present .nonASCII ts := by
  rw [first, present_iff]
  cases ts.any (occurs .nonASCII) <;> cases ts.any (occurs .control) <;> simp

theorem first_control (ts : List Token) :
    first ts = some .control ↔ ¬ Present .nonASCII ts ∧ Present .control ts := by
  rw [first, present_iff, present_iff]
  cases ts.any (occurs .nonASCII) <;> cases ts.any (occurs .control) <;> simp

theorem classify_iff {α : Type} (parser : Nat → P α) (text : String) (bad : LiteralFault) :
    classify parser text = some bad ↔
    ∃ ts v, Verbatim.tokens text = .ok ts ∧ parseTokens parser ts = .ok v ∧
      first ts = some bad := by
  unfold classify
  cases read : Verbatim.tokens text with
  | error _ => simp [Except.toOption]
  | ok ts =>
    cases parsed : parseTokens parser ts with
    | error _ => simp [Except.toOption, parsed]
    | ok v => simp [Except.toOption, parsed]

end KoreLean.Parser.LiteralFault

namespace KoreLean.Parser

theorem literalFailure_definition {text start reason : String} {policy : StartLiteralPolicy}
    {e : String} (failure : lex text = .error e) (raw : LiteralFault.isFault reason = true) :
    literalFailure policy text start reason =
      LiteralFault.classify (definitionBody Verbatim.reader) text := by
  simp [literalFailure, failure, raw]

theorem literalFailure_start {text start reason : String} {ts : List Token}
    (validLex : lex text = .ok ts) (raw : LiteralFault.isFault reason = true) :
    literalFailure .keepParserError text start reason = none ∧
    literalFailure .useLiteralEntry text start reason =
      LiteralFault.classify Verbatim.reader start := by
  simp [literalFailure, validLex, raw]

/-- A source refusal comes from a failed surface check or from an
    identified raw literal fault. Other grammar errors stay errors. -/
theorem surfaceRequestWith_refused_iff (policy : StartLiteralPolicy)
    (text root start : String) (r : Readings) (id : String) :
    surfaceRequestWith policy text root start r = .ok (.refused id) ↔
      surfaceCore text root start r = .ok (.refused id) ∨
      ∃ reason bad, surfaceCore text root start r = .error reason ∧
        literalFailure policy text start reason = some bad ∧ bad.entry = id := by
  unfold surfaceRequestWith
  cases surfaceCore text root start r with
  | ok result => simp
  | error reason =>
    cases fault : literalFailure policy text start reason <;> simp [fault]

end KoreLean.Parser
