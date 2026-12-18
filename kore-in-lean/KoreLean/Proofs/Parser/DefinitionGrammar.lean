import KoreLean.Proofs.Parser.ModuleGrammar

namespace KoreLean.Parser

inductive DefinitionSyntax : List Token → Definition → Prop where
  | mk {ts rest : List Token} {a : Attrs} {ms : List KModule}
      (attrs : AttrSyntax ts a) (modules : ModulesSyntax rest ms) (nonempty : ms ≠ []) :
      DefinitionSyntax (ts ++ rest) ⟨a, ms⟩

/-- The external request format has two KORE texts. The root and readings
    are supplied independently of the grammar and must be preserved exactly. -/
def RequestSyntax (text root start : String) (r : Readings) (x : Request) : Prop :=
  x.root = root ∧ x.readings = r ∧ x.writtenCensus = [] ∧ x.evalMode = .auto ∧
  (∃ ts, lex text = .ok ts ∧ DefinitionSyntax ts x.definition) ∧
  (∃ ts, lex start = .ok ts ∧ PatternSyntax ts x.start)

theorem definition_sound {text : String} {d : Definition} (ok : definition text = .ok d) :
    ∃ tokens, lex text = .ok tokens ∧ DefinitionSyntax tokens d := by
  obtain ⟨ts, scanned, parsed⟩ := parseAll_ok (p := readDefinition) (s := text) ok
  refine ⟨ts, scanned, ?_⟩
  rw [readDefinition] at parsed
  obtain ⟨a, rest, got, step1⟩ := bind_ok parsed
  obtain ⟨ms, tail, body, done⟩ := bind_ok step1
  obtain ⟨ats, attrsOK, eq⟩ := attrs_sound _ _ _ _ got
  obtain ⟨_, items, modulesOK, same⟩ := modules_sound _ [] _ _ _ body
  change ms = items at same
  subst items
  cases empty : ms.isEmpty with
  | true =>
    rw [empty] at done
    contradiction
  | false =>
    rw [empty] at done
    change (Except.ok (Definition.mk a ms, tail) : Except String _) = .ok (d, []) at done
    have pair := Prod.mk.inj (Except.ok.inj done)
    rw [eq, ← pair.1]
    exact .mk attrsOK modulesOK (by intro nil; rw [nil] at empty; contradiction)

theorem definition_complete {text : String} {ts : List Token} {d : Definition}
    (tokens : lex text = .ok ts) (syntaxOK : DefinitionSyntax ts d) :
    definition text = .ok d := by
  apply parseAll_of_run (p := readDefinition) tokens
  cases syntaxOK with
  | @mk ats rest a ms attrsOK modulesOK nonempty =>
    let n := (ats ++ rest).length + 1
    have atts := attrsOK.accepts n (by unfold n; rw [List.length_append]; omega) rest
    have body := modulesOK.accepts n (by unfold n; rw [List.length_append]; omega) []
    have more : ms.isEmpty = false :=
      Bool.eq_false_iff.mpr (fun h => nonempty (List.isEmpty_iff.mp h))
    change (readDefinition n).run (ats ++ rest) = _
    change (modules [] n).run rest = .ok (ms, []) at body
    rw [readDefinition, run_after atts, run_after body, more] <;> rfl

theorem parse_definition_iff (text : String) (d : Definition) :
    definition text = .ok d ↔ ∃ ts, lex text = .ok ts ∧ DefinitionSyntax ts d :=
  ⟨definition_sound, fun ⟨_, scanned, syntaxOK⟩ => definition_complete scanned syntaxOK⟩

theorem parse_request_iff (text root start : String) (r : Readings) (x : Request) :
    request text root start r = .ok x ↔ RequestSyntax text root start r x := by
  constructor
  · intro ok
    unfold request at ok
    cases first : definition text with
    | error _ => rw [first] at ok; contradiction
    | ok d =>
      rw [first] at ok
      cases second : pattern start with
      | error _ => rw [second] at ok; contradiction
      | ok p =>
        rw [second] at ok
        change (Except.ok (Request.mk d root p r [] .auto) : Except String _) = .ok x at ok
        rw [← Except.ok.inj ok]
        exact ⟨rfl, rfl, rfl, rfl, definition_sound first, pattern_sound second⟩
  · cases x
    rintro ⟨rfl, rfl, empty, rfl, defOK, patOK⟩
    cases empty
    rw [request, (parse_definition_iff _ _).mpr defOK, (parse_pattern_iff _ _).mpr patOK] <;> rfl

end KoreLean.Parser
