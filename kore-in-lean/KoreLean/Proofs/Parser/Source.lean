import KoreLean.Proofs.Parser.Scanner
import KoreLean.Proofs.Parser.Surface

namespace KoreLean.Parser

/-- The two texts of a request, independently of executable scanning,
    parser fuel, parser state and validation. Identifier predicates, the
    table of hexadecimal digits and the sugar folds are shared primitives. -/
def SourceRequest (text root start : String) (r : Readings) (x : Request) : Prop :=
  x.root = root ∧ x.readings = r ∧ x.writtenCensus = [] ∧ x.evalMode = .auto ∧
  (∃ ts, Tokenizes text ts ∧ DefinitionSyntax ts x.definition) ∧
  (∃ ts, Tokenizes start ts ∧ PatternSyntax ts x.start)

theorem sort_source_iff (text : String) (s : KSort) :
    parseAll readSort text = .ok s ↔
      sortNamesOK s = true ∧ Tokenizes text (sortTokens s) := by
  rw [parse_sort_iff, lex_iff]

theorem pattern_source_iff (text : String) (p : Pat) :
    pattern text = .ok p ↔ ∃ ts, Tokenizes text ts ∧ PatternSyntax ts p := by
  simp only [parse_pattern_iff, lex_iff]

theorem definition_source_iff (text : String) (d : Definition) :
    definition text = .ok d ↔ ∃ ts, Tokenizes text ts ∧ DefinitionSyntax ts d := by
  simp only [parse_definition_iff, lex_iff]

theorem request_source_iff (text root start : String) (r : Readings) (x : Request) :
    request text root start r = .ok x ↔ SourceRequest text root start r x := by
  simp only [parse_request_iff, RequestSyntax, SourceRequest, lex_iff]

theorem SourceRequest.unique {text root start : String} {r : Readings} {x y : Request}
    (left : SourceRequest text root start r x) (right : SourceRequest text root start r y) :
    x = y :=
  Except.ok.inj (((request_source_iff _ _ _ _ _).mpr left).symm.trans
    ((request_source_iff _ _ _ _ _).mpr right))

theorem surfaceRequest_source {text root start : String} {r : Readings} {x : Request}
    (ok : surfaceRequest text root start r = .ok (.accepted x)) :
    SourceRequest text root start r x ∧ P1.Answerable x ∧ Surface.Checked text start x := by
  obtain ⟨parsed, checked⟩ := surfaceRequest_accepted ok
  exact ⟨(request_source_iff _ _ _ _ _).mp parsed, checked⟩

end KoreLean.Parser
