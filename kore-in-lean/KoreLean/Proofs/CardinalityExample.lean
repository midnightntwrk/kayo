import KoreLean.Proofs.Cardinality
import KoreLean.Proofs.Generated.NoDomains

namespace KoreLean.Cardinality.Example

/-- The signature of an ordinary sort S and an unmarked constant a.
    No functional sentence, function mark, injection or rewrite. -/
def result : KSort := .app "S" []
def symbol : SymbolDecl := ⟨"a", [], [], result, false, []⟩
def operation := symbol.operation []

def sig := Signature.ofSentences [.sortDecl ⟨"S", [], false, []⟩, .symbol symbol]

theorem declarations : sig.declarations = [symbol] := by
  rw [Signature.declarations, sig, Signature.sentences_ofSentences] <;> rfl

theorem axioms : sig.axioms = [] := by
  rw [Signature.axioms, sig, Signature.sentences_ofSentences] <;> rfl

theorem clear : unopposed sig = true := by
  rw [unopposed, sig, Signature.sentences_ofSentences] <;> rfl

theorem declared : Declared sig symbol operation := by
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [declarations]
  exact .head _

theorem selected : Selected symbol := (selected_iff _).mp (by decide)

theorem unwritten (rs : Readings) : (Exec.facts sig rs).functions = .ofList [] := by
  simp [Exec.facts, Exec.factBodies_eq, axioms]

def both : Model where
  Val := Bool
  carrier := fun _ _ => True
  rel := fun _ _ _ => True
  token := fun _ _ _ => False
  step := fun _ _ _ => False

theorem sorted : both.Sorted sig :=
  ⟨fun _ _ => ⟨false, trivial⟩, fun _ _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ _ _ h => False.elim h⟩

private theorem no_mark {d : SymbolDecl} {f : Operation} {key : String}
    (decl : Declared sig d f) (mark : bare d.attrs key = true) : False := by
  have mem := decl.1
  rw [declarations, List.mem_singleton] at mem
  subst d
  exact Bool.false_ne_true mark

private theorem no_ctor {f : Operation} (ctor : isConstructor sig f) : False := by
  obtain ⟨_, decl, mark⟩ := ctor
  exact no_mark decl mark

theorem attributes {c : Choice} (choice : c Point.cardinality.key = "at-least-one") :
    AttributeLaws sig c both where
  presentation := Presentation.of_clear clear
  algebraic := Rulings.Algebra.of_clear clear
  functionBoundAt := by
    intro d f decl mark
    have mem := decl.1
    rw [declarations, List.mem_singleton] at mem
    subst d
    rcases mark with bareMark | ⟨_, named⟩
    · exact False.elim (Bool.false_ne_true bareMark)
    · exact False.elim (Bool.false_ne_true named)
  totalBound := fun _ _ decl mark => False.elim (no_mark decl mark)
  ctorTotal := fun _ _ _ _ _ _ => ⟨false, trivial⟩
  ctorCount := by
    intro _ _ _ _ one
    rw [choice] at one
    exact False.elim ((by decide : "at-least-one" ≠ "one-value") one)
  functional := fun _ _ decl mark => False.elim (no_mark decl mark)
  uniqueOutput := fun _ _ decl mark => False.elim (no_mark decl mark)
  injective := fun _ _ decl mark => False.elim (no_mark decl mark)
  constructorTotal := fun _ _ ctor => False.elim (no_ctor ctor.raw)
  monoAt := fun _ ctor => False.elim (no_ctor ctor.raw)
  apartAt := fun _ _ site =>
    False.elim (no_ctor (constructor_of_flat (fun _ _ => unopposed_no_below clear) site))
  cover := fun _ ctor => False.elim (no_ctor ctor.raw)
  finite := fun _ ctor => False.elim (no_ctor ctor.raw)

def theory := Standard.withoutExtras (fun _ => True) (fun _ _ => 50)

def frame (c : Choice) : Frame := ⟨theory, sig, c, both, fun _ => 50⟩

theorem lawful {c : Choice} (choice : c Point.cardinality.key = "at-least-one") :
    (frame c).Lawful := by
  have none : sig.rules = [] := by rw [Signature.rules, axioms] <;> rfl
  refine ⟨trivial, ?_, ?_, fun _ _ _ h => False.elim h⟩
  · change ModelsText theory sig c (fun _ => 50) both
    exact {
      sorted := sorted
      attributes := attributes choice
      sentences := by
        intro _ mem
        rw [axioms] at mem
        contradiction
      aliases := fun d l r mem => False.elim (unopposed_no_alias clear d l r mem)
      injections := Builtin.injections_of_clear clear _
      units := Units.of_clear clear
      builtin := trivial
      extra := trivial }
  · intro _ rule _ _ _ _ matched
    have mem : rule ∈ sig.rules := matched.1
    rw [none] at mem
    contradiction

theorem several : ¬ OneValue both operation :=
  fun one => Bool.false_ne_true ((oneValue_iff.mp one).2 [] trivial false true trivial trivial)

/-- A lawful two-output interpretation witnesses that t400's lower
    bound alone cannot justify a uniqueness optimization. -/
theorem weak_exists : ∃ w : Frame, w.sig = sig ∧ w.Lawful ∧
    w.choice Point.cardinality.key = "at-least-one" ∧ w.M.Total operation ∧
    ¬ OneValue w.M operation :=
  ⟨frame (fun _ => "at-least-one"), rfl, lawful (c := fun _ => "at-least-one") rfl,
    rfl, fun _ _ => ⟨false, trivial⟩, several⟩

theorem strong_forces {w : Frame} (same : w.sig = sig) (law : w.Lawful)
    (choice : w.choice Point.cardinality.key = "one-value") : OneValue w.M operation := by
  have attrs := law.text.attributes
  rw [same] at attrs
  exact oneValue attrs declared selected choice

end KoreLean.Cardinality.Example
