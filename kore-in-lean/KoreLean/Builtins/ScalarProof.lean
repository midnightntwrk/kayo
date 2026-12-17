import KoreLean.Builtins.ScalarProof.Index
import KoreLean.Builtins.ScalarProof.Total
import KoreLean.Builtins.ScalarProof.Division

/-! Soundness of the actual scalar host. A model supplies token representations
    and the declared operation graphs. The proof recovers the symbol, sort
    instantiation, decoded values and result from the concrete dispatch. -/

namespace KoreLean.Builtin

variable {sig : Signature} {M : Model} {c : Call}

namespace Scalar

open CheckedCall

theorem binary_correct (laws : ScalarLaws sig M) (ρ : Valuation M)
    (checked : CheckedCall sig c) {s t : KSort} {a b out x y value : String}
    (ha : domainName? sig s = some a) (hb : domainName? sig t = some b)
    (ho : domainName? sig c.op.result = some out)
    (ok : binary? c.key a b out x y = some value)
    (args : c.args = [.dv s x, .dv t y]) :
    CorrectResult M ρ c (.value (.dv c.op.result value)) := by
  unfold binary? at ok
  obtain ⟨names, rest⟩ := guard_some ok
  have same : a = b := eq_of_beq names
  subst b
  dsimp (config := { failIfUnchanged := false }) only at rest
  split at rest
  · obtain ⟨i, hi, rest⟩ := bind_some rest
    obtain ⟨j, hj, result⟩ := bind_some rest
    have inp : Inputs sig c integers i j :=
      .of_tokens checked ha hb (.int hi) (.int hj) args
    exact int_correct laws ρ inp rfl ho result
  · obtain ⟨outBool, rest⟩ := guard_some rest
    obtain ⟨i, hi, rest⟩ := bind_some rest
    obtain ⟨j, hj, result⟩ := bind_some rest
    have inp : Inputs sig c booleans i j :=
      .of_tokens checked ha hb (.bool hi) (.bool hj) args
    rw [eq_of_beq outBool] at ho
    exact bool_correct laws ρ inp rfl ho result
  · have inp : Inputs sig c strings x y :=
      .of_tokens checked ha hb (.text x) (.text y) args
    exact text_correct laws ρ inp rfl ho rest
  · contradiction

theorem not_correct (laws : ScalarLaws sig M) (ρ : Valuation M)
    (checked : CheckedCall sig c) {x : String} {b : Bool}
    (key : c.key = "BOOL.not") (out : domainName? sig c.op.result = some booleans.hook)
    (read : bool? x = some b) (args : c.args = [.dv c.op.result x]) :
    CorrectResult M ρ c (.value (.dv c.op.result (toString (!b)))) := by
  obtain ⟨d, decl, attr⟩ := checked.symbol
  obtain ⟨r⟩ := laws.bools _ checked.output out
  rw [key] at attr
  have graph := laws.negate d _ decl attr (checked.unary args) out r b
  intro z
  refine Iff.trans ?_ ((Spells.printBool (!b)).denotes r ρ z).symm
  refine Iff.trans ?_ (graph z)
  rw [args, Model.denotes, Model.app_unary, Head.subst_id]
  have token := (Spells.bool read).denotes r ρ
  constructor
  · rintro ⟨a, ha, rel⟩
    rw [← (token a).mp ha] at rel
    exact rel
  · exact fun rel => ⟨_, (token _).mpr rfl, rel⟩

theorem correct (laws : ScalarLaws sig M) (ρ : Valuation M)
    (checked : CheckedCall sig c) {p : Pat}
    (ok : scalar? sig c = some p) : CorrectResult M ρ c (.value p) := by
  unfold scalar? at ok
  obtain ⟨out, ho, rest⟩ := bind_some ok
  dsimp (config := { failIfUnchanged := false }) only at rest
  split at rest
  · obtain ⟨a, ha, rest⟩ := bind_some rest
    obtain ⟨b, hb, rest⟩ := bind_some rest
    obtain ⟨value, ev, result⟩ := bind_some rest
    have eq : Pat.dv c.op.result value = p := Option.some.inj result
    rw [← eq]
    exact binary_correct laws ρ checked ha hb ho ev (by assumption)
  · obtain ⟨a, _, rest⟩ := bind_some rest
    obtain ⟨checks, rest⟩ := guard_some rest
    simp only [Bool.and_eq_true, beq_iff_eq] at checks
    obtain ⟨⟨⟨key, domain⟩, same⟩, sort⟩ := checks
    obtain ⟨b, read, result⟩ := bind_some rest
    have eq : Pat.dv c.op.result (toString (!b)) = p := Option.some.inj result
    rw [← eq]
    rw [same, domain] at ho
    exact not_correct laws ρ checked key ho read (by rw [← sort]; assumption)
  · contradiction

end Scalar

/-- No sorting hypothesis on the valuation is needed for literal calls. -/
theorem scalarHost_correct (laws : ScalarLaws sig M) (readings : Readings)
    {h : Head} {ps : List Pat} (ok : call? sig h ps = some c) (ρ : Valuation M) :
    CorrectResult M ρ c (scalarHost sig readings c) := by
  have checked := CheckedCall.of_call laws.index ok
  unfold scalarHost
  cases division : Division.call? sig c with
  | some result => exact Division.correct laws ρ checked division
  | none =>
    cases scalar : scalar? sig c with
    | some p => exact Scalar.correct laws ρ checked scalar
    | none => exact True.intro

theorem scalarPlugin_sound : scalarPlugin.Sound := by
  intro sig readings choice hchoice M sorted laws h args c ok ρ typed
  exact scalarHost_correct laws readings ok ρ

end KoreLean.Builtin
