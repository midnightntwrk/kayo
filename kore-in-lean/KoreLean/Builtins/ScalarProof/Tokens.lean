import KoreLean.Builtins
import KoreLean.Builtins.ScalarProof.Call
import KoreLean.Semantics.Applications
import KoreLean.Proofs.SortIdentity

namespace KoreLean.Builtin.Scalar

/-- A particular token is unambiguous in the domain's literal relation.
    Other spellings may still denote the same value. -/
structure Spells (d : Domain) (t : String) (x : d.Carrier) : Prop where
  valid : d.literal t x
  unique : ∀ y, d.literal t y → y = x

namespace Spells

theorem int {t : String} {x : Int} (ok : intToken? t = some x) :
    Spells integers t x :=
  ⟨ok, fun _ h => Option.some.inj (Eq.trans (Eq.symm h) ok)⟩

theorem printInt (x : Int) : Spells integers (toString x) x :=
  int (intToken?_repr x)

private theorem read_print_bool (x : Bool) : bool? (toString x) = some x := by
  cases x <;> rfl

theorem printBool (x : Bool) : Spells booleans (toString x) x := by
  refine ⟨rfl, ?_⟩
  intro y h
  change toString x = toString (y : Bool) at h
  have eq := read_print_bool x
  rw [h] at eq
  exact Option.some.inj ((read_print_bool y).symm.trans eq)

theorem bool {t : String} {x : Bool} (ok : bool? t = some x) :
    Spells booleans t x := by
  unfold bool? at ok
  split at ok
  · rw [← Option.some.inj ok]
    first | exact printBool true | (rw [‹t = "true"›]; exact printBool true)
  · rw [← Option.some.inj ok]
    first | exact printBool false | (rw [‹t = "false"›]; exact printBool false)
  · contradiction

theorem text (x : String) : Spells strings x x :=
  ⟨rfl, fun _ h => Eq.symm h⟩

variable {d : Domain} {t : String} {x : d.Carrier} {M : Model} {s : KSort}

theorem denotes (spell : Spells d t x) (r : Representation d M s)
    (ρ : Valuation M) (z : M.Val) :
    M.denotes ρ (.dv s t) z ↔ r.encode x = z := by
  rw [Model.denotes, Model.denote, KSort.subst_id]
  exact r.literal_iff spell.valid spell.unique z

end Spells

variable {sig : Signature} {c : Call} {M : Model} {d e : Domain}
  {x y : d.Carrier}

/-- Two concrete operand tokens may have different object sorts even
    when both are representations of the same logical domain. -/
structure Inputs (sig : Signature) (c : Call) (d : Domain) (x y : d.Carrier) : Prop where
  checked : CheckedCall sig c
  tokens : ∃ s t a b, c.args = [.dv s a, .dv t b] ∧
    domainName? sig s = some d.hook ∧ domainName? sig t = some d.hook ∧
    Spells d a x ∧ Spells d b y

theorem Inputs.of_tokens {s t : KSort} {a b : String} (checked : CheckedCall sig c)
    (left : domainName? sig s = some d.hook) (right : domainName? sig t = some d.hook)
    (hx : Spells d a x) (hy : Spells d b y) (args : c.args = [.dv s a, .dv t b]) :
    Inputs sig c d x y := ⟨checked, s, t, a, b, args, left, right, hx, hy⟩

theorem Inputs.realize (inp : Inputs sig c d x y) {spec : BinarySpec d d e}
    (law : spec.Law sig M) (di : Interprets d sig M) (ei : Interprets e sig M)
    (out : domainName? sig c.op.result = some e.hook) (key : c.key = spec.key) :
    ∃ (s t : KSort) (ra : Representation d M s) (rb : Representation d M t)
        (rc : Representation e M c.op.result),
      spec.Realized M c.op.head ra rb rc ∧
      ∀ ρ : Valuation M, SameRegion (M.denotes ρ (.app c.op.head c.args))
        (M.rel c.op.head [ra.encode x, rb.encode y]) := by
  obtain ⟨s, t, a, b, args, left, right, hx, hy⟩ := inp.tokens
  obtain ⟨types, hs, ht⟩ := inp.checked.binary args
  obtain ⟨ra⟩ := di s hs left
  obtain ⟨rb⟩ := di t ht right
  obtain ⟨rc⟩ := ei c.op.result inp.checked.output out
  obtain ⟨decl, present, attr⟩ := inp.checked.symbol
  rw [key] at attr
  refine ⟨s, t, ra, rb, rc, law decl _ present attr s t types left right out ra rb rc, ?_⟩
  intro ρ z
  rw [args, Model.denotes, Model.app_binary, Head.subst_id]
  constructor
  · rintro ⟨u, v, hu, hv, rel⟩
    rw [← (hx.denotes ra ρ u).mp hu, ← (hy.denotes rb ρ v).mp hv] at rel
    exact rel
  · exact fun rel => ⟨_, _, (hx.denotes ra ρ _).mpr rfl, (hy.denotes rb ρ _).mpr rfl, rel⟩

theorem Inputs.total (inp : Inputs sig c d x y) (ρ : Valuation M) {spec : BinarySpec d d e}
    (law : spec.Law sig M) (di : Interprets d sig M) (ei : Interprets e sig M)
    (out : domainName? sig c.op.result = some e.hook) (key : c.key = spec.key)
    {t : String} {v : e.Carrier} (spell : Spells e t v)
    (graph : ∀ w, spec.graph x y w ↔ w = v) :
    CorrectResult M ρ c (.value (.dv c.op.result t)) := by
  obtain ⟨s, u, ra, rb, rc, graphLaw, app⟩ := inp.realize law di ei out key
  intro z
  exact (app ρ z).trans ((BinarySpec.value_iff (spec := spec) (x := x) (y := y)
    graphLaw graph z).trans (spell.denotes rc ρ z).symm)

end KoreLean.Builtin.Scalar
