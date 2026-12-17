import KoreLean.Builtins.Collections.Readers
import KoreLean.Builtins.RangeMap.Intervals

/-! K writes each subsort sentence with one sort parameter for the sort of
    the equation. The scalar reader of the collections takes the sentence
    only without parameters, so RANGEMAP reads its keys, bounds and values
    here, at the sentence K writes. -/

namespace KoreLean.Builtin.RangeMap

open Collections (item IsItem Reader evidence)
open CheckedCall

variable {M : Model} {ρ : Valuation M} {sig : Signature} {d : Domain}

def subsorted (sig : Signature) (s : KSort) : Bool :=
  writtenCast sig s item && s.ground && sig.axioms.any fun f =>
    decide (Pat.app ⟨"subsort", [s, item]⟩ [] ∈ f.conventions)

theorem subsorted_below {s : KSort} (valid : sig.sortOK [] item = true)
    (edge : subsorted sig s = true) : Below sig s item := by
  obtain ⟨front, any⟩ := Bool.and_eq_true_iff.mp edge
  obtain ⟨f, mem, yes⟩ := List.any_eq_true.mp any
  exact .edge ⟨f, mem, s, item, of_decide_eq_true yes, fun _ => item, fun _ _ => valid,
    (KSort.subst_ground _ s (Bool.and_eq_true_iff.mp front).2).symm,
    (KSort.subst_ground _ item (sig.sortOK_ground _ valid)).symm⟩

theorem subsorted_cast {s : KSort} (edge : subsorted sig s = true) :
    writtenCast sig s item = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edge).1).1

/-- With two symbols marked as the sort injection, no sentence says which
    one carries the hook's keys into KItem. -/
def oneInjection (sig : Signature) : Bool :=
  (sig.declarations.filter fun d => bare d.attrs "sortInjection").length == 1

abbrev Origin (sig : Signature) (d : Domain) (s : KSort) : Prop :=
  domainName? sig s = some d.hook ∧ sig.sortOK [] s = true ∧ sig.sortOK [] item = true ∧
    sig.profile? (injection s item).head = some ([s], item) ∧ subsorted sig s = true

theorem Origin.below {s : KSort} (o : Origin sig d s) : Below sig s item :=
  subsorted_below o.2.2.1 o.2.2.2.2

def scalar? (codec : Literal.Codec d) (sig : Signature) : Pat → Option (KSort × d.Carrier)
  | .app h [.dv s t] =>
    if h = (injection s item).head ∧ Origin sig d s then
      (codec.read t).map (fun v => (s, v))
    else none
  | _ => none

theorem scalar_shape {codec : Literal.Codec d} {p : Pat} {s : KSort} {v : d.Carrier}
    (ok : scalar? codec sig p = some (s,v)) :
    Origin sig d s ∧ ∃ t, p = .app (injection s item).head [.dv s t] ∧ Scalar.Spells d t v := by
  unfold scalar? at ok
  split at ok
  next h u t =>
    split at ok
    next test =>
      obtain ⟨head, src⟩ := test
      obtain ⟨w, hw, pair⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      exact ⟨src, t, by rw [head], codec.parsed t _ hw⟩
    next => contradiction
  next => contradiction

theorem scalar_graph {codec : Literal.Codec d} {p : Pat} {s : KSort} {v : d.Carrier}
    (ok : scalar? codec sig p = some (s,v)) (r : Representation d M s)
    (ρ : Valuation M) (z : M.Val) :
    M.denotes ρ p z ↔ M.rel (injection s item).head [r.encode v] z := by
  obtain ⟨_, t, rfl, spell⟩ := scalar_shape ok
  rw [Model.denotes, Model.app_unary, Head.subst_id]
  constructor
  · rintro ⟨x, hx, rel⟩
    rw [← (spell.denotes r ρ x).mp hx] at rel
    exact rel
  · exact fun rel => ⟨_, (spell.denotes r ρ _).mpr rfl, rel⟩

theorem scalar_value {codec : Literal.Codec d} {p : Pat} {s : KSort} {v : d.Carrier}
    (interp : Interprets d sig M) (laws : M.InjectionLaws sig) (sorted : M.Sorted sig)
    (ok : scalar? codec sig p = some (s,v)) (ρ : Valuation M) : ∃ x, IsItem ρ p x := by
  have below := Origin.below (scalar_shape ok).1
  obtain ⟨domain, hs, hi, profile, edge⟩ := (scalar_shape ok).1
  obtain ⟨r⟩ := interp s hs domain
  have arg := Collections.source_arg r v
  obtain ⟨x, rel, unique⟩ :=
    M.functional_unique (laws.written _ _ below (subsorted_cast edge)) arg
  have grounds : (injection s item).head.sorts.all (sig.sortOK []) = true :=
    Bool.and_eq_true_iff.mpr ⟨hs, Bool.and_eq_true_iff.mpr ⟨hi, rfl⟩⟩
  refine ⟨x, sorted.symbols _ _ _ profile grounds _ arg _ rel, ?_⟩
  intro z
  rw [scalar_graph ok r]
  exact ⟨fun h => (unique z h).symm, fun h => h ▸ rel⟩

theorem scalar_equal {codec : Literal.Codec d} {p q : Pat} {s : KSort} {v w : d.Carrier}
    (interp : Interprets d sig M) (laws : M.InjectionLaws sig)
    (evidence : v = w ∨ uniqueInjection sig = true)
    (hp : scalar? codec sig p = some (s,v)) (hq : scalar? codec sig q = some (s,w))
    {x y : M.Val} (hx : IsItem ρ p x) (hy : IsItem ρ q y) : v = w ↔ x = y := by
  have origin := (scalar_shape hp).1
  obtain ⟨r⟩ := interp s origin.2.1 origin.1
  have px := (scalar_graph hp r ρ x).mp ((hx.2 x).mpr rfl)
  have qy := (scalar_graph hq r ρ y).mp ((hy.2 y).mpr rfl)
  constructor
  · intro eqValue
    subst w
    exact (laws.written _ _ (Origin.below origin) (subsorted_cast origin.2.2.2.2)).2 _
      (Collections.source_arg r v) x y px qy
  · intro eqValue
    subst y
    rcases evidence with same | unique
    · exact same
    have eq := laws.mono _ _ (Origin.below origin) unique _ _ (Collections.source_arg r v)
      (Collections.source_arg r w) x px qy
    exact r.injective _ _ (List.cons.inj eq).1

/-- t806. An element of KItem that no Int sort below KItem carries there. -/
def Alien (sig : Signature) (M : Model) (x : M.Val) : Prop :=
  ∀ s, domainName? sig s = some integers.hook → Below sig s item →
    ∀ y, M.carrier s y → ¬ M.rel (injection s item).head [y] x

/-- Every written subsort sentence ends at KItem, so no sort lies below two
    hooked sorts. -/
def flat (sig : Signature) : Bool :=
  sig.axioms.all fun f => f.conventions.all fun
    | .app ⟨"subsort", [_, t]⟩ [] => t == item
    | _ => true

theorem flat_below (level : flat sig = true) {a b : KSort} (below : Below sig a b) :
    b = item := by
  induction below with
  | edge e =>
    obtain ⟨f, mem, s, t, attr, σ, _, _, eb⟩ := e
    have test := List.all_eq_true.mp (List.all_eq_true.mp level f mem) _ attr
    have top : t = item := by simpa using test
    rw [eb, top]
    rfl
  | trans _ _ _ ih => exact ih

def outsider (codec : Literal.Codec d) (sig : Signature) (p : Pat) : Bool :=
  match scalar? codec sig p with
  | some (s, _) =>
    uniqueInjection sig && flat sig && decide (s ≠ item ∧ domainName? sig item ≠ some integers.hook)
  | none => false

theorem outsider_alien {codec : Literal.Codec d} {p : Pat} (other : d.hook ≠ integers.hook)
    (interp : Interprets d sig M) (laws : M.InjectionLaws sig) (sorted : M.Sorted sig)
    (ok : outsider codec sig p = true) (ρ : Valuation M) :
    ∃ x, IsItem ρ p x ∧ Alien sig M x := by
  unfold outsider at ok
  split at ok
  next s v read =>
    obtain ⟨checks, tests⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨unique, level⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨strict, top⟩ := of_decide_eq_true tests
    have origin := (scalar_shape read).1
    obtain ⟨r⟩ := interp s origin.2.1 origin.1
    obtain ⟨x, hx⟩ := scalar_value interp laws sorted read ρ
    have px := (scalar_graph read r ρ x).mp ((hx.2 x).mpr rfl)
    refine ⟨x, hx, ?_⟩
    intro t hook below y hy rel
    have ts : t ≠ item := fun eq => top (eq ▸ hook)
    obtain ⟨w, _, wt, ws, _⟩ := laws.overlap t s item below (Origin.below origin) unique y (r.encode v) x
      hy ((r.carrier _).mpr ⟨v, rfl⟩) (Or.inr ⟨ts, rel⟩) (Or.inr ⟨strict, px⟩)
    rcases wt with first | first
    · rcases ws with second | second
      · have same : t = s := first.symm.trans second
        subst same
        exact other (Option.some.inj (origin.1.symm.trans hook))
      · exact strict (flat_below level second)
    · exact ts (flat_below level first)
  next => contradiction

def spell (codec : Literal.Codec d) (s : KSort) (v : d.Carrier) : Pat :=
  .app (injection s item).head [.dv s (codec.write v)]

theorem spell_value (codec : Literal.Codec d) {s : KSort} (laws : M.InjectionLaws sig)
    (sorted : M.Sorted sig) (origin : Origin sig d s) (r : Representation d M s)
    (v : d.Carrier) (ρ : Valuation M) :
    ∃ x, IsItem ρ (spell codec s v) x ∧ M.rel (injection s item).head [r.encode v] x := by
  have below := Origin.below origin
  obtain ⟨domain, hs, hi, profile, edge⟩ := origin
  have arg := Collections.source_arg r v
  obtain ⟨x, rel, unique⟩ :=
    M.functional_unique (laws.written _ _ below (subsorted_cast edge)) arg
  have grounds : (injection s item).head.sorts.all (sig.sortOK []) = true :=
    Bool.and_eq_true_iff.mpr ⟨hs, Bool.and_eq_true_iff.mpr ⟨hi, rfl⟩⟩
  refine ⟨x, ⟨sorted.symbols _ _ _ profile grounds _ arg _ rel, ?_⟩, rel⟩
  intro z
  rw [spell, Model.denotes, Model.app_unary, Head.subst_id]
  constructor
  · rintro ⟨w, hw, hz⟩
    rw [← ((codec.written v).denotes r ρ w).mp hw] at hz
    exact (unique z hz).symm
  · intro eq
    subst z
    exact ⟨_, ((codec.written v).denotes r ρ _).mpr rfl, rel⟩

def compareScalar [DecidableEq d.Carrier] (codec : Literal.Codec d) (sig : Signature)
    (p q : Pat) : Option Bool := do
  let (s, v) ← scalar? codec sig p
  let (t, w) ← scalar? codec sig q
  guard (s = t)
  guard (v = w ∨ uniqueInjection sig = true)
  return decide (v = w)

def scalars [DecidableEq d.Carrier] (codec : Literal.Codec d) : Reader where
  accept := fun sig _ p => (scalar? codec sig p).isSome
  compare := fun sig _ => compareScalar codec sig
  spec := fun sig _ M => Interprets d sig M ∧ M.InjectionLaws sig

theorem scalars_sound [DecidableEq d.Carrier] (codec : Literal.Codec d) :
    (scalars codec).Sound := by
  intro sig rs choice extendsR M sorted spec ρ typed
  change Interprets d sig M ∧ M.InjectionLaws sig at spec
  apply evidence
  · intro p hp
    change (scalar? codec sig p).isSome = true at hp
    obtain ⟨⟨s,v⟩, ok⟩ := Option.isSome_iff_exists.mp hp
    exact scalar_value spec.1 spec.2 sorted ok ρ
  · intro p q b result x y hx hy
    change compareScalar codec sig p q = some b at result
    unfold compareScalar at result
    obtain ⟨⟨s,v⟩, hp, rest⟩ := bind_some result
    obtain ⟨⟨t,w⟩, hq, rest⟩ := bind_some rest
    obtain ⟨same, rest⟩ := guard_some rest
    obtain ⟨evidence, answer⟩ := guard_some rest
    change s = t at same
    subst t
    have eq : decide (v = w) = b := Option.some.inj answer
    rw [← eq, decide_eq_true_eq]
    exact scalar_equal spec.1 spec.2 evidence hp hq hx hy

/-- The values a range map of this host holds: element variables of KItem
    and the literals of Int, Bool and String under their subsort sentences. -/
def reader : Reader :=
  Reader.variables.combine ((scalars Bytes.intCodec).combine
    ((scalars Reader.boolCodec).combine (scalars Reader.stringCodec)))

theorem reader_sound : reader.Sound :=
  Reader.combine_sound Reader.variables_sound (Reader.combine_sound (scalars_sound Bytes.intCodec)
    (Reader.combine_sound (scalars_sound Reader.boolCodec) (scalars_sound Reader.stringCodec)))

end KoreLean.Builtin.RangeMap
