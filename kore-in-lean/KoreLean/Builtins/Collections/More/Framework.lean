import KoreLean.Builtins.Collections
import KoreLean.Builtins.RangeMap.Ranges

/-! Collection-valued operations. The algebra used to decode an
    input is also used to encode an output of that same collection sort.
    Cross-sort operations check each sort's actual constructor roles. -/

namespace KoreLean.Builtin.Collections.More

structure Library (sig : Signature) (M : Model) (k : Kind) (r : Roles)
    extends Algebra M k r where
  known : Known sig k r

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}
  {k : Kind} {r : Roles}

def withRole (u : Runtime) (k : Kind) (s : KSort) (use : Roles → Result) : Result :=
  match roles? u.sig k s with
  | none => .unknown
  | some r => use r

theorem withRole_correct (b : Basis u choice M ρ c) {s : KSort} {use : Roles → Result}
    (step : ∀ r : Roles, r.sort = s → ∀ _ : Library u.sig M k r, CorrectResult M ρ c (use r)) :
    CorrectResult M ρ c (withRole u k s use) := by
  unfold withRole
  cases role : roles? u.sig k s with
  | none => exact True.intro
  | some r =>
    obtain ⟨known, sort⟩ := roles_sound role
    obtain ⟨g⟩ := b.laws.ops role
    exact step r sort ⟨g.toAlgebra,known⟩

def input (u : Runtime) (k : Kind) (r : Roles) (p : Pat) (use : Rows Pat → Result) : Result :=
  match read k r u.accept p with
  | none => .unknown
  | some xs => if status k u.cmp xs = some true then use xs else .unknown

theorem input_correct (b : Basis u choice M ρ c) (g : Library u.sig M k r)
    {p : Pat} {use : Rows Pat → Result}
    (step : ∀ xs, Ready k (fun q => u.accept q = true) xs →
      Usable M k (liftRows b.atoms.value xs) →
      Value M ρ p (g.pack (liftRows b.atoms.value xs)) →
      CorrectResult M ρ c (use xs)) :
    CorrectResult M ρ c (input u k r p use) := by
  unfold input
  cases rows : read k r u.accept p with
  | none => exact True.intro
  | some xs =>
    simp only
    split
    next ok =>
      obtain ⟨good, value⟩ := read_sound g.toAlgebra b.atoms rows
      have valid := (status_sound b.atoms good ok).mp rfl
      exact step xs good ⟨b.atoms.ready good,valid⟩
        (fun z => (value z).trans (and_iff_right valid))
    next => exact True.intro

/-- Recheck a computed presentation before exposing its constructors.
    Duplicate output keys or inconclusive comparisons reject the computation.
    Neither case gives evidence of an empty operation. -/
def emit (u : Runtime) (k : Kind) (r : Roles) (xs : Rows Pat) : Result :=
  if xs.all (fun p => decide (u.accept p.1 = true ∧ u.accept p.2 = true ∧
      (k ≠ .map → p.1 = p.2))) = true ∧ status k u.cmp xs = some true then
    .value (write k r xs)
  else .unknown

theorem emit_correct (b : Basis u choice M ρ c) (g : Library u.sig M k r)
    {xs : Rows Pat}
    (law : Usable M k (liftRows b.atoms.value xs) → ∀ z,
      M.denotes ρ (.app c.op.head c.args) z ↔ g.pack (liftRows b.atoms.value xs) = z) :
    CorrectResult M ρ c (emit u k r xs) := by
  unfold emit
  split
  next ok =>
    have ready : Ready k (fun q => u.accept q = true) xs :=
      fun p hp => of_decide_eq_true (List.all_eq_true.mp ok.1 p hp)
    have valid := (status_sound b.atoms ready ok.2).mp rfl
    have output := law ⟨b.atoms.ready ready,valid⟩
    intro z
    exact (output z).trans ((write_sound g.toAlgebra b.atoms ready z).trans
      (and_iff_right valid)).symm
  next => exact True.intro

structure Entry (T : Signature → Choice → Theory) where
  key : String
  run : Runtime → Call → Result
  sound : ∀ {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call},
    Basis u choice M ρ c → T u.sig choice M → c.key = key →
    CorrectResult M ρ c (run u c)

variable {T : Signature → Choice → Theory}

def dispatch (entries : List (Entry T)) (u : Runtime) (c : Call) : Result :=
  match entries.find? (fun e => c.key == e.key) with
  | none => .unknown
  | some e => e.run u c

theorem dispatch_correct (b : Basis u choice M ρ c) (laws : T u.sig choice M)
    (entries : List (Entry T)) : CorrectResult M ρ c (dispatch entries u c) := by
  unfold dispatch
  cases found : entries.find? (fun e => c.key == e.key) with
  | none => exact True.intro
  | some e =>
    have matched := List.find?_some found
    exact e.sound b laws (eq_of_beq matched)

end KoreLean.Builtin.Collections.More
