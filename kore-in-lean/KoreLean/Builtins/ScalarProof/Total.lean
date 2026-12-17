import KoreLean.Builtins.ScalarProof.Tokens

namespace KoreLean.Builtin.Scalar

private theorem predicate (z v : Bool) {p : Prop} (ev : v = true ↔ p) :
    (z = true ↔ p) ↔ z = v := by
  rw [← ev]
  cases z <;> cases v <;> decide

private theorem or_graph : ∀ x y z : Bool,
    (z = true ↔ x = true ∨ y = true) ↔ z = (x || y) := by decide

private theorem implies_graph : ∀ x y z : Bool,
    (z = true ↔ (x = true → y = true)) ↔ z = (!x || y) := by decide

variable {M : Model} {sig : Signature} {c : Call} {key out answer : String}

theorem int_correct (laws : ScalarLaws sig M) (ρ : Valuation M)
    {i j : Int} (inp : Inputs sig c integers i j)
    (hk : c.key = key) (ho : domainName? sig c.op.result = some out)
    (ok : intBinary? key out i j = some answer) :
    CorrectResult M ρ c (.value (.dv c.op.result answer)) := by
  have arithmetic := laws.arithmetic
  have predicates := laws.comparisons
  simp only [intArithmetic, List.forall_mem_cons] at arithmetic
  simp only [intPredicates, List.forall_mem_cons] at predicates
  obtain ⟨add, sub, mul, _⟩ := arithmetic
  obtain ⟨eq, ne, lt, le, gt, ge, _⟩ := predicates
  unfold intBinary? at ok
  split at ok <;> first | contradiction | rw [← Option.some.inj ok]
  · exact inp.total ρ add laws.ints laws.ints ho hk (.printInt (i + j)) (fun _ => Iff.rfl)
  · exact inp.total ρ sub laws.ints laws.ints ho hk (.printInt (i - j)) (fun _ => Iff.rfl)
  · exact inp.total ρ mul laws.ints laws.ints ho hk (.printInt (i * j)) (fun _ => Iff.rfl)
  · exact inp.total ρ eq laws.ints laws.bools ho hk (.printBool (i == j))
      (fun z => predicate z (i == j) beq_iff_eq)
  · exact inp.total ρ ne laws.ints laws.bools ho hk (.printBool (i != j))
      (fun z => predicate z (i != j) bne_iff_ne)
  · exact inp.total ρ lt laws.ints laws.bools ho hk (.printBool (decide (i < j)))
      (fun z => predicate z (decide (i < j)) decide_eq_true_iff)
  · exact inp.total ρ le laws.ints laws.bools ho hk (.printBool (decide (i ≤ j)))
      (fun z => predicate z (decide (i ≤ j)) decide_eq_true_iff)
  · exact inp.total ρ gt laws.ints laws.bools ho hk (.printBool (decide (i > j)))
      (fun z => predicate z (decide (i > j)) decide_eq_true_iff)
  · exact inp.total ρ ge laws.ints laws.bools ho hk (.printBool (decide (i ≥ j)))
      (fun z => predicate z (decide (i ≥ j)) decide_eq_true_iff)

theorem bool_correct (laws : ScalarLaws sig M) (ρ : Valuation M)
    {i j : Bool} (inp : Inputs sig c booleans i j)
    (hk : c.key = key) (ho : domainName? sig c.op.result = some booleans.hook)
    (ok : boolBinary? key i j = some answer) :
    CorrectResult M ρ c (.value (.dv c.op.result answer)) := by
  have logical := laws.logical
  simp only [boolOperations, List.forall_mem_cons] at logical
  obtain ⟨both, either, xorOp, ne, eq, imp, _⟩ := logical
  unfold boolBinary? at ok
  split at ok <;> first | contradiction | rw [← Option.some.inj ok]
  · exact inp.total ρ both laws.bools laws.bools ho hk (.printBool (i && j)) (fun _ => Iff.rfl)
  · exact inp.total ρ either laws.bools laws.bools ho hk (.printBool (i || j)) (or_graph i j)
  · exact inp.total ρ xorOp laws.bools laws.bools ho hk (.printBool (i != j))
      (fun z => predicate z (i != j) bne_iff_ne)
  · exact inp.total ρ ne laws.bools laws.bools ho hk (.printBool (i != j))
      (fun z => predicate z (i != j) bne_iff_ne)
  · exact inp.total ρ eq laws.bools laws.bools ho hk (.printBool (i == j))
      (fun z => predicate z (i == j) beq_iff_eq)
  · exact inp.total ρ imp laws.bools laws.bools ho hk (.printBool (!i || j)) (implies_graph i j)

theorem text_correct (laws : ScalarLaws sig M) (ρ : Valuation M)
    {x y : String} (inp : Inputs sig c strings x y)
    (hk : c.key = key) (ho : domainName? sig c.op.result = some out)
    (ok : textBinary? key out x y = some answer) :
    CorrectResult M ρ c (.value (.dv c.op.result answer)) := by
  unfold textBinary? at ok
  split at ok <;> first | contradiction | rw [← Option.some.inj ok]
  · exact inp.total ρ laws.concat laws.texts laws.texts ho hk (.text (x ++ y)) (fun _ => Iff.rfl)
  · exact inp.total ρ laws.textEq laws.texts laws.bools ho hk (.printBool (x == y))
      (fun z => predicate z (x == y) beq_iff_eq)

end KoreLean.Builtin.Scalar
