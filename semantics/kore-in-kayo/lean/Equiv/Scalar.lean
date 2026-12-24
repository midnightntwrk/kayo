import Spec.BuiltinsInt
import KoreLean.Builtins

open KayoSpec KoreLean KoreLean.Builtin

namespace KoreEquiv

theorem bool_literal_eq (t : String) : __kayo_fn_bool_literal t = Scalar.bool? t := by
  unfold __kayo_fn_bool_literal Scalar.bool?
  repeat' split
  all_goals simp_all

theorem bool_text_eq (b : Bool) : __kayo_fn_bool_text b = toString b := by
  cases b <;> rfl

theorem int_compare_agrees (key : String) (a b : Int) :
    (__kayo_fn_int_compare key a b).map __kayo_fn_bool_text =
      Scalar.intBinary? key "BOOL.Bool" a b := by
  unfold __kayo_fn_int_compare Scalar.intBinary?
  repeat' split
  all_goals simp_all [bool_text_eq]

theorem bool_binary_agrees (key : String) (a b : Bool)
    (h₁ : key ≠ "BOOL.andThen") (h₂ : key ≠ "BOOL.orElse") :
    (__kayo_fn_bool_binary key a b).map __kayo_fn_bool_text = Scalar.boolBinary? key a b := by
  unfold Scalar.boolBinary?
  split
  case h_7 n₁ n₂ n₃ n₄ n₅ n₆ =>
    have e (lit : String) (ne : key ≠ lit) : (key == lit) = false := by simpa using ne
    simp only [__kayo_fn_bool_binary, e _ h₁, e _ h₂, e _ n₁, e _ n₂, e _ n₃, e _ n₄, e _ n₅,
      e _ n₆, Bool.false_eq_true, ↓reduceIte]
    rfl
  all_goals cases a <;> cases b <;> rfl

theorem int_add (a b : Int) :
    __kayo_fn_int_binary "INT.add" a b = .ok (some (.Value (a + b))) := rfl

theorem int_sub (a b : Int) :
    __kayo_fn_int_binary "INT.sub" a b = .ok (some (.Value (a - b))) := rfl

theorem int_mul (a b : Int) :
    __kayo_fn_int_binary "INT.mul" a b = .ok (some (.Value (a * b))) := rfl

theorem int_binary_agrees {key t : String} {a b : Int}
    (h : Scalar.intBinary? key "INT.Int" a b = some t) :
    ∃ n, __kayo_fn_int_binary key a b = .ok (some (.Value n)) ∧ t = toString n := by
  unfold Scalar.intBinary? at h
  split at h
  case h_1 => cases h; exact ⟨_, int_add a b, rfl⟩
  case h_2 => cases h; exact ⟨_, int_sub a b, rfl⟩
  case h_3 => cases h; exact ⟨_, int_mul a b, rfl⟩
  all_goals first | (rename_i e; exact absurd e (by decide)) | cases h

/-- The text is the decoded literal that `kore-in-lean` holds in `Pat.dv`. -/
inductive RelVal : HVal → String → String → Prop where
  | int {n : Int} {t : String} : intToken? t = some n → RelVal (.I n) "INT.Int" t
  | bool {b : Bool} {t : String} : Scalar.bool? t = some b → RelVal (.B b) "BOOL.Bool" t

theorem relVal_int {n : Int} {t : String} : RelVal (.I n) "INT.Int" t ↔ intToken? t = some n :=
  ⟨fun h => by cases h; assumption, .int⟩

theorem relVal_bool {b : Bool} {t : String} :
    RelVal (.B b) "BOOL.Bool" t ↔ Scalar.bool? t = some b :=
  ⟨fun h => by cases h; assumption, .bool⟩

theorem relVal_int_text (n : Int) : RelVal (.I n) "INT.Int" (toString n) :=
  .int (intToken?_repr n)

theorem relVal_bool_text (b : Bool) : RelVal (.B b) "BOOL.Bool" (__kayo_fn_bool_text b) :=
  .bool (by cases b <;> rfl)

theorem scalar_int_arith {key x y t : String} {i j : Int}
    (hx : RelVal (.I i) "INT.Int" x) (hy : RelVal (.I j) "INT.Int" y)
    (h : Scalar.binary? key "INT.Int" "INT.Int" "INT.Int" x y = some t) :
    ∃ n, __kayo_fn_int_binary key i j = .ok (some (.Value n)) ∧ RelVal (.I n) "INT.Int" t := by
  have h' : Scalar.intBinary? key "INT.Int" i j = some t := by
    simpa [Scalar.binary?, guard, relVal_int.mp hx, relVal_int.mp hy] using h
  obtain ⟨n, hn, rfl⟩ := int_binary_agrees h'
  exact ⟨n, hn, relVal_int_text n⟩

theorem scalar_int_compare {key x y : String} {i j : Int}
    (hx : RelVal (.I i) "INT.Int" x) (hy : RelVal (.I j) "INT.Int" y) :
    Scalar.binary? key "INT.Int" "INT.Int" "BOOL.Bool" x y =
      (__kayo_fn_int_compare key i j).map __kayo_fn_bool_text := by
  rw [int_compare_agrees]
  simp [Scalar.binary?, guard, relVal_int.mp hx, relVal_int.mp hy]

theorem scalar_bool_binary {key x y : String} {i j : Bool}
    (h₁ : key ≠ "BOOL.andThen") (h₂ : key ≠ "BOOL.orElse")
    (hx : RelVal (.B i) "BOOL.Bool" x) (hy : RelVal (.B j) "BOOL.Bool" y) :
    Scalar.binary? key "BOOL.Bool" "BOOL.Bool" "BOOL.Bool" x y =
      (__kayo_fn_bool_binary key i j).map __kayo_fn_bool_text := by
  rw [bool_binary_agrees key i j h₁ h₂]
  simp [Scalar.binary?, guard, relVal_bool.mp hx, relVal_bool.mp hy]

/-- `Builtin.Scalar` covers `INT.add`, `INT.sub` and `INT.mul` only.
    `kore-in-lean` evaluates the other integer keys in `Builtin.Arithmetic`,
    so `scalar_int_arith` has no converse. -/
theorem int_min_outside_scalar :
    __kayo_fn_int_binary "INT.min" 1 2 = .ok (some (.Value 1)) ∧
      Scalar.intBinary? "INT.min" "INT.Int" 1 2 = none :=
  ⟨rfl, rfl⟩

/-- `Builtin.Scalar` has no `BOOL.andThen` or `BOOL.orElse`,
    so `bool_binary_agrees` fails without its two hypotheses. -/
theorem bool_andThen_outside_scalar :
    __kayo_fn_bool_binary "BOOL.andThen" true true = some true ∧
      __kayo_fn_bool_binary "BOOL.orElse" false true = some true ∧
      Scalar.boolBinary? "BOOL.andThen" true true = none ∧
      Scalar.boolBinary? "BOOL.orElse" false true = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- info: 'KoreEquiv.scalar_int_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scalar_int_arith

/-- info: 'KoreEquiv.scalar_int_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scalar_int_compare

/-- info: 'KoreEquiv.scalar_bool_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scalar_bool_binary

end KoreEquiv
