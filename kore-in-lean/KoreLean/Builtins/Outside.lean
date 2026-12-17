import KoreLean.Builtins.Float.Literals
import KoreLean.Validity
import KoreLean.End

/-! t815 under not-valid outside its two decided cases. The validity
    check reads a FLOAT.Float string by syntax alone. The remaining
    hooks with a literal language have no classifier here. -/

namespace KoreLean.Builtin.BinaryFloat
open P1

theorem unsigned_some (t : String) : (unsigned? t).isSome = FloatText.unsigned t := by
  unfold unsigned? FloatText.unsigned
  split <;> simp [*]

theorem signed_some (t : String) : (intToken? t).isSome = FloatText.signed t := by
  unfold intToken? FloatText.signed
  split
  · simp [*]
  · split
    · simp [*]
    · simp only [*]
      cases t.dropPrefix? '+' with
      | none => rfl
      | some digits => cases h : digits.toNat? <;> simp [h]

theorem body_eq (t : String) : FloatText.body? t = (splitSuffix? t).map Prod.fst := by
  unfold FloatText.body? splitSuffix?
  simp only []
  generalize (String.map _ t).splitOn "p" = parts
  match parts with
  | [] => rfl
  | [s] =>
    simp only []
    by_cases f : (s.endsWith 'f' || s.endsWith 'F') = true
    · simp [f]
    · by_cases d : (s.endsWith 'd' || s.endsWith 'D') = true
      · have f' := Bool.or_eq_false_iff.mp (Bool.not_eq_true _ ▸ f)
        simp [d, f'.1, f'.2]
      · have f' := Bool.or_eq_false_iff.mp (Bool.not_eq_true _ ▸ f)
        have d' := Bool.or_eq_false_iff.mp (Bool.not_eq_true _ ▸ d)
        simp [f'.1, f'.2, d'.1, d'.2]
  | [s, fmt] =>
    simp only []
    generalize fmt.splitOn "x" = fs
    match fs with
    | [p,e] =>
      simp only []
      have hp := unsigned_some p
      have he := unsigned_some e
      cases up : unsigned? p <;> cases ue : unsigned? e <;> simp_all
    | [] | [_] | _ :: _ :: _ :: _ => rfl
  | _ :: _ :: _ :: _ => rfl

theorem mantissa_eq (t : String) : FloatText.mantissa? t = (splitExponent? t).map Prod.fst := by
  unfold FloatText.mantissa? splitExponent?
  generalize (String.map _ t).splitOn "e" = parts
  match parts with
  | [] => rfl
  | [s] => rfl
  | [s, e] =>
    simp only []
    have he := signed_some e
    cases ue : intToken? e <;> simp_all
  | _ :: _ :: _ :: _ => rfl

theorem decimal_eq (t : String) : FloatText.decimal t = (decimalParts? t).isSome := by
  unfold FloatText.decimal decimalParts?
  simp only []
  generalize (if (t.startsWith '-' || t.startsWith '+') = true then (t.drop 1).copy else t) = u
  rw [mantissa_eq]
  cases splitExponent? u with
  | none => rfl
  | some pair =>
    obtain ⟨m, e⟩ := pair
    simp only [Option.map_some, bind, Option.bind]
    generalize m.splitOn "." = parts
    match parts with
    | [] => rfl
    | [s] =>
      simp only []
      have hs := unsigned_some s
      cases us : unsigned? s <;> simp_all
    | [a, b] =>
      simp only []
      have hs := unsigned_some (a ++ b)
      cases us : unsigned? (a ++ b) <;> simp_all
    | _ :: _ :: _ :: _ => rfl

/-- The validity check and the literal reader share one syntax. -/
theorem literal_eq (t : String) : FloatText.literal t = !invalidSyntax t := by
  unfold FloatText.literal invalidSyntax
  rw [body_eq]
  cases splitSuffix? t with
  | none => rfl
  | some pair =>
    obtain ⟨body, f⟩ := pair
    simp only [Option.map_some]
    rw [decimal_eq]
    split <;> simp_all

/-- A refusal at FLOAT.Float never meets a string the reader accepts. -/
theorem readable {t : String} {f : Format} {raw : Raw} (ok : lexical t = some (f,raw)) :
    FloatText.literal t = true := by
  rw [literal_eq, validSyntax ok]
  rfl

end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Builtin.Outside

def settled : List String := ["INT.Int", "BOOL.Bool", "BYTES.Bytes", "STRING.String"]

/-- A domain value whose membership in its sort's literal language is
    not decided by t405, by the validity check or by the float reader. -/
def unclassified (sig : Signature) : Pat → Bool
  | .dv (.app n []) t =>
    match sig.sorts[n]? with
    | none => false
    | some d =>
      match hookName? d.attrs with
      | none => hookForm d.attrs || (d.hooked && !P1.hasDomainValues d)
      | some "FLOAT.Float" => P1.FloatText.literal t && (BinaryFloat.lexical t).isNone
      | some hook => !settled.contains hook
  | .dv _ _ => true
  | _ => false

def ticket : End := .unsupported "unsupported:hook-lit"

def unread (x : Request) : Bool :=
  selected x.readings Point.outside == some "not-valid" &&
    (P1.written x).any fun p => !p.every fun q => !unclassified x.signature q

end KoreLean.Builtin.Outside
