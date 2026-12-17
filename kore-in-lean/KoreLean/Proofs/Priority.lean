import KoreLean.Priority
import KoreLean.Registry.Correct

namespace KoreLean.Priority

def Refines (q t : Consult) : Prop := ∀ p v, q p = some v → t p = some v

theorem of_extends {c : Choice} {rs : Readings} (h : ExtendsReadings c rs) :
    Refines (selected rs) (total c) := by
  intro p v hv
  exact congrArg some (h p.key v (Registry.lookup_mem hv))

variable {q t : Consult} {n : Int}

theorem Refines.ask_same (h : Refines q t) {p : Point} {f g : String → Option Int}
    (next : ∀ v, f v = some n → g v = some n)
    (ok : ask q p f = some n) : ask t p g = some n := by
  obtain ⟨v, hv, found⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨v, h p v hv, next v found⟩

theorem Refines.choose_same (h : Refines q t) (family : Family) (ow : Bool)
    (xs : List Int) (ok : choose q family ow xs = some n) :
    choose t family ow xs = some n := by
  cases xs with
  | nil => exact ok
  | cons a rest =>
    cases rest with
    | nil =>
      by_cases conflict : (ow && a != 200) = true
      · simp only [choose, conflict, ite_true] at ok ⊢
        exact h.ask_same (fun _ h => h) ok
      · simp only [choose, ite_eq_right conflict] at ok ⊢
        exact ok
    | cons b bs =>
      by_cases neg : (a :: b :: bs).any (· < 0) = true
      · simp only [choose, neg, ite_true] at ok
        contradiction
      · simp only [choose, ite_eq_right neg] at ok ⊢
        exact h.ask_same (fun _ h => h) ok

theorem Refines.resolve_same (h : Refines q t) (family : Family) (a : Attrs)
    (ok : resolve q family a = some n) : resolve t family a = some n := by
  cases parsed : (marks a).mapM (mark digits) with
  | some ns =>
    simp only [resolve, parsed] at ok ⊢
    exact h.choose_same _ _ _ ok
  | none =>
    simp only [resolve, parsed] at ok ⊢
    refine h.ask_same ?_ ok
    intro v
    by_cases unread : v = "unread-is-50"
    · simp only [ite_eq_left unread]
      exact h.choose_same _ _ _
    simp only [ite_eq_right unread]
    split
    · cases (marks a).mapM (mark signed) with
      | none => exact fun impossible => impossible
      | some ns =>
        dsimp only
        split
        · exact fun impossible => impossible
        · exact h.choose_same _ _ _
    by_cases integer : v = "as-integer"
    · simp only [ite_eq_left integer]
      cases parsedInt : (marks a).mapM (mark signed) with
      | none => exact fun impossible => impossible
      | some ns => exact h.choose_same _ _ _
    · simp [integer]

theorem fixed (c : Choice) (a : Attrs) (ok : priority? a = some n) :
    resolve (total c) .rewrite a = some n :=
  Refines.resolve_same (q := fun _ => none) (fun _ _ h => by contradiction) _ _ ok

end KoreLean.Priority
