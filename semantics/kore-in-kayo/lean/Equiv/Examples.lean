import Spec.BuiltinsScalar
import Equiv.Subst
import Equiv.Scalar
import Equiv.End

open KayoSpec KoreLean KoreLean.Builtin

namespace KoreEquiv.Examples

def sortInt : KoreSort := .App "SortInt" []
def sortS : KoreSort := .Var "S"
def one : KorePattern := .Dv sortInt "1"
def x : KorePattern := .ElemVar (.ElemVar "X" sortS)

def inj : KorePattern := .App (.App "inj" [sortS, sortInt] [x])
def both : KorePattern := .And sortS [inj, .Top sortS]
def some_x : KorePattern := .Exists sortS (.ElemVar "X" sortS) both

def leanInt : KSort := .app "SortInt" []
def leanS : KSort := .var "S"
def leanX : Var := ⟨"X", leanS, false⟩
def leanInj : Pat := .app ⟨"inj", [leanS, leanInt]⟩ [.var leanX]
def leanBoth : Pat := .bin .conj leanS leanInj (.top leanS)
def leanSome : Pat := .bind .ex leanS leanX leanBoth

example : toPat some_x = some leanSome := rfl
example : ofPat leanSome = some some_x := rfl
example : RelPattern some_x leanSome := rfl
example : ofPat leanSome = some some_x := ofPat_toPat some_x leanSome rfl

example : toPat (.And sortS [inj, .Top sortS, one]) = none := rfl
example : toPat (.And sortS [inj]) = none := rfl
example : toPat (.Or sortS []) = none := rfl
example : toPat (.LeftAssoc (.App "and" [] [one, one])) = none := rfl
example : toPat (.App (.App "f" [] [.RightAssoc (.App "and" [] [one, one])])) = none := rfl
example : ¬ RelPattern some_x leanBoth := by unfold RelPattern; decide
example : toPat one ≠ toPat x := by decide

example : ofPat (.bind .ex leanS ⟨"X", leanS, true⟩ leanBoth) = none := rfl
example : ofPat (.bind .mu leanS ⟨"X", leanS, false⟩ leanBoth) = none := rfl
example : ofPat (.bind .mu leanInt ⟨"X", leanS, true⟩ leanBoth) = none := rfl
example : ofPat (.bind .mu leanS ⟨"X", leanS, true⟩ leanBoth) =
    some (.Mu (.SetVar "X" sortS) both) := rfl

def atInt : SortEnv := KSort.inst ["S"] [leanInt]
def leanXInt : Var := ⟨"X", leanInt, false⟩
def leanSomeInt : Pat :=
  .bind .ex leanInt leanXInt
    (.bin .conj leanInt (.app ⟨"inj", [leanInt, leanInt]⟩ [.var leanXInt]) (.top leanInt))

example : __kayo_fn_subst_sort ["S"] [sortInt] sortS = .ok sortInt := rfl
example : toSort sortInt = (toSort sortS).subst atInt := subst_sort_agrees (ps := ["S"]) (xs := [sortInt]) (s := sortS) (r := sortInt) rfl
example : leanSome.instantiate atInt = leanSomeInt := by decide
example : leanSome.instantiate (KSort.inst ["T"] [leanInt]) ≠ leanSomeInt := by decide

example : ∃ r, __kayo_fn_subst_sort_pat ["S"] [sortInt] some_x = .ok r ∧
    RelPattern r leanSomeInt :=
  ⟨_, rfl, subst_sort_pat_agrees (ps := ["S"]) (xs := [sortInt]) (p := some_x) (q := leanSome)
    (rfl : toPat some_x = some leanSome) rfl⟩

example : __kayo_fn_subst_sort_pat ["T"] [sortInt] some_x = .ok some_x := rfl

theorem int_text (n : Int) : intToken? n.repr = some n := intToken?_repr n

def two : String := toString (2 : Int)
def three : String := toString (3 : Int)

theorem add_two_three :
    Scalar.binary? "INT.add" "INT.Int" "INT.Int" "INT.Int" two three = some (toString (5 : Int)) := by
  simp [Scalar.binary?, guard, two, three, int_text, Scalar.intBinary?]

example : ∃ n, __kayo_fn_int_binary "INT.add" 2 3 = .ok (some (.Value n)) ∧
    RelVal (.I n) "INT.Int" (toString (5 : Int)) :=
  scalar_int_arith (relVal_int_text 2) (relVal_int_text 3) add_two_three
example : __kayo_fn_int_binary "INT.add" 2 3 = .ok (some (.Value 5)) := rfl
example : Scalar.binary? "INT.add" "INT.Int" "BOOL.Bool" "INT.Int" two three = none := by
  simp [Scalar.binary?, guard]
example : Scalar.binary? "INT.min" "INT.Int" "INT.Int" "INT.Int" two three = none := by
  simp [Scalar.binary?, guard, two, three, int_text, Scalar.intBinary?]
example : ¬ RelVal (.I 2) "INT.Int" three := by
  rw [relVal_int, three, intToken?_repr]; decide
example : Scalar.binary? "INT.lt" "INT.Int" "INT.Int" "BOOL.Bool" two three = some "true" :=
  (scalar_int_compare (relVal_int_text 2) (relVal_int_text 3)).trans rfl
example : Scalar.binary? "BOOL.xor" "BOOL.Bool" "BOOL.Bool" "BOOL.Bool" "true" "false" =
    some "true" :=
  (scalar_bool_binary (by decide) (by decide) (relVal_bool_text true)
    (relVal_bool_text false)).trans rfl

/-- `KorePattern.Dv` keeps the literal as written, quotes included.
    `Pat.dv` holds the decoded text, so `toPat` relates the two encoders' results
    only after the quotes are removed. -/
example : __kayo_fn_encode sortInt (.I 5) = .ok (.Dv sortInt "\"5\"") := rfl
example : toPat (.Dv sortInt "\"5\"") ≠ some (.dv leanInt "5") := by decide
example : __kayo_fn_lit_body "\"5\"" = .ok "5" := rfl

def stuck : KoreEnd := .Finals [one, x]

example : toEnd stuck = some (.finals [.dv leanInt "1", .var leanX]) := rfl
example : toEnd (.NoModel ["t405"]) = some (.noModel ⟨"t405", []⟩) := rfl
example : toEnd (.NoModel []) = none := rfl
example : toEnd (.Open []) = none := rfl
example : toEnd (.Finals [both, .LeftAssoc (.App "and" [] [])]) = none := rfl
example : (End.finals [.dv leanInt "1", .var leanX]).Agrees (.finals [.var leanX, .dv leanInt "1"]) :=
  (finals_agree_iff (ps := [one, x]) (qs := [x, one]) rfl rfl).mpr (by
    intro k; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact or_comm)
example : ¬ (End.finals [.dv leanInt "1"]).Agrees (.finals [.var leanX]) := by
  intro agrees
  have h := (finals_agree_iff (ps := [one]) (qs := [x]) rfl rfl).mp agrees
  have : one = x := by simpa using (h one).mp (by simp)
  cases this

end KoreEquiv.Examples
