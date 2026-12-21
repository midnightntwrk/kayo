import IrSpec.EvalCore

open KayoSpec
open KayoSpec.IrSpec
namespace CoreIrProofs

theorem div_rem_zero (w u v : String) (a : Int) :
    __kayo_fn_binary "Div" w (.Num u a) (.Num v 0) = .error (.Fault "div-by-zero") ∧
    __kayo_fn_binary "Rem" w (.Num u a) (.Num v 0) = .error (.Fault "div-by-zero") :=
  ⟨rfl, rfl⟩

theorem div_rem_checked (w u v : String) (a b : Int) (hb : b ≠ 0) :
    __kayo_fn_binary "Div" w (.Num u a) (.Num v b) = __kayo_fn_checked w (a / b) ∧
    __kayo_fn_binary "Rem" w (.Num u a) (.Num v b) = __kayo_fn_checked w (a % b) := by
  constructor
  · change (if b == 0 then Except.error (Exit.Fault "div-by-zero") else __kayo_fn_checked w (a / b)) = _
    rw [ite_eq_right (by simpa using hb)]
  · change (if b == 0 then Except.error (Exit.Fault "div-by-zero") else __kayo_fn_checked w (a % b)) = _
    rw [ite_eq_right (by simpa using hb)]

theorem euclidean_reconstruction (u v : String) (a b : Int) (hb : b ≠ 0) :
    ∃ q r, __kayo_fn_binary "Div" "Int" (.Num u a) (.Num v b) = .ok (.Num "Int" q) ∧
      __kayo_fn_binary "Rem" "Int" (.Num u a) (.Num v b) = .ok (.Num "Int" r) ∧
      q * b + r = a ∧ 0 ≤ r ∧ r < b.natAbs := by
  obtain ⟨div, rem⟩ := div_rem_checked "Int" u v a b hb
  exact ⟨a / b, a % b, div, rem, Int.ediv_mul_add_emod a b, Int.emod_nonneg a hb, Int.emod_lt a hb⟩

end CoreIrProofs
