import IrSpec.EvalCore

open KayoSpec
open KayoSpec.IrSpec
namespace CoreIrProofs

def InRange (w : String) (n : Int) : Prop :=
  __kayo_fn_lower w ≤ n ∧ n < __kayo_fn_lower w + __kayo_fn_modulus w

theorem residue_bounds (n lo m : Int) (h : 0 < m) :
    lo ≤ __kayo_fn_residue n lo m ∧ __kayo_fn_residue n lo m < lo + m := by
  have lower := Int.emod_nonneg (n - lo) (Int.ne_of_gt h)
  have upper := Int.emod_lt_of_pos (n - lo) h
  simp only [__kayo_fn_residue, beq_iff_eq, ite_eq_right (Int.ne_of_gt h)]
  omega

theorem residue_fixed (n lo m : Int) (low : lo ≤ n) (high : n < lo + m) :
    __kayo_fn_residue n lo m = n := by
  unfold __kayo_fn_residue
  split
  · rfl
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem residue_idempotent (n lo m : Int) (h : 0 < m) :
    __kayo_fn_residue (__kayo_fn_residue n lo m) lo m = __kayo_fn_residue n lo m := by
  obtain ⟨low, high⟩ := residue_bounds n lo m h
  exact residue_fixed _ _ _ low high

theorem checked_bounds (w : String) (n : Int) (h : 0 < __kayo_fn_modulus w) :
    __kayo_fn_checked w n = .ok (.Num w n) ↔ InRange w n := by
  simp only [__kayo_fn_checked, Id.run, bind, pure, bne_iff_ne, InRange]
  split <;> try split
  all_goals simp_all <;> omega

theorem cast_checked (w : String) (n : Int) (h : 0 < __kayo_fn_modulus w) :
    ∃ x, __kayo_fn_cast w n = .Num w x ∧ __kayo_fn_checked w x = .ok (.Num w x) := by
  exact ⟨_, rfl, (checked_bounds w _ h).mpr (residue_bounds n _ _ h)⟩

theorem saturate_bounds (w : String) (n : Int) (h : 0 < __kayo_fn_modulus w) :
    ∃ x, __kayo_fn_saturate w n = .Num w x ∧ InRange w x := by
  refine ⟨_, rfl, ?_⟩
  simp only [InRange, pure, decide_eq_true_eq]
  split <;> try split
  all_goals omega

theorem u256_checked_bounds (n : Int) :
    __kayo_fn_checked "U256" n = .ok (.Num "U256" n) ↔ 0 ≤ n ∧ n < 2^256 := by
  exact checked_bounds "U256" n (by decide)

theorem u256_add_overflow (a b : Int) (h : 2^256 ≤ a + b) :
    __kayo_fn_binary "Add" "U256" (.Num "U256" a) (.Num "U256" b) =
      .error (.Fault "int-overflow") := by
  change (if decide (a + b < 0) then Except.error (Exit.Fault "int-underflow")
    else if decide (a + b ≥ 2^256) then .error (.Fault "int-overflow")
    else .ok (CoreVal.Num "U256" (a + b))) = _
  rw [ite_eq_right (by simp; omega), ite_eq_left (decide_eq_true h)]

end CoreIrProofs
