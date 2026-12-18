import Spec.Eval

open KayoSpec
namespace KayoLangProofs

abbrev Fixed (w : KWidth) := 0 < __kayo_fn_width_mod w

def InRange (w : KWidth) (n : Int) :=
  __kayo_fn_width_min w ≤ n ∧ n ≤ __kayo_fn_width_max w

theorem checked_bounds (w : KWidth) (h : Fixed w) (n : Int) :
    (__kayo_fn_checked_int w n = .ok (.Int w n) ↔ InRange w n) ∧
    (__kayo_fn_checked_int w n = .error "int-underflow" ↔ n < __kayo_fn_width_min w) ∧
    (__kayo_fn_checked_int w n = .error "int-overflow" ↔ __kayo_fn_width_max w < n) := by
  have eq : __kayo_fn_checked_int w n =
      if decide (n < __kayo_fn_width_min w) then .error "int-underflow"
      else if decide (n > __kayo_fn_width_max w) then .error "int-overflow"
      else .ok (.Int w n) := by
    cases w <;> first | rfl | exact (absurd h (by decide +revert))
  have le : __kayo_fn_width_min w ≤ __kayo_fn_width_max w := by cases w <;> decide
  rw [eq]
  unfold InRange
  split <;> try split
  all_goals simp_all <;> omega

theorem double_rem (n m : Int) (h : 0 < m) :
    KayoInt.kRem (KayoInt.kRem n m + m) m = n % m := by
  rw [int_kRem_eq_tmod, int_kRem_eq_tmod, Int.tmod_eq_emod (a := n)]
  have lo := Int.emod_nonneg n (Int.ne_of_gt h)
  split
  · simp only [Int.natCast_zero, Int.sub_zero]
    rw [Int.tmod_eq_emod_of_nonneg (Int.add_nonneg lo (Int.le_of_lt h)), Int.add_emod_right, Int.emod_emod]
  · rw [Int.natAbs_of_nonneg (Int.le_of_lt h), Int.sub_add_cancel, Int.tmod_eq_emod_of_nonneg lo,
        Int.emod_emod]

theorem euclid_mod_pos (n m : Int) (h : 0 < m) :
    __kayo_fn_euclid_mod n m = n % m := by
  simp [__kayo_fn_euclid_mod, Int.ne_of_gt h, double_rem n m h]

theorem euclid_mod_neg (n m : Int) (h : m < 0) :
    __kayo_fn_euclid_mod n m = -((-n) % (-m)) := by
  rw [← double_rem (-n) (-m) (by omega)]
  simp [__kayo_fn_euclid_mod, Int.ne_of_lt h, int_kRem_eq_tmod, ← Int.neg_add]

theorem euclid_mod_idempotent (n m : Int) :
    __kayo_fn_euclid_mod (__kayo_fn_euclid_mod n m) m = __kayo_fn_euclid_mod n m := by
  by_cases pos : 0 < m
  · simp [euclid_mod_pos _ m pos]
  by_cases neg : m < 0
  · simp [euclid_mod_neg _ m neg]
  rw [show m = 0 by omega]
  rfl

theorem clamp_int_bounds (n lo hi : Int) (h : lo ≤ hi) :
    lo ≤ __kayo_fn_clamp_int n lo hi ∧ __kayo_fn_clamp_int n lo hi ≤ hi := by
  simp only [__kayo_fn_clamp_int, decide_eq_true_eq]
  split <;> try split
  all_goals omega

theorem clamp_int_idempotent (n lo hi : Int) (h : lo ≤ hi) :
    __kayo_fn_clamp_int (__kayo_fn_clamp_int n lo hi) lo hi = __kayo_fn_clamp_int n lo hi := by
  have bounds := clamp_int_bounds n lo hi h
  generalize __kayo_fn_clamp_int n lo hi = x at *
  unfold __kayo_fn_clamp_int
  simp only [decide_eq_true_eq]
  split <;> try split
  all_goals omega

theorem mask_formula (w : KWidth) (h : Fixed w) (n : Int) :
    __kayo_fn_mask_width w n =
      let r := n % __kayo_fn_width_mod w
      if r > __kayo_fn_width_max w then r - __kayo_fn_width_mod w else r := by
  by_cases signed : w = .I64
  · subst w
    simp only [__kayo_fn_mask_width, __kayo_fn_width_mod, __kayo_fn_width_max,
      euclid_mod_pos _ _ (by decide : (0 : Int) < 18446744073709551616), decide_eq_true_eq]
    rfl
  have unsigned : __kayo_fn_mask_width w n =
      __kayo_fn_euclid_mod n (__kayo_fn_width_mod w) ∧ __kayo_fn_width_mod w = __kayo_fn_width_max w + 1 := by
    cases w <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide) | exact absurd rfl signed
  rw [unsigned.1, euclid_mod_pos n _ h]
  dsimp only
  have hi := Int.emod_lt_of_pos n h
  rw [ite_eq_right (by omega)]

theorem mask_bounds (w : KWidth) (h : Fixed w) (n : Int) :
    InRange w (__kayo_fn_mask_width w n) := by
  rw [mask_formula w h]
  dsimp only
  have lo := Int.emod_nonneg n (Int.ne_of_gt h)
  have hi := Int.emod_lt_of_pos n h
  have span : __kayo_fn_width_mod w = __kayo_fn_width_max w - __kayo_fn_width_min w + 1 ∧
      __kayo_fn_width_min w ≤ 0 ∧ 0 ≤ __kayo_fn_width_max w := by
    cases w <;> first | decide | exact (absurd h (by decide +revert))
  unfold InRange
  split <;> omega

theorem mask_of_in_range (w : KWidth) (h : Fixed w) (n : Int) (ok : InRange w n) :
    __kayo_fn_mask_width w n = n := by
  rw [mask_formula w h]
  dsimp only
  have span : __kayo_fn_width_mod w = __kayo_fn_width_max w - __kayo_fn_width_min w + 1 ∧
      __kayo_fn_width_min w ≤ 0 ∧ 0 ≤ __kayo_fn_width_max w := by
    cases w <;> first | decide | exact (absurd h (by decide +revert))
  unfold InRange at ok
  by_cases pos : 0 ≤ n
  · rw [Int.emod_eq_of_lt pos (by omega)]
    split <;> omega
  · rw [← Int.add_emod_right n, Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega

theorem mask_idempotent (w : KWidth) (n : Int) :
    __kayo_fn_mask_width w (__kayo_fn_mask_width w n) = __kayo_fn_mask_width w n := by
  by_cases h : Fixed w
  · exact mask_of_in_range w h _ (mask_bounds w h n)
  · cases w <;> first | exact (absurd (by decide) h) | rfl

theorem total_div_zero (w : KWidth) (a : Int) :
    __kayo_fn_total_div w a 0 = .ok (.Int w 0) := by
  rfl

theorem total_rem_zero (w : KWidth) (a : Int) :
    __kayo_fn_total_rem w a 0 = .ok (.Int w (__kayo_fn_mask_width w a)) := by
  rfl

theorem total_rem_zero_in_range (w : KWidth) (a : Int) (ok : InRange w a) :
    __kayo_fn_total_rem w a 0 = .ok (.Int w a) := by
  rw [total_rem_zero]
  by_cases h : Fixed w
  · rw [mask_of_in_range w h a ok]
  · cases w <;> first | exact (absurd (by decide) h) | rfl

theorem u256_checked_add (a b : KayoU256) :
    __kayo_fn_eval_u256_binop "+" a b =
      if a.val + b.val > KAYO_U256_MAX then .Refused "int-overflow"
      else .Ok (.U256Val ⟨a.val + b.val⟩) := by
  change (match kayoCheckedAdd a b with
    | some v => EvalFlow.Ok (.U256Val v)
    | none => .Refused "int-overflow") = _
  simp only [kayoCheckedAdd, KayoInt.kAdd]
  by_cases h : a.val + b.val > KAYO_U256_MAX <;> simp only [h, ↓reduceIte]

theorem u256_checked_sub (a b : KayoU256) :
    __kayo_fn_eval_u256_binop "-" a b =
      if a.val < b.val then .Refused "int-underflow"
      else .Ok (.U256Val ⟨a.val - b.val⟩) := by
  change (match kayoCheckedSub a b with
    | some v => EvalFlow.Ok (.U256Val v)
    | none => .Refused "int-underflow") = _
  simp only [kayoCheckedSub, KayoInt.kSub]
  by_cases h : a.val < b.val <;> simp only [h, ↓reduceIte]

theorem u256_checked_mul (a b : KayoU256) :
    __kayo_fn_eval_u256_binop "*" a b =
      if a.val * b.val > KAYO_U256_MAX then .Refused "int-overflow"
      else .Ok (.U256Val ⟨a.val * b.val⟩) := by
  change (match kayoCheckedMul a b with
    | some v => EvalFlow.Ok (.U256Val v)
    | none => .Refused "int-overflow") = _
  simp only [kayoCheckedMul, KayoInt.kMul]
  by_cases h : a.val * b.val > KAYO_U256_MAX <;> simp only [h, ↓reduceIte]

theorem u256_checked_int (n : Int) :
    __kayo_fn_checked_int .U256 n =
      if 0 ≤ n then .ok (.U256Val (kayoIntToU256 n)) else .error "int-underflow" := by
  change (if decide (n ≥ 0) then Except.ok (KVal.U256Val (kayoIntToU256 n))
    else .error "int-underflow") = _
  simp only [decide_eq_true_eq]

theorem u256_checked_bounds (n : Int) (u : KayoU256)
    (ok : __kayo_fn_checked_int .U256 n = .ok (.U256Val u)) :
    0 ≤ n ∧ u.val ≤ KAYO_U256_MAX := by
  rw [u256_checked_int] at ok
  split at ok
  · simp only [Except.ok.injEq, KVal.U256Val.injEq] at ok
    subst u
    refine ⟨by assumption, Nat.le_of_lt_succ ?_⟩
    change ((n % (KAYO_U256_MOD : Int) + KAYO_U256_MOD) % KAYO_U256_MOD).toNat < KAYO_U256_MOD
    have pos : (0 : Int) < KAYO_U256_MOD := by decide
    have hi := Int.emod_lt_of_pos (n % (KAYO_U256_MOD : Int) + KAYO_U256_MOD) pos
    omega
  · contradiction

theorem u256_div_zero (a : KayoU256) :
    __kayo_fn_eval_u256_binop "/" a 0 = .Ok (.U256Val 0) := by
  rfl

theorem u256_rem_zero (a : KayoU256) :
    __kayo_fn_eval_u256_binop "%" a 0 = .Ok (.U256Val a) := by
  rfl

theorem u256_ne_negative (a : KayoU256) (w : KWidth) (n : Int) (h : n < 0) :
    __kayo_fn_vals_eq (.U256Val a) (.Int w n) = .ok false ∧
    __kayo_fn_vals_eq (.Int w n) (.U256Val a) = .ok false := by
  unfold __kayo_fn_vals_eq __kayo_fn_vals_eq_fuel
  rw [show defaultFuel = 4095 + 1 from rfl, runFuel]
  simp only [kayo_val_lists_eq_step, kayo_val_lists_eq_body, __kayo_body_vals_eq, KayoBody.run,
    Bind.bind, KayoBody.bind, pure, KayoBody.constVal, decide_eq_true_eq, ite_eq_right (show ¬ n ≥ 0 by omega)]
  exact ⟨rfl, rfl⟩

end KayoLangProofs
