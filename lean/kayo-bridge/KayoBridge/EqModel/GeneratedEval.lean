import KayoBridge.EqModel.Fragment
import IrSpec.EvalCoreEqns

namespace KayoBridge.EqModel.Production
open KayoSpec
open KayoSpec.IrSpec

theorem annotate_literal (w : Width) (n : Int) (valid : w.Valid n) :
    __kayo_fn_annotate (.Atom w.name) (.Num "Int" n) = .ok (.Num w.name n) := by
  obtain ⟨k, hk⟩ := defaultFuel_succ
  rw [__kayo_fn_annotate, hk, annotate_succ]
  have cast : __kayo_checked_cast w.name n = .ok (.Num w.name n) := by
    cases w <;> try rfl
    all_goals
      simp [Width.Valid, Width.bounds] at valid
      change KayoRes.ok (CoreVal.Num _ (_ + (n - _) % _)) = _
      simp [Width.name, __kayo_fn_lower, __kayo_fn_modulus, Id.run, pure]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      <;> congr 2 <;> omega
  simp only [__kayo_body_annotate, cast]
  cases w <;> rfl

theorem checked_binary_correct (w : Width) (a b : Int) :
    __kayo_checked_binary "Add" w.name (.Num w.name a) (.Num w.name b) =
      .ok (sourceResult w (checked w (a + b))) := by
  change __kayo_checked_checked w.name (a + b) = _
  generalize a + b = n
  cases w <;> try rfl
  all_goals
    simp only [checked, Width.bounds]
    split <;> try split
    all_goals
      simp [__kayo_checked_checked, Width.name, __kayo_fn_lower, __kayo_fn_modulus,
        KayoInt.kAdd, kayoCheckInt, KayoLift.kLift, KayoRes.bind, bind, pure,
        Id.run, sourceResult]
      <;> split <;> first | rfl | omega | split <;> first | rfl | omega

theorem generated_eval_correct {w : Width} {e : CoreExpr} {r : Result} {d : Nat}
    (h : Evaluates w e r d) (env : Env) (world : World) (fuel : Nat) (enough : d ≤ fuel) :
    __kayo_fn_eval_fuel fuel e env world = .ok (sourceResult w r) := by
  induction h generalizing fuel with
  | num n _ hv =>
    cases fuel with
    | zero => omega
    | succ k =>
      have hn : __kayo_checked_number n = .ok (signedValue n) := by
        cases n with
        | Positive => rfl
        | Negative x => change KayoRes.ok (0 - x) = .ok (-x); rw [Int.zero_sub]
      rw [eval_succ]
      simp only [literal, __kayo_body_eval, KayoBody.finish, KayoProg.run_finish,
        KayoProg.eval_bind_op, KayoProg.eval_pure, hn, KayoProg.eval_kLift,
        KayoBody.lift, KayoProg.eval_lift, annotate_literal w _ hv, sourceResult]
  | @bin a b x y da db _ _ ihl ihr =>
    cases fuel with
    | zero => omega
    | succ k =>
      have hl := ihl k (by omega)
      have hr := ihr k (by omega)
      rw [eval_succ]
      cases x <;> cases y <;>
        simp [add, __kayo_body_eval, KayoBody.finish, KayoProg.run_finish,
          KayoProg.eval_bind_op, KayoProg.eval_pure, eval_request_eval, hl, hr,
          KayoBody.err, KayoProg.eval_err, sourceResult, checked_binary_correct,
          KayoProg.eval_kLift, combine]

theorem add_timeout (w : Width) (a b : CoreExpr) (env : Env) (world : World) :
    __kayo_fn_eval_fuel 1 (add w a b) env world = .timeout := by
  rw [eval_succ]
  simp only [add, __kayo_body_eval, KayoBody.finish, KayoProg.run_finish,
    KayoProg.eval_bind_op, KayoProg.eval_pure, eval_request_eval, eval_zero]

theorem generated_add (w : Width) (a b : Signed)
    (ma : 0 ≤ magnitude a) (mb : 0 ≤ magnitude b)
    (ha : w.Valid (signedValue a)) (hb : w.Valid (signedValue b))
    (env : Env) (world : World) (fuel : Nat) (enough : 2 ≤ fuel) :
    __kayo_fn_eval_fuel fuel (add w (literal w a) (literal w b)) env world =
      .ok (sourceResult w (checked w (signedValue a + signedValue b))) :=
  generated_eval_correct (.bin (.num w a ma ha) (.num w b mb hb)) env world fuel enough

theorem generated_fault_order (w : Width) (a b : CoreExpr) (c₁ c₂ : String) (da db : Nat)
    (left : Evaluates w a (.fault c₁) da) (right : Evaluates w b (.fault c₂) db)
    (env : Env) (world : World) (fuel : Nat) (enough : max da db + 1 ≤ fuel) :
    __kayo_fn_eval_fuel fuel (add w a b) env world = .ok (.error (.Fault c₁)) :=
  generated_eval_correct (.bin left right) env world fuel enough

example (env : Env) (world : World) :
    __kayo_fn_eval_fuel 2 (add .u8 (literal .u8 (.Positive 254)) (literal .u8 (.Positive 1)))
      env world = .ok (.ok (.Num "U8" 255)) :=
  generated_add .u8 _ _ (by decide) (by decide)
    (by simp [Width.Valid, Width.bounds, signedValue])
    (by simp [Width.Valid, Width.bounds, signedValue])
    env world 2 (by decide)

example (env : Env) (world : World) :
    __kayo_fn_eval_fuel 2 (add .u8 (literal .u8 (.Positive 255)) (literal .u8 (.Positive 1)))
      env world = .ok (.error (.Fault "int-overflow")) :=
  generated_add .u8 _ _ (by decide) (by decide)
    (by simp [Width.Valid, Width.bounds, signedValue])
    (by simp [Width.Valid, Width.bounds, signedValue])
    env world 2 (by decide)

example (env : Env) (world : World) :
    __kayo_fn_eval_fuel 2 (add .i64 (literal .i64 (.Negative 9223372036854775808))
      (literal .i64 (.Negative 1))) env world = .ok (.error (.Fault "int-underflow")) :=
  generated_add .i64 _ _ (by decide) (by decide)
    (by simp [Width.Valid, Width.bounds, signedValue])
    (by simp [Width.Valid, Width.bounds, signedValue])
    env world 2 (by decide)

end KayoBridge.EqModel.Production
