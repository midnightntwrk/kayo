import Spec.Check
import Spec.Eval

open KayoSpec
namespace KayoLangProofs

theorem format_width_erased (ord : DeclOrder) (w v : KWidth) (n : Int) :
    __kayo_fn_format_val ord (.Int w n) = __kayo_fn_format_val ord (.Int v n) := by
  rfl

theorem fuel_bind {σ α β : Type} {run : Nat → σ → Outcome α} (h : FuelMono run)
    (project : α → Outcome β) : FuelMono (fun n s => run n s >>= project) := by
  intro n m le s done
  dsimp only at done ⊢
  rw [h le s (by intro t; rw [t] at done; exact done rfl)]

theorem eval_fuel_mono (w : EvalWorld) (env : KayoMap String KVal) :
    FuelMono (fun n e => __kayo_fn_eval_expr_fuel n e w env) := by
  intro n m le e done
  exact fuel_bind kayo_eval_trace_method_call_fuel_mono (fun
    | .ret_eval_expr v => .ok v
    | _ => .refused "invalid-dispatch") le (.call_eval_expr e w env) done

theorem check_fuel_mono (env : CheckEnv) (world rule emits : Bool) (hooks : KayoSet String) :
    FuelMono (fun n e => __kayo_fn_check_expr_static_fuel n e env world rule emits hooks) := by
  intro n m le e done
  exact fuel_bind kayo_check_match_arms_static_fuel_mono (fun
    | .ret_check_expr_static v => .ok v
    | _ => .refused "invalid-dispatch") le (.call_check_expr_static e env world rule emits hooks) done

end KayoLangProofs
