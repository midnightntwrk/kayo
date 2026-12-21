import IrSpec.EvalCore

open KayoSpec
open KayoSpec.IrSpec
namespace CoreIrProofs

theorem eval_fuel_mono (env : Env) (world : World) :
    FuelMono (fun fuel x => __kayo_fn_eval_fuel fuel x env world) := by
  intro n m le x done
  dsimp only [__kayo_fn_eval_fuel] at done ⊢
  rw [kayo_select_fuel_mono le (.call_eval x env world) (by
    intro timeout
    rw [timeout] at done
    exact done rfl)]

end CoreIrProofs
