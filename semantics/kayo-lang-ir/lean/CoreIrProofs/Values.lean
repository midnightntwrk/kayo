import IrSpec.EvalCore

open KayoSpec
open KayoSpec.IrSpec
namespace CoreIrProofs

theorem numeric_before (fuel : Nat) (ds : List DataDecl) (u v : String) (a b : Int) :
    __kayo_fn_before_fuel (fuel + 1) ds (.Num u a) (.Num v b) = .ok true ↔ a < b := by
  change Outcome.ok (decide (a < b)) = .ok true ↔ _
  simp

theorem insert_numeric (fuel : Nat) (ds : List DataDecl) (u v : String) (a b : Int) (x y : CoreVal) :
    let p := (CoreVal.Num u a, x)
    let q := (CoreVal.Num v b, y)
    __kayo_fn_insert_entry_fuel (fuel + 2) ds p [q] =
      .ok (if a < b then [p, q] else [q, p]) := by
  intro p q
  simp only [__kayo_fn_insert_entry_fuel, runFuel, kayo_insert_entry_step_eq, kayo_before_step_eq,
    __kayo_body_insert_entry, __kayo_body_before, __kayo_req_before, __kayo_req_insert_entry,
    KayoProg.run, KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval,
    Outcome.bind, bind, pure, p, q, decide_eq_true_eq]
  by_cases h : a < b <;> simp only [h, ↓reduceIte, KayoProg.eval] <;> rfl

theorem render_number (fuel : Nat) (ds : List DataDecl) (w : String) (a : Int) :
    __kayo_fn_render_fuel (fuel + 1) ds (.Num w a) = .ok ("int(" ++ toString a ++ ")") := by
  rfl

end CoreIrProofs
