import IrSpec.EvalCore
import CoreIrProofs.Fuel

open KayoSpec
open KayoSpec.IrSpec
namespace KayoLangProofs.Lowering.Ir

theorem eval_stable {m m' : Nat} {x : CoreExpr} {e : Env} {w : World} {r : Except Exit CoreVal}
    (le : m ≤ m') (h : __kayo_fn_eval_fuel m x e w = .ok r) :
    __kayo_fn_eval_fuel m' x e w = .ok r := by
  have mono := CoreIrProofs.eval_fuel_mono e w le x
  dsimp only at mono
  rw [mono (by rw [h]; intro c; cases c), h]

theorem request (m : Nat) (x : CoreExpr) (e : Env) (w : World) :
    (match KayoProg.eval (__kayo_req_eval (ε := Exit) x e w) (runFuel kayo_arguments_step m) with
      | .ok (.ok a) => .ok a
      | .ok (.error errVal) => .ok (.error errVal)
      | .refused c => .refused c
      | .timeout => .timeout) = __kayo_fn_eval_fuel m x e w := by
  rw [eval_request_eval]
  cases __kayo_fn_eval_fuel m x e w <;> rfl

macro "unfold_eval" : tactic =>
  `(tactic| (rw [eval_succ]; simp only [__kayo_body_eval, KayoBody.finish, KayoProg.run_finish,
      KayoProg.eval_bind_op, KayoProg.eval_pure, eval_request_eval, KayoBody.err, KayoProg.eval_err,
      KayoBody.lift, KayoProg.eval_lift, KayoProg.eval_kLift]))

macro "finish_request" x:term : tactic =>
  `(tactic| (simp only [eval_request_eval]; generalize $x = out; cases out <;> rfl))

theorem eval_unit (m : Nat) (t : CoreTy) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t .Unit) e w = .ok (.ok .Unit) := rfl

theorem eval_true (m : Nat) (t : CoreTy) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t .True) e w = .ok (.ok (.Bool true)) := rfl

theorem eval_false (m : Nat) (t : CoreTy) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t .False) e w = .ok (.ok (.Bool false)) := rfl

theorem eval_text (m : Nat) (t : CoreTy) (s : String) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Text s)) e w =
      .ok (.ok (.Text (kayoStrUnescapeLit s))) := rfl

theorem eval_var (m : Nat) (t : CoreTy) (id : Int) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Var (.Id id))) e w =
      .ok (__kayo_fn_need (e.locals.get id) "unbound-var") := rfl

theorem eval_const (m : Nat) (t : CoreTy) (n : String) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Const n)) e w =
      .ok (__kayo_fn_need (w.constants.get n) "unbound-var") := rfl

theorem eval_int (m : Nat) (n : Signed) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed (.Atom "Int") (.Num n)) e w =
      .ok (.ok (.Num "Int" (__kayo_fn_number n))) := by
  have number : __kayo_checked_number n = .ok (__kayo_fn_number n) := by cases n <;> rfl
  have annotate (a : Int) : __kayo_fn_annotate (.Atom "Int") (.Num "Int" a) = .ok (.Num "Int" a) := rfl
  unfold_eval
  simp only [number, annotate]

theorem eval_if (m : Nat) (t : CoreTy) (c a b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.If c a b)) e w =
      match __kayo_fn_eval_fuel m c e w with
      | .ok (.ok (.Bool true)) => __kayo_fn_eval_fuel m a e w
      | .ok (.ok (.Bool false)) => __kayo_fn_eval_fuel m b e w
      | .ok (.ok _) => .ok (.error (.Fault "if-non-bool"))
      | .ok (.error x) => .ok (.error x)
      | .refused code => .refused code
      | .timeout => .timeout := by
  unfold_eval
  cases __kayo_fn_eval_fuel m c e w with
  | ok r =>
    rcases r with x | v
    · rfl
    · cases v <;> first | rfl | skip
      rename_i flag
      cases flag
      · finish_request __kayo_fn_eval_fuel m b e w
      · finish_request __kayo_fn_eval_fuel m a e w
  | refused code => rfl
  | timeout => rfl

theorem eval_not (m : Nat) (t : CoreTy) (a : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Unary "Not" a)) e w =
      match __kayo_fn_eval_fuel m a e w with
      | .ok (.ok (.Bool flag)) => .ok (.ok (.Bool (!flag)))
      | .ok (.ok _) => .ok (.error (.Fault "invalid-unary"))
      | .ok (.error x) => .ok (.error x)
      | .refused code => .refused code
      | .timeout => .timeout := by
  unfold_eval
  cases __kayo_fn_eval_fuel m a e w with
  | ok r =>
    rcases r with x | v
    · rfl
    · cases v <;> rfl
  | refused code => rfl
  | timeout => rfl

theorem eval_and (m : Nat) (t : CoreTy) (mode : String) (a b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Binary "And" mode a b)) e w =
      match __kayo_fn_eval_fuel m a e w with
      | .ok (.ok (.Bool true)) => __kayo_fn_eval_fuel m b e w
      | .ok (.ok (.Bool false)) => .ok (.ok (.Bool false))
      | .ok (.ok _) => .ok (.error (.Fault "and-non-bool"))
      | .ok (.error x) => .ok (.error x)
      | .refused code => .refused code
      | .timeout => .timeout := by
  unfold_eval
  cases __kayo_fn_eval_fuel m a e w with
  | ok r =>
    rcases r with x | v
    · rfl
    · cases v <;> first | rfl | skip
      rename_i flag
      cases flag
      · rfl
      · finish_request __kayo_fn_eval_fuel m b e w
  | refused code => rfl
  | timeout => rfl

theorem eval_or (m : Nat) (t : CoreTy) (mode : String) (a b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Binary "Or" mode a b)) e w =
      match __kayo_fn_eval_fuel m a e w with
      | .ok (.ok (.Bool true)) => .ok (.ok (.Bool true))
      | .ok (.ok (.Bool false)) => __kayo_fn_eval_fuel m b e w
      | .ok (.ok _) => .ok (.error (.Fault "or-non-bool"))
      | .ok (.error x) => .ok (.error x)
      | .refused code => .refused code
      | .timeout => .timeout := by
  unfold_eval
  cases __kayo_fn_eval_fuel m a e w with
  | ok r =>
    rcases r with x | v
    · rfl
    · cases v <;> first | rfl | skip
      rename_i flag
      cases flag
      · finish_request __kayo_fn_eval_fuel m b e w
      · rfl
  | refused code => rfl
  | timeout => rfl

theorem eval_implies (m : Nat) (t : CoreTy) (mode : String) (a b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Binary "Implies" mode a b)) e w =
      match __kayo_fn_eval_fuel m a e w with
      | .ok (.ok (.Bool true)) => __kayo_fn_eval_fuel m b e w
      | .ok (.ok (.Bool false)) => .ok (.ok (.Bool true))
      | .ok (.ok _) => .ok (.error (.Fault "implies-non-bool"))
      | .ok (.error x) => .ok (.error x)
      | .refused code => .refused code
      | .timeout => .timeout := by
  unfold_eval
  cases __kayo_fn_eval_fuel m a e w with
  | ok r =>
    rcases r with x | v
    · rfl
    · cases v <;> first | rfl | skip
      rename_i flag
      cases flag
      · rfl
      · finish_request __kayo_fn_eval_fuel m b e w
  | refused code => rfl
  | timeout => rfl

def strictOps : List String := ["Add", "Sub", "Mul", "Div", "Rem", "Lt", "Le", "Gt", "Ge", "Eq", "Ne"]

theorem eval_strict (m : Nat) (t : CoreTy) (op mode : String) (a b : CoreExpr) (e : Env) (w : World)
    (strict : op ∈ strictOps) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Binary op mode a b)) e w =
      match __kayo_fn_eval_fuel m a e w with
      | .ok (.ok l) =>
        (match __kayo_fn_eval_fuel m b e w with
        | .ok (.ok r) =>
          (match __kayo_checked_binary op mode l r with
          | .ok out => .ok out
          | .refused code => .refused code)
        | .ok (.error x) => .ok (.error x)
        | .refused code => .refused code
        | .timeout => .timeout)
      | .ok (.error x) => .ok (.error x)
      | .refused code => .refused code
      | .timeout => .timeout := by
  unfold_eval
  cases __kayo_fn_eval_fuel m a e w with
  | ok r =>
    rcases r with x | l
    · rfl
    · simp only [strictOps, List.mem_cons, List.not_mem_nil, or_false] at strict
      rcases strict with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        dsimp only
        generalize hX : KayoProg.eval _ (runFuel kayo_arguments_step m) = X
        split at hX
        all_goals first
          | (rename_i heq; simp only [Prod.mk.injEq, String.reduceEq, false_and] at heq; done)
          | skip
        subst hX
        simp only [KayoProg.eval_bind_op, eval_request_eval, KayoProg.eval_err, KayoProg.eval_kLift]
        generalize __kayo_fn_eval_fuel m b e w = right
        rcases right with (x | r) | code | _ <;> first
          | rfl
          | (dsimp only; generalize __kayo_checked_binary _ mode l r = out; cases out <;> rfl)
  | refused code => rfl
  | timeout => rfl

theorem eval_neg_int (m : Nat) (t : CoreTy) (a : CoreExpr) (e : Env) (w : World) (i : Int)
    (h : __kayo_fn_eval_fuel m a e w = .ok (.ok (.Num "Int" i))) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Unary "Neg" a)) e w =
      .ok (.ok (.Num "Int" (0 - i))) := by
  unfold_eval
  rw [h]
  rfl

theorem eval_neg_invalid (m : Nat) (t : CoreTy) (a : CoreExpr) (e : Env) (w : World) (v : CoreVal)
    (h : __kayo_fn_eval_fuel m a e w = .ok (.ok v))
    (shape : v = .Unit ∨ (∃ flag, v = .Bool flag) ∨ ∃ s, v = .Text s) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Unary "Neg" a)) e w =
      .ok (.error (.Fault "invalid-unary")) := by
  unfold_eval
  rw [h]
  rcases shape with rfl | ⟨flag, rfl⟩ | ⟨s, rfl⟩ <;> rfl

theorem eval_unary_error (m : Nat) (t : CoreTy) (op : String) (a : CoreExpr) (e : Env) (w : World)
    (x : Exit) (h : __kayo_fn_eval_fuel m a e w = .ok (.error x)) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Unary op a)) e w = .ok (.error x) := by
  unfold_eval
  rw [h]

theorem eval_let (m : Nat) (t ty : CoreTy) (p : CorePat) (a b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (m + 1) (.Typed t (.Let p ty a b)) e w =
      match __kayo_fn_eval_fuel m a e w with
      | .ok (.ok v) =>
        (match __kayo_fn_annotate ty v with
        | .ok annotated =>
          (match __kayo_fn_accepts p annotated e with
          | .ok (some next) => __kayo_fn_eval_fuel m b next w
          | .ok none => .ok (.error (.Fault "let-pattern-mismatch"))
          | .refused code => .refused code
          | .timeout => .timeout)
        | .refused code => .refused code
        | .timeout => .timeout)
      | .ok (.error x) => .ok (.error x)
      | .refused code => .refused code
      | .timeout => .timeout := by
  unfold_eval
  generalize __kayo_fn_eval_fuel m a e w = left
  rcases left with (x | v) | code | _ <;> try rfl
  dsimp only
  generalize __kayo_fn_annotate ty v = annotated
  rcases annotated with annotated | code | _ <;> try rfl
  dsimp only
  generalize __kayo_fn_accepts p annotated e = accepted
  rcases accepted with (_ | next) | code | _ <;> try rfl
  dsimp only
  finish_request __kayo_fn_eval_fuel m b next w

theorem annotate_unknown (v : CoreVal) : __kayo_fn_annotate (.Atom "Unknown") v = .ok v := by
  cases v <;> rfl

theorem annotate_int (n : Int) :
    __kayo_fn_annotate (.Atom "Int") (.Num "Int" n) = .ok (.Num "Int" n) := rfl

theorem accepts_wild (v : CoreVal) (e : Env) : __kayo_fn_accepts .Wild v e = .ok (some e) := rfl

theorem accepts_bind (id : Int) (v : CoreVal) (e : Env) :
    __kayo_fn_accepts (.Bind (.Id id)) v e =
      .ok (some { e with locals := e.locals.insert id v }) := rfl

end KayoLangProofs.Lowering.Ir
