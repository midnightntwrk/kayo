import Spec.LowerToCore
import Spec.Eval
import Spec.EvalBase
import Spec.Helpers
import KayoLangProofs.LoweringIr
import KayoLangProofs.MatchExhaustiveness

set_option linter.unusedSimpArgs false

/-!
Lowering from `kayo-lang` to the Core IR preserves evaluation on `FragExpr` and `FragBlock`.

Covered: unit, booleans, strings, unbounded integers with or without their type, variables and constants, `!`, unary `-`,
`&&`, `||`, `==>`, `+`, `-`, `*`, `/`, `%`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `if`, blocks, and `let x: T = rhs`
with `T` one of `Int`, `Bool`, `Str`, `Unit`.
Not covered: calls, fixed-width integers, shifts, bit operators,
untyped `let`, and every other form.
Refusals map to IR faults; fault codes are not compared.
-/

open KayoSpec
open KayoSpec.IrSpec (CoreExpr CorePat CoreTy Node Signed VarId)
namespace KayoLangProofs.Lowering

inductive SimVal : KVal → IrSpec.CoreVal → Prop
  | unit : SimVal .Unit .Unit
  | bool (flag : Bool) : SimVal (.Bool flag) (.Bool flag)
  | int (n : Int) : SimVal (.Int .Int n) (.Num "Int" n)
  | str (s : String) : SimVal (.Str s) (.Text s)

inductive SimFlow : EvalFlow → Except IrSpec.Exit IrSpec.CoreVal → Prop
  | value {v : KVal} {v' : IrSpec.CoreVal} (sim : SimVal v v') : SimFlow (.Ok v) (.ok v')
  | fault (code code' : String) : SimFlow (.Refused code) (.error (.Fault code'))

inductive SimConst : Option KVal → Option IrSpec.CoreVal → Prop
  | absent : SimConst none none
  | present {v : KVal} {v' : IrSpec.CoreVal} (sim : SimVal v v') : SimConst (some v) (some v')

structure SimEnv (ctx : LowerCtx) (w : EvalWorld) (env : KayoMap String KVal)
    (iw : IrSpec.World) (ienv : IrSpec.Env) : Prop where
  bound : ∀ x id, ctx.vars.get x = some id →
    id < ctx.next_id ∧ ∃ v v', env.get x = some v ∧ ienv.locals.get id = some v' ∧ SimVal v v'
  unbound : ∀ x, ctx.vars.get x = none → env.get x = none
  consts : ∀ x, ctx.vars.get x = none → ctx.consts.contains x = true →
    SimConst (w.consts.get x) (iw.constants.get x)

def simpleTy (ty : KType) : Prop := ty = .Int ∨ ty = .Bool ∨ ty = .Str ∨ ty = .Unit

def direct (e : KExpr) : Prop := (∀ b, e ≠ .Block b) ∧ (∀ c t f, e ≠ .If c t f)

mutual
inductive FragExpr : KExpr → Prop
  | unit : FragExpr .Unit
  | boolTrue : FragExpr .BoolTrue
  | boolFalse : FragExpr .BoolFalse
  | str (s : String) : FragExpr (.StrLit s)
  | int (n : Int) : FragExpr (.IntLit n)
  | intAt (n : Int) : FragExpr (.Inst [.Int] (.IntLit n))
  | negAt (n : Int) : FragExpr (.Inst [.Int] (.Neg (.IntLit n)))
  | var (x : String) : FragExpr (.Var x)
  | not {a : KExpr} : FragExpr a → FragExpr (.Not a)
  | neg {a : KExpr} : FragExpr a → FragExpr (.Neg a)
  | and {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.And a b)
  | or {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Or a b)
  | implies {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Implies a b)
  | add {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Add a b)
  | sub {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Sub a b)
  | mul {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Mul a b)
  | div {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Div a b)
  | rem {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Rem a b)
  | eq {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Eq a b)
  | ne {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Ne a b)
  | lt {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Lt a b)
  | le {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Le a b)
  | gt {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Gt a b)
  | ge {a b : KExpr} : FragExpr a → FragExpr b → FragExpr (.Ge a b)
  | ite {c f : KExpr} {t : KBlock} :
      FragExpr c → FragBlock t → FragExpr f → FragExpr (.If (.Wrap c) t (some f))
  | iteUnit {c : KExpr} {t : KBlock} : FragExpr c → FragBlock t → FragExpr (.If (.Wrap c) t none)
  | block {b : KBlock} : FragBlock b → FragExpr (.Block b)
  | letIn {x : String} {ty : KType} {rhs body : KExpr} :
      simpleTy ty → direct rhs → FragExpr rhs → FragExpr body →
      FragExpr (.Let (.Var x) (some ty) rhs body)

inductive FragBlock : KBlock → Prop
  | empty : FragBlock .Empty
  | tail {e : KExpr} : FragExpr e → FragBlock (.Tail e)
  | seq {e : KExpr} {rest : KBlock} : FragExpr e → FragBlock rest → FragBlock (.ExprSeq e rest)
  | stmt {e : KExpr} {rest : KBlock} :
      FragExpr e → FragBlock rest → FragBlock (.StmtSeq (.Expr e) rest)
  | discard {e : KExpr} {rest : KBlock} :
      FragExpr e → FragBlock rest → FragBlock (.StmtSeq (.Discard e) rest)
  | letStmt {x : String} {ty : KType} {rhs : KExpr} {rest : KBlock} :
      simpleTy ty → direct rhs → FragExpr rhs → FragBlock rest →
      FragBlock (.StmtSeq (.Let (.Var x) (some ty) rhs) rest)
end

inductive IntModes : CoreExpr → Prop
  | unit (t : CoreTy) : IntModes (.Typed t .Unit)
  | boolTrue (t : CoreTy) : IntModes (.Typed t .True)
  | boolFalse (t : CoreTy) : IntModes (.Typed t .False)
  | text (t : CoreTy) (s : String) : IntModes (.Typed t (.Text s))
  | var (t : CoreTy) (v : VarId) : IntModes (.Typed t (.Var v))
  | const (t : CoreTy) (n : String) : IntModes (.Typed t (.Const n))
  | num {t : CoreTy} (n : Signed) : t = .Atom "Int" → IntModes (.Typed t (.Num n))
  | unary (t : CoreTy) (op : String) {a : CoreExpr} : IntModes a → IntModes (.Typed t (.Unary op a))
  | binary (t : CoreTy) (op : String) {mode : String} {a b : CoreExpr} :
      mode = "Int" ∨ mode = "Comparison" ∨ mode = "Logical" →
      IntModes a → IntModes b → IntModes (.Typed t (.Binary op mode a b))
  | ite (t : CoreTy) {c a b : CoreExpr} :
      IntModes c → IntModes a → IntModes b → IntModes (.Typed t (.If c a b))
  | bind (t ty : CoreTy) (p : CorePat) {a b : CoreExpr} :
      IntModes a → IntModes b → IntModes (.Typed t (.Let p ty a b))

def IrEvals (x : IrSpec.CoreExpr) (ienv : IrSpec.Env) (iw : IrSpec.World) (flow : EvalFlow) : Prop :=
  ∃ m r, IrSpec.__kayo_fn_eval_fuel m x ienv iw = .ok r ∧ SimFlow flow r

theorem SimEnv.of_eq {ctx ctx' : LowerCtx} {w : EvalWorld} {env : KayoMap String KVal}
    {iw : IrSpec.World} {ienv : IrSpec.Env} (sim : SimEnv ctx w env iw ienv)
    (vars : ctx'.vars = ctx.vars) (next : ctx'.next_id = ctx.next_id)
    (consts : ctx'.consts = ctx.consts) : SimEnv ctx' w env iw ienv := by
  refine ⟨?_, ?_, ?_⟩
  · intro x id h
    rw [vars] at h
    rw [next]
    exact sim.bound x id h
  · intro x h
    rw [vars] at h
    exact sim.unbound x h
  · intro x h c
    rw [vars] at h
    rw [consts] at c
    exact sim.consts x h c

theorem SimEnv.expecting {ctx : LowerCtx} {w : EvalWorld} {env : KayoMap String KVal}
    {iw : IrSpec.World} {ienv : IrSpec.Env} (sim : SimEnv ctx w env iw ienv) (t : Option KType) :
    SimEnv (__kayo_fn_expecting ctx t) w env iw ienv :=
  sim.of_eq rfl rfl rfl

theorem SimEnv.bind {ctx ctx' : LowerCtx} {w : EvalWorld} {env : KayoMap String KVal}
    {iw : IrSpec.World} {ienv : IrSpec.Env} (sim : SimEnv ctx w env iw ienv)
    {x : String} {v : KVal} {v' : IrSpec.CoreVal} (val : SimVal v v')
    (vars : ctx'.vars = ctx.vars.insert x ctx.next_id) (next : ctx'.next_id = ctx.next_id + 1)
    (consts : ctx'.consts = ctx.consts) :
    SimEnv ctx' w (env.insert x v) iw { ienv with locals := ienv.locals.insert ctx.next_id v' } := by
  refine ⟨?_, ?_, ?_⟩
  · intro y id h
    rw [vars] at h
    rw [next]
    by_cases same : x = y
    · subst same
      rw [KayoMap.get_insert_self] at h
      cases h
      exact ⟨by omega, v, v', KayoMap.get_insert_self _ _ _, KayoMap.get_insert_self _ _ _, val⟩
    · rw [KayoMap.get_insert_ne _ _ _ _ same] at h
      obtain ⟨lt, u, u', hu, hu', su⟩ := sim.bound y id h
      refine ⟨by omega, u, u', ?_, ?_, su⟩
      · rw [KayoMap.get_insert_ne _ _ _ _ same]; exact hu
      · rw [KayoMap.get_insert_ne _ _ _ _ (by omega)]; exact hu'
  · intro y h
    rw [vars] at h
    by_cases same : x = y
    · subst same
      rw [KayoMap.get_insert_self] at h
      cases h
    · rw [KayoMap.get_insert_ne _ _ _ _ same] at h
      rw [KayoMap.get_insert_ne _ _ _ _ same]
      exact sim.unbound y h
  · intro y h c
    rw [vars] at h
    rw [consts] at c
    by_cases same : x = y
    · subst same
      rw [KayoMap.get_insert_self] at h
      cases h
    · rw [KayoMap.get_insert_ne _ _ _ _ same] at h
      exact sim.consts y h c

syntax "ocases " ident " : " term " at " ident : tactic
macro_rules
  | `(tactic| ocases $hF:ident : $t:term at $h:ident) =>
    `(tactic| (rcases $hF:ident : $t with (_ | _) | _ | _ <;> rw [$hF:ident] at $h:ident <;>
        first | (simp at $h:ident; done) | dsimp only at $h:ident))

syntax "ocases1 " ident " : " term " at " ident : tactic
macro_rules
  | `(tactic| ocases1 $hF:ident : $t:term at $h:ident) =>
    `(tactic| (rcases $hF:ident : $t with _ | _ | _ <;> rw [$hF:ident] at $h:ident <;>
        first | (simp at $h:ident; done) | dsimp only at $h:ident))

theorem lower_expr_run {lf : Nat} {e : KExpr} {ctx : LowerCtx} {c : CoreExpr}
    (h : __kayo_fn_lower_expr_fuel lf e ctx = .ok (.ok c)) :
    ∃ l, lf = l + 1 ∧
      KayoProg.run (__kayo_body_lower_expr e ctx) (runFuel kayo_lower_all_step l) = .ok (.ok c) := by
  cases lf with
  | zero => cases h
  | succ l => exact ⟨l, rfl, by rw [← lower_expr_succ]; exact h⟩

theorem eval_expr_run {n : Nat} {e : KExpr} {w : EvalWorld} {env effs : KayoMap String KVal}
    {out : EvalFlow × KayoMap String KVal}
    (h : __kayo_fn_eval_expr_eff_fuel n e w env effs = .ok out) :
    ∃ k, n = k + 1 ∧
      KayoProg.run (__kayo_body_eval_expr_eff e w env effs)
        (runFuel kayo_apply_rule_writes_eff_step k) = .ok out := by
  cases n with
  | zero => cases h
  | succ k => exact ⟨k, rfl, by rw [← eval_expr_eff_succ]; exact h⟩

theorem lower_logical_inv {l : Nat} {op : String} {a b : KExpr} {ctx : LowerCtx} {c : CoreExpr}
    (h : __kayo_fn_lower_logical_fuel l op a b ctx = .ok (.ok c)) :
    ∃ l' la lb, l = l' + 1 ∧
      __kayo_fn_lower_expr_fuel l' a (__kayo_fn_expecting_ty ctx .Bool) = .ok (.ok la) ∧
      __kayo_fn_lower_expr_fuel l' b (__kayo_fn_expecting_ty ctx .Bool) = .ok (.ok lb) ∧
      c = __kayo_fn_typed "Bool" (.Binary op "Logical" la lb) := by
  cases l with
  | zero => cases h
  | succ l' =>
    rw [lower_logical_succ] at h
    unfold __kayo_body_lower_logical at h
    simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoBody.err,
      KayoProg.eval_err, KayoProg.eval_pure, lower_expr_request_eval] at h
    ocases ha : __kayo_fn_lower_expr_fuel l' a (__kayo_fn_expecting_ty ctx .Bool) at h
    ocases hb : __kayo_fn_lower_expr_fuel l' b (__kayo_fn_expecting_ty ctx .Bool) at h
    cases h
    exact ⟨l', _, _, rfl, ha, hb, rfl⟩

theorem lower_arith_inv {l : Nat} {op : String} {a b : KExpr} {ctx : LowerCtx} {c : CoreExpr}
    (h : __kayo_fn_lower_arith_fuel l op a b ctx = .ok (.ok c)) :
    ∃ l' w mode la lb, l = l' + 1 ∧ __kayo_fn_width_name w = some mode ∧
      __kayo_fn_lower_expr_fuel l' a (__kayo_fn_expecting_ty ctx w) = .ok (.ok la) ∧
      __kayo_fn_lower_expr_fuel l' b (__kayo_fn_expecting_ty ctx w) = .ok (.ok lb) ∧
      c = __kayo_fn_typed mode (.Binary op mode la lb) := by
  cases l with
  | zero => cases h
  | succ l' =>
    rw [lower_arith_succ] at h
    unfold __kayo_body_lower_arith at h
    simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoBody.err,
      KayoProg.eval_err, KayoProg.eval_pure, lower_expr_request_eval, KayoBody.lift,
      KayoProg.eval_lift, KayoProg.eval_kLift] at h
    ocases1 hw : __kayo_fn_infer a ctx at h
    rename_i ow
    cases ow with
    | none => simp [__kayo_fn_needed_m13lower_to_core, KayoProg.eval_pure] at h
    | some w =>
      simp only [__kayo_fn_needed_m13lower_to_core] at h
      cases hm : __kayo_fn_width_name w with
      | none => simp [hm, KayoProg.eval_pure] at h
      | some mode =>
        simp only [hm, KayoProg.eval_bind_op, KayoProg.eval_err, KayoProg.eval_pure,
          lower_expr_request_eval] at h
        ocases ha : __kayo_fn_lower_expr_fuel l' a (__kayo_fn_expecting_ty ctx w) at h
        ocases hb : __kayo_fn_lower_expr_fuel l' b (__kayo_fn_expecting_ty ctx w) at h
        cases h
        exact ⟨l', w, mode, _, _, rfl, hm, ha, hb, rfl⟩

theorem lower_compare_inv {l : Nat} {op : String} {a b : KExpr} {ctx : LowerCtx} {c : CoreExpr}
    (h : __kayo_fn_lower_compare_fuel l op a b ctx = .ok (.ok c)) :
    ∃ l' w la lb, l = l' + 1 ∧
      __kayo_fn_lower_expr_fuel l' a (__kayo_fn_expecting ctx w) = .ok (.ok la) ∧
      __kayo_fn_lower_expr_fuel l' b (__kayo_fn_expecting ctx w) = .ok (.ok lb) ∧
      c = __kayo_fn_typed "Bool" (.Binary op "Comparison" la lb) := by
  cases l with
  | zero => cases h
  | succ l' =>
    rw [lower_compare_succ] at h
    unfold __kayo_body_lower_compare at h
    simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoBody.err,
      KayoProg.eval_err, KayoProg.eval_pure, lower_expr_request_eval, KayoBody.lift,
      KayoProg.eval_lift, KayoProg.eval_kLift] at h
    ocases1 hw : __kayo_fn_infer a ctx at h
    rename_i w
    ocases ha : __kayo_fn_lower_expr_fuel l' a (__kayo_fn_expecting ctx w) at h
    ocases hb : __kayo_fn_lower_expr_fuel l' b (__kayo_fn_expecting ctx w) at h
    cases h
    exact ⟨l', w, _, _, rfl, ha, hb, rfl⟩

theorem lower_if_inv {l : Nat} {e cond : KExpr} {t : KBlock} {f : Option KExpr} {ctx : LowerCtx}
    {c : CoreExpr} (h : __kayo_fn_lower_if_fuel l e cond t f ctx = .ok (.ok c)) :
    ∃ l' hint ty lc lt lf, l = l' + 1 ∧
      __kayo_fn_lower_expr_fuel l' cond
        (__kayo_fn_expecting_ty (__kayo_fn_expecting ctx hint) .Bool) = .ok (.ok lc) ∧
      __kayo_fn_lower_block_fuel l' t (__kayo_fn_expecting ctx hint) = .ok (.ok lt) ∧
      (match f with
        | some x => __kayo_fn_lower_expr_fuel l' x (__kayo_fn_expecting ctx hint) = .ok (.ok lf)
        | none => lf = __kayo_fn_typed "Unit" .Unit) ∧
      c = .Typed ty (.If lc lt lf) := by
  cases l with
  | zero => cases h
  | succ l' =>
    rw [lower_if_succ] at h
    unfold __kayo_body_lower_if at h
    simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoBody.err,
      KayoProg.eval_err, KayoProg.eval_pure, lower_expr_request_eval, lower_block_request_eval,
      KayoBody.lift, KayoProg.eval_lift, KayoProg.eval_kLift] at h
    ocases1 hh : __kayo_fn_expected_or_inferred e ctx at h
    rename_i hint
    ocases hc : __kayo_fn_lower_expr_fuel l' cond
      (__kayo_fn_expecting_ty (__kayo_fn_expecting ctx hint) .Bool) at h
    ocases ht : __kayo_fn_lower_block_fuel l' t (__kayo_fn_expecting ctx hint) at h
    cases f with
    | some x =>
      simp only [KayoProg.eval_bind_op, KayoProg.eval_err, KayoProg.eval_pure,
        lower_expr_request_eval, KayoProg.eval_lift] at h
      ocases hf : __kayo_fn_lower_expr_fuel l' x (__kayo_fn_expecting ctx hint) at h
      ocases1 hty : __kayo_fn_expr_ty (__kayo_fn_expecting ctx hint).expected
        (__kayo_fn_expecting ctx hint) at h
      cases h
      exact ⟨l', hint, _, _, _, _, rfl, hc, ht, hf, rfl⟩
    | none =>
      simp only [KayoProg.eval_bind_op, KayoProg.eval_err, KayoProg.eval_pure,
        KayoProg.eval_lift, KayoProg.eval_kLift] at h
      ocases1 hty : __kayo_fn_expr_ty (__kayo_fn_expecting ctx hint).expected
        (__kayo_fn_expecting ctx hint) at h
      cases h
      exact ⟨l', hint, _, _, _, _, rfl, hc, ht, rfl, rfl⟩

theorem lower_block_run {lf : Nat} {b : KBlock} {ctx : LowerCtx} {c : CoreExpr}
    (h : __kayo_fn_lower_block_fuel lf b ctx = .ok (.ok c)) :
    ∃ l, lf = l + 1 ∧
      KayoProg.run (__kayo_body_lower_block b ctx) (runFuel kayo_lower_all_step l) = .ok (.ok c) := by
  cases lf with
  | zero => cases h
  | succ l => exact ⟨l, rfl, by rw [← lower_block_succ]; exact h⟩

theorem eval_block_run {n : Nat} {b : KBlock} {w : EvalWorld} {env effs : KayoMap String KVal}
    {out : EvalFlow × KayoMap String KVal}
    (h : __kayo_fn_eval_block_eff_fuel n b w env effs = .ok out) :
    ∃ k, n = k + 1 ∧
      KayoProg.run (__kayo_body_eval_block_eff b w env effs)
        (runFuel kayo_apply_rule_writes_eff_step k) = .ok out := by
  cases n with
  | zero => cases h
  | succ k => exact ⟨k, rfl, by rw [← eval_block_eff_succ]; exact h⟩

theorem lower_seq_inv {l : Nat} {e : KExpr} {rest : KBlock} {ctx : LowerCtx} {c : CoreExpr}
    (h : (KayoProg.run (KayoBody.finish (do
        let __k_lv_1 ← (do
          let __k_tr_0 ← __kayo_req_lower_expr e (__kayo_fn_expecting ctx none)
          KayoBody.err __k_tr_0)
        let le := __k_lv_1
        let __k_lv_3 ← (do
          let __k_tr_2 ← __kayo_req_lower_block rest ctx
          KayoBody.err __k_tr_2)
        let lr := __k_lv_3
        let __k_arg_5 ← (do
          let __k_ca_4 ← KayoBody.lift (__kayo_fn_expr_ty ctx.expected ctx)
          pure (CoreExpr.Typed __k_ca_4 (Node.Let CorePat.Wild (CoreTy.Atom "Unknown") le lr)))
        pure (Except.ok __k_arg_5) :
          KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error)
        (runFuel kayo_lower_all_step l)) = .ok (.ok c)) :
    ∃ ty le lr,
      __kayo_fn_lower_expr_fuel l e (__kayo_fn_expecting ctx none) = .ok (.ok le) ∧
      __kayo_fn_lower_block_fuel l rest ctx = .ok (.ok lr) ∧
      c = .Typed ty (.Let .Wild (.Atom "Unknown") le lr) := by
  simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoBody.err,
    KayoProg.eval_err, KayoProg.eval_pure, lower_expr_request_eval, lower_block_request_eval,
    KayoBody.lift, KayoProg.eval_lift] at h
  ocases he : __kayo_fn_lower_expr_fuel l e (__kayo_fn_expecting ctx none) at h
  ocases hr : __kayo_fn_lower_block_fuel l rest ctx at h
  ocases1 hty : __kayo_fn_expr_ty ctx.expected ctx at h
  cases h
  exact ⟨_, _, _, rfl, rfl, rfl⟩

theorem lower_let_head_inv {l : Nat} {p : KPat} {ty : KType} {rhs : KExpr} {ctx : LowerCtx}
    {out : CorePat × (CoreTy × (CoreExpr × LowerCtx))}
    (h : __kayo_fn_lower_let_head_fuel l p (some ty) rhs ctx = .ok (.ok out)) :
    ∃ l', l = l' + 1 ∧
      __kayo_fn_lower_expr_fuel l' rhs (__kayo_fn_expecting ctx (some ty)) = .ok (.ok out.2.2.1) ∧
      __kayo_fn_sig_ty ty ctx.env.nat_bounds = .ok out.2.1 ∧
      __kayo_fn_lower_pattern p (some ty) ctx = .ok (.ok (out.1, out.2.2.2)) := by
  cases l with
  | zero => cases h
  | succ l' =>
    rw [lower_let_head_succ] at h
    unfold __kayo_body_lower_let_head at h
    simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoBody.err,
      KayoProg.eval_err, KayoProg.eval_pure, lower_expr_request_eval, KayoBody.lift,
      KayoProg.eval_lift, KayoProg.eval_kLift] at h
    ocases hr : __kayo_fn_lower_expr_fuel l' rhs (__kayo_fn_expecting ctx (some ty)) at h
    ocases1 hs : __kayo_fn_sig_ty ty ctx.env.nat_bounds at h
    ocases hp : __kayo_fn_lower_pattern p (some ty) ctx at h
    cases h
    exact ⟨l', rfl, hr, rfl, rfl⟩

theorem lower_pattern_var {x : String} {ty : Option KType} {ctx : LowerCtx}
    {out : CorePat × LowerCtx} (h : __kayo_fn_lower_pattern (.Var x) ty ctx = .ok (.ok out)) :
    out.1 = .Bind (.Id ctx.next_id) ∧ out.2.vars = ctx.vars.insert x ctx.next_id ∧
      out.2.next_id = ctx.next_id + 1 ∧ out.2.consts = ctx.consts := by
  obtain ⟨k, hk⟩ := defaultFuel_succ
  unfold __kayo_fn_lower_pattern at h
  rw [hk, lower_pattern_succ] at h
  unfold __kayo_body_lower_pattern at h
  have pat : __kayo_fn_lower_pat_in (.Var x) ty
      { outer := ctx, binders := KayoMap.empty, seed := KayoMap.empty } =
      .ok (.ok (.Bind (.Id ctx.next_id),
        { outer := { ctx with next_id := ctx.next_id + 1 },
          binders := KayoMap.empty.insert x ctx.next_id, seed := KayoMap.empty })) := rfl
  simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoBody.err,
    KayoProg.eval_err, KayoProg.eval_pure, KayoBody.lift, KayoProg.eval_lift, pat] at h
  have entries : (KayoMap.empty.insert x ctx.next_id : KayoMap String Int).entries =
      [(x, ctx.next_id)] := rfl
  cases ty with
  | none =>
    simp only [entries, List.foldlM, KayoProg.eval_bind_op, KayoProg.eval_pure] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some t =>
    simp only [entries, List.foldlM, KayoProg.eval_bind_op, KayoProg.eval_err, KayoProg.eval_pure,
      KayoProg.eval_lift, KayoProg.eval_kLift] at h
    ocases hb : __kayo_fn_pat_binds ctx.env.typing (.Var x) t KayoMap.empty at h
    rename_i binds
    ocases1 hw : __kayo_fn_with_types ctx.env binds at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem sig_ty_simple {ty : KType} (nats : KayoMap String Int) (simple : simpleTy ty) :
    ∃ atom, __kayo_fn_sig_ty ty nats = .ok (.Atom atom) ∧
      (atom = "Int" ∨ atom = "Bool" ∨ atom = "Str" ∨ atom = "Unit") := by
  rcases simple with rfl | rfl | rfl | rfl
  · exact ⟨"Int", rfl, by simp⟩
  · exact ⟨"Bool", rfl, by simp⟩
  · exact ⟨"Str", rfl, by simp⟩
  · exact ⟨"Unit", rfl, by simp⟩

theorem resolve_literals_direct {ty : KType} {e : KExpr} (simple : simpleTy ty)
    (frag : FragExpr e) (plain : direct e) : __kayo_fn_resolve_literals e (some ty) = .ok e := by
  rcases simple with rfl | rfl | rfl | rfl <;> cases frag <;>
    first | rfl | exact absurd rfl (plain.1 _) | exact absurd rfl (plain.2 _ _ _)

theorem coerce_simple {ty : KType} {v : KVal} {v' : IrSpec.CoreVal} (simple : simpleTy ty)
    (sim : SimVal v v') : __kayo_fn_coerce_val_type ty v = .ok v := by
  rcases simple with rfl | rfl | rfl | rfl <;> cases sim <;> rfl

theorem match_var (x : String) (v : KVal) (env : KayoMap String KVal) :
    __kayo_fn_match_lexical (.Var x) v env = .ok (some (env.insert x v)) := rfl

theorem annotate_simple {atom : String} {v : KVal} {v' : IrSpec.CoreVal}
    (simple : atom = "Int" ∨ atom = "Bool" ∨ atom = "Str" ∨ atom = "Unit") (sim : SimVal v v') :
    IrSpec.__kayo_fn_annotate (.Atom atom) v' = .ok v' := by
  rcases simple with rfl | rfl | rfl | rfl <;> cases sim <;> rfl

theorem lower_var_inv {x : String} {ctx : LowerCtx} {c : CoreExpr}
    (h : __kayo_fn_lower_var x ctx = .ok (.ok c)) :
    (∃ id t, ctx.vars.get x = some id ∧ c = .Typed t (.Var (.Id id))) ∨
    (ctx.vars.get x = none ∧ ctx.consts.contains x = true ∧ ∃ t, c = .Typed t (.Const x)) := by
  unfold __kayo_fn_lower_var at h
  cases hg : ctx.vars.get x with
  | some id =>
    simp only [hg, KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift, KayoProg.run_pure] at h
    ocases1 ht : __kayo_fn_expr_ty (ctx.env.typing.vars.get x) ctx at h
    cases h
    exact .inl ⟨id, _, rfl, rfl⟩
  | none =>
    cases hc : ctx.consts.contains x with
    | false => simp [hg, hc, KayoProg.run_pure] at h
    | true =>
      simp only [hg, hc, ite_true, KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift,
        KayoProg.run_pure] at h
      ocases1 ht : __kayo_fn_expr_ty (ctx.env.typing.vars.get x) ctx at h
      cases h
      exact .inr ⟨rfl, rfl, _, rfl⟩

theorem checked_num_node_eq (t : KType) (n : Int) :
    __kayo_checked_num_node t n = .ok (__kayo_fn_num_node t n) := by
  unfold __kayo_checked_num_node __kayo_fn_num_node __kayo_checked_lower_signed __kayo_fn_lower_signed
  cases __kayo_fn_width_name t <;> by_cases neg : n < 0 <;>
    simp only [neg, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl

theorem number_lower_signed (n : Int) :
    IrSpec.__kayo_fn_number ((__kayo_fn_lower_signed n)) = n := by
  unfold __kayo_fn_lower_signed
  by_cases neg : n < 0
  · simp only [neg, decide_true, ite_true]
    show (0 : Int) - (0 - n) = n
    omega
  · simp only [neg, decide_false, ite_false, Bool.false_eq_true]
    rfl

theorem int_shape {t : KType} {n : Int} (modes : IntModes (__kayo_fn_num_node t n)) :
    (__kayo_fn_num_node t n) =
      .Typed (.Atom "Int") (.Num ((__kayo_fn_lower_signed n))) := by
  unfold __kayo_fn_num_node __kayo_fn_typed at modes ⊢
  cases modes with
  | num _ hty => exact congrArg (CoreExpr.Typed · _) hty

def arithPairs : List (String × String) := [("+", "Add"), ("-", "Sub"), ("*", "Mul"), ("/", "Div"), ("%", "Rem")]

def comparePairs : List (String × String) := [("<", "Lt"), ("<=", "Le"), (">", "Gt"), (">=", "Ge")]

theorem arith_sim {sop iop : String} (pair : (sop, iop) ∈ arithPairs) {a b : KVal}
    {a' b' : IrSpec.CoreVal} (sa : SimVal a a') (sb : SimVal b b') :
    ∃ flow r, __kayo_checked_eval_bin_arith sop a b = .ok flow ∧
      IrSpec.__kayo_checked_binary iop "Int" a' b' = .ok r ∧ SimFlow flow r := by
  simp only [arithPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases sa <;> cases sb <;> first
      | exact ⟨_, _, rfl, rfl, .fault _ _⟩
      | exact ⟨_, _, rfl, rfl, .value (.int _)⟩
      | skip
  all_goals
    rename_i a b
    by_cases h : b = 0
    · subst b
      exact ⟨_, _, rfl, rfl, .fault _ _⟩
  · refine ⟨.Ok (.Int .Int (a / b)), .ok (.Num "Int" (a / b)), ?_, ?_, .value (.int _)⟩ <;>
      simp [__kayo_checked_eval_bin_arith, __kayo_checked_checked_div,
        IrSpec.__kayo_checked_binary, KayoInt.kDiv, h] <;> rfl
  · refine ⟨.Ok (.Int .Int (a % b)), .ok (.Num "Int" (a % b)), ?_, ?_, .value (.int _)⟩ <;>
      simp [__kayo_checked_eval_bin_arith, __kayo_checked_checked_rem,
        IrSpec.__kayo_checked_binary, KayoInt.kRem, h] <;> rfl

theorem vals_eq_sim {x y : KVal} {x' y' : IrSpec.CoreVal} (sx : SimVal x x') (sy : SimVal y y') :
    __kayo_fn_vals_eq x y = .ok (x' == y') := by
  cases sx <;> cases sy <;> first | rfl | skip
  all_goals
    rename_i a b
    change Outcome.ok (a == b) = Outcome.ok (compare a b == .eq)
    apply congrArg Outcome.ok
    apply Bool.eq_iff_iff.mpr
    simp

theorem compare_sim {sop iop : String} (pair : (sop, iop) ∈ comparePairs) {a b : KVal}
    {a' b' : IrSpec.CoreVal} (sa : SimVal a a') (sb : SimVal b b') :
    ∃ flow r, __kayo_checked_eval_bin_arith sop a b = .ok flow ∧
      IrSpec.__kayo_checked_binary iop "Comparison" a' b' = .ok r ∧ SimFlow flow r := by
  simp only [comparePairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases sa <;> cases sb <;>
    refine ⟨_, _, rfl, rfl, ?_⟩ <;>
    first | exact .fault _ _ | exact .value (.bool _)

macro "ir_shape" : tactic => `(tactic| try simp only [__kayo_fn_typed])

def ExprOk (n : Nat) : Prop :=
  ∀ {e : KExpr}, FragExpr e → ∀ {lf : Nat} {ctx : LowerCtx} {c : CoreExpr},
    __kayo_fn_lower_expr_fuel lf e ctx = .ok (.ok c) → IntModes c →
    ∀ {w : EvalWorld} {env : KayoMap String KVal} {iw : IrSpec.World} {ienv : IrSpec.Env},
    SimEnv ctx w env iw ienv → ∀ {effs : KayoMap String KVal} {out : EvalFlow × KayoMap String KVal},
    __kayo_fn_eval_expr_eff_fuel n e w env effs = .ok out → IrEvals c ienv iw out.1

def BlockOk (n : Nat) : Prop :=
  ∀ {b : KBlock}, FragBlock b → ∀ {lf : Nat} {ctx : LowerCtx} {c : CoreExpr},
    __kayo_fn_lower_block_fuel lf b ctx = .ok (.ok c) → IntModes c →
    ∀ {w : EvalWorld} {env : KayoMap String KVal} {iw : IrSpec.World} {ienv : IrSpec.Env},
    SimEnv ctx w env iw ienv → ∀ {effs : KayoMap String KVal} {out : EvalFlow × KayoMap String KVal},
    __kayo_fn_eval_block_eff_fuel n b w env effs = .ok out → IrEvals c ienv iw out.1

section Cases

variable {k l : Nat} {ctx : LowerCtx} {c : CoreExpr} {w : EvalWorld}
  {env effs : KayoMap String KVal} {iw : IrSpec.World} {ienv : IrSpec.Env}
  {out : EvalFlow × KayoMap String KVal}

syntax "scases " ident " : " term " at " ident : tactic
macro_rules
  | `(tactic| scases $hF:ident : $t:term at $h:ident) =>
    `(tactic| (rcases $hF:ident : $t with ⟨_, _⟩ | _ | _ <;> rw [$hF:ident] at $h:ident <;>
        first | (simp at $h:ident; done) | dsimp only at $h:ident))

theorem and_ok (ih : ExprOk k) {a b : KExpr} (fa : FragExpr a) (fb : FragExpr b)
    (hl : KayoProg.run (__kayo_body_lower_expr (.And a b) ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.And a b) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_lower_expr at hl
  simp only [KayoBody.finish, KayoProg.run_finish, lower_logical_request_eval] at hl
  ocases hlog : __kayo_fn_lower_logical_fuel l "And" a b ctx at hl
  cases hl
  obtain ⟨l', la, lb, rfl, hla, hlb, rfl⟩ := lower_logical_inv hlog
  cases modes with
  | binary _ _ _ ma mb =>
    unfold __kayo_body_eval_expr_eff at hs
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    scases ha : __kayo_fn_eval_expr_eff_fuel k a w env effs at hs
    obtain ⟨m1, r1, h1, s1⟩ := ih fa hla ma (sim.of_eq rfl rfl rfl) ha
    cases s1 with
    | value sv =>
      cases sv with
      | bool flag =>
        cases flag
        · cases hs
          exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_and, h1], .value (.bool false)⟩
        · simp only [eval_expr_eff_request_run] at hs
          obtain ⟨m2, r2, h2, s2⟩ := ih fb hlb mb (sim.of_eq rfl rfl rfl) hs
          refine ⟨max m1 m2 + 1, r2, ?_, s2⟩
          ir_shape
          rw [Ir.eval_and, Ir.eval_stable (Nat.le_max_left m1 m2) h1]
          exact Ir.eval_stable (Nat.le_max_right m1 m2) h2
      | _ =>
        cases hs
        exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_and, h1], .fault _ _⟩
    | fault code code' =>
      cases hs
      exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_and, h1], .fault _ _⟩

theorem or_ok (ih : ExprOk k) {a b : KExpr} (fa : FragExpr a) (fb : FragExpr b)
    (hl : KayoProg.run (__kayo_body_lower_expr (.Or a b) ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.Or a b) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_lower_expr at hl
  simp only [KayoBody.finish, KayoProg.run_finish, lower_logical_request_eval] at hl
  ocases hlog : __kayo_fn_lower_logical_fuel l "Or" a b ctx at hl
  cases hl
  obtain ⟨l', la, lb, rfl, hla, hlb, rfl⟩ := lower_logical_inv hlog
  cases modes with
  | binary _ _ _ ma mb =>
    unfold __kayo_body_eval_expr_eff at hs
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    scases ha : __kayo_fn_eval_expr_eff_fuel k a w env effs at hs
    obtain ⟨m1, r1, h1, s1⟩ := ih fa hla ma (sim.of_eq rfl rfl rfl) ha
    cases s1 with
    | value sv =>
      cases sv with
      | bool flag =>
        cases flag
        · simp only [eval_expr_eff_request_run] at hs
          obtain ⟨m2, r2, h2, s2⟩ := ih fb hlb mb (sim.of_eq rfl rfl rfl) hs
          refine ⟨max m1 m2 + 1, r2, ?_, s2⟩
          ir_shape
          rw [Ir.eval_or, Ir.eval_stable (Nat.le_max_left m1 m2) h1]
          exact Ir.eval_stable (Nat.le_max_right m1 m2) h2
        · cases hs
          exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_or, h1], .value (.bool true)⟩
      | _ =>
        cases hs
        exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_or, h1], .fault _ _⟩
    | fault code code' =>
      cases hs
      exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_or, h1], .fault _ _⟩

theorem implies_ok (ih : ExprOk k) {a b : KExpr} (fa : FragExpr a) (fb : FragExpr b)
    (hl : KayoProg.run (__kayo_body_lower_expr (.Implies a b) ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.Implies a b) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_lower_expr at hl
  simp only [KayoBody.finish, KayoProg.run_finish, lower_logical_request_eval] at hl
  ocases hlog : __kayo_fn_lower_logical_fuel l "Implies" a b ctx at hl
  cases hl
  obtain ⟨l', la, lb, rfl, hla, hlb, rfl⟩ := lower_logical_inv hlog
  cases modes with
  | binary _ _ _ ma mb =>
    unfold __kayo_body_eval_expr_eff at hs
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    scases ha : __kayo_fn_eval_expr_eff_fuel k a w env effs at hs
    obtain ⟨m1, r1, h1, s1⟩ := ih fa hla ma (sim.of_eq rfl rfl rfl) ha
    cases s1 with
    | value sv =>
      cases sv with
      | bool flag =>
        cases flag
        · cases hs
          exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_implies, h1], .value (.bool true)⟩
        · simp only [eval_expr_eff_request_run] at hs
          obtain ⟨m2, r2, h2, s2⟩ := ih fb hlb mb (sim.of_eq rfl rfl rfl) hs
          refine ⟨max m1 m2 + 1, r2, ?_, s2⟩
          ir_shape
          rw [Ir.eval_implies, Ir.eval_stable (Nat.le_max_left m1 m2) h1]
          exact Ir.eval_stable (Nat.le_max_right m1 m2) h2
      | _ =>
        cases hs
        exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_implies, h1], .fault _ _⟩
    | fault code code' =>
      cases hs
      exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_implies, h1], .fault _ _⟩

theorem not_ok (ih : ExprOk k) {a : KExpr} (fa : FragExpr a)
    (hl : KayoProg.run (__kayo_body_lower_expr (.Not a) ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.Not a) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_lower_expr at hl
  simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoBody.err,
    KayoProg.eval_err, KayoProg.eval_pure, lower_expr_request_eval] at hl
  ocases hla : __kayo_fn_lower_expr_fuel l a (__kayo_fn_expecting_ty ctx .Bool) at hl
  cases hl
  cases modes with
  | unary _ _ ma =>
    unfold __kayo_body_eval_expr_eff at hs
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    scases ha : __kayo_fn_eval_expr_eff_fuel k a w env effs at hs
    obtain ⟨m1, r1, h1, s1⟩ := ih fa hla ma (sim.of_eq rfl rfl rfl) ha
    cases s1 with
    | value sv =>
      cases sv <;> cases hs
      · exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_not, h1], .fault _ _⟩
      · exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_not, h1], .value (.bool _)⟩
      · exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_not, h1], .fault _ _⟩
      · exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_not, h1], .fault _ _⟩
    | fault code code' =>
      cases hs
      exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_not, h1], .fault _ _⟩

theorem strict_ok (ih : ∀ m, m < k → ExprOk m) {sop iop mode : String} {a b : KExpr}
    {la lb : CoreExpr} {ca cb : LowerCtx} {la' lb' : Nat} {t : IrSpec.CoreTy}
    (fa : FragExpr a) (fb : FragExpr b) (strict : iop ∈ Ir.strictOps)
    (vals : ∀ {x y : KVal} {x' y' : IrSpec.CoreVal}, SimVal x x' → SimVal y y' →
      ∃ flow r, __kayo_checked_eval_bin_arith sop x y = .ok flow ∧
        IrSpec.__kayo_checked_binary iop mode x' y' = .ok r ∧ SimFlow flow r)
    (hla : __kayo_fn_lower_expr_fuel la' a ca = .ok (.ok la))
    (hlb : __kayo_fn_lower_expr_fuel lb' b cb = .ok (.ok lb))
    (ma : IntModes la) (mb : IntModes lb)
    (sa : SimEnv ca w env iw ienv) (sb : SimEnv cb w env iw ienv)
    (hs : __kayo_fn_eval_bin_eff_fuel k sop a b w env effs = .ok out) :
    IrEvals (.Typed t (.Binary iop mode la lb)) ienv iw out.1 := by
  cases k with
  | zero => cases hs
  | succ k' =>
    rw [eval_bin_eff_succ] at hs
    unfold __kayo_body_eval_bin_eff at hs
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    scases ha : __kayo_fn_eval_expr_eff_fuel k' a w env effs at hs
    obtain ⟨m1, r1, h1, s1⟩ := ih k' (by omega) fa hla ma sa ha
    cases s1 with
    | fault code code' =>
      cases hs
      exact ⟨m1 + 1, _, by rw [Ir.eval_strict _ _ _ _ _ _ _ _ strict, h1], .fault _ _⟩
    | value sx =>
      simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
      rename_i effs1 _ _
      scases hb : __kayo_fn_eval_expr_eff_fuel k' b w env effs1 at hs
      obtain ⟨m2, r2, h2, s2⟩ := ih k' (by omega) fb hlb mb sb hb
      cases s2 with
      | fault code code' =>
        cases hs
        refine ⟨max m1 m2 + 1, .error (.Fault code'), ?_, .fault _ _⟩
        rw [Ir.eval_strict _ _ _ _ _ _ _ _ strict, Ir.eval_stable (Nat.le_max_left m1 m2) h1,
          Ir.eval_stable (Nat.le_max_right m1 m2) h2]
      | value sy =>
        obtain ⟨flow, r, hsrc, hir, sf⟩ := vals sx sy
        simp only [KayoProg.run_bind, KayoProg.run_kLift, hsrc, KayoProg.run_pure] at hs
        cases hs
        refine ⟨max m1 m2 + 1, r, ?_, sf⟩
        rw [Ir.eval_strict _ _ _ _ _ _ _ _ strict, Ir.eval_stable (Nat.le_max_left m1 m2) h1,
          Ir.eval_stable (Nat.le_max_right m1 m2) h2]
        simp only [hir]

theorem arith_ok (ih : ∀ m, m < k → ExprOk m) {sop iop : String} {a b : KExpr}
    (pair : (sop, iop) ∈ arithPairs) (fa : FragExpr a) (fb : FragExpr b)
    (hl : __kayo_fn_lower_arith_fuel l iop a b ctx = .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : __kayo_fn_eval_bin_eff_fuel k sop a b w env effs = .ok out) :
    IrEvals c ienv iw out.1 := by
  obtain ⟨l', ty, mode, la, lb, rfl, hm, hla, hlb, rfl⟩ := lower_arith_inv hl
  have strict : iop ∈ Ir.strictOps := by
    simp only [arithPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
    rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  unfold __kayo_fn_typed at modes ⊢
  cases modes with
  | binary _ _ hmode ma mb =>
    have int : mode = "Int" := by
      rcases hmode with rfl | rfl | rfl
      · rfl
      · cases ty <;> simp [__kayo_fn_width_name, Id.run, pure] at hm
      · cases ty <;> simp [__kayo_fn_width_name, Id.run, pure] at hm
    subst int
    exact strict_ok ih fa fb strict (arith_sim pair) hla hlb ma mb (sim.of_eq rfl rfl rfl)
      (sim.of_eq rfl rfl rfl) hs

theorem compare_ok (ih : ∀ m, m < k → ExprOk m) {sop iop : String} {a b : KExpr}
    (pair : (sop, iop) ∈ comparePairs) (fa : FragExpr a) (fb : FragExpr b)
    (hl : __kayo_fn_lower_compare_fuel l iop a b ctx = .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : __kayo_fn_eval_bin_eff_fuel k sop a b w env effs = .ok out) :
    IrEvals c ienv iw out.1 := by
  obtain ⟨l', ty, la, lb, rfl, hla, hlb, rfl⟩ := lower_compare_inv hl
  have strict : iop ∈ Ir.strictOps := by
    simp only [comparePairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
    rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Ir.strictOps]
  unfold __kayo_fn_typed at modes ⊢
  cases modes with
  | binary _ _ _ ma mb =>
    exact strict_ok ih fa fb strict (compare_sim pair) hla hlb ma mb (sim.of_eq rfl rfl rfl)
      (sim.of_eq rfl rfl rfl) hs

theorem equality_ok (ih : ExprOk k) {e a b : KExpr} {op : String}
    (pair : (e = .Eq a b ∧ op = "Eq") ∨ (e = .Ne a b ∧ op = "Ne"))
    (fa : FragExpr a) (fb : FragExpr b)
    (hl : __kayo_fn_lower_compare_fuel l op a b ctx = .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff e w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  obtain ⟨_, ty, la, lb, rfl, hla, hlb, rfl⟩ := lower_compare_inv hl
  have strict : op ∈ Ir.strictOps := by
    rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  unfold __kayo_fn_typed at modes ⊢
  cases modes with
  | binary _ _ _ ma mb =>
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      unfold __kayo_body_eval_expr_eff at hs
      simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
      scases ha : __kayo_fn_eval_expr_eff_fuel k a w env effs at hs
      obtain ⟨m1, r1, h1, s1⟩ := ih fa hla ma (sim.expecting _) ha
      cases s1 with
      | fault code code' =>
        cases hs
        exact ⟨m1 + 1, _, by rw [Ir.eval_strict _ _ _ _ _ _ _ _ strict, h1], .fault _ _⟩
      | value sx =>
        simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
        rename_i effs1 _ _
        scases hb : __kayo_fn_eval_expr_eff_fuel k b w env effs1 at hs
        obtain ⟨m2, r2, h2, s2⟩ := ih fb hlb mb (sim.expecting _) hb
        cases s2 with
        | fault code code' =>
          cases hs
          refine ⟨max m1 m2 + 1, .error (.Fault code'), ?_, .fault _ _⟩
          rw [Ir.eval_strict _ _ _ _ _ _ _ _ strict, Ir.eval_stable (Nat.le_max_left m1 m2) h1,
            Ir.eval_stable (Nat.le_max_right m1 m2) h2]
        | value sy =>
          simp only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift, vals_eq_sim sx sy,
            KayoProg.run_pure] at hs
          cases hs
          refine ⟨max m1 m2 + 1, _, ?_, .value (.bool _)⟩
          rw [Ir.eval_strict _ _ _ _ _ _ _ _ strict, Ir.eval_stable (Nat.le_max_left m1 m2) h1,
            Ir.eval_stable (Nat.le_max_right m1 m2) h2]
          rfl

theorem unit_ok
    (hl : KayoProg.run (__kayo_body_lower_expr .Unit ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (hs : KayoProg.run (__kayo_body_eval_expr_eff .Unit w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  cases hl
  cases hs
  exact ⟨1, _, Ir.eval_unit 0 _ _ _, .value .unit⟩

theorem true_ok
    (hl : KayoProg.run (__kayo_body_lower_expr .BoolTrue ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (hs : KayoProg.run (__kayo_body_eval_expr_eff .BoolTrue w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  cases hl
  cases hs
  exact ⟨1, _, Ir.eval_true 0 _ _ _, .value (.bool true)⟩

theorem false_ok
    (hl : KayoProg.run (__kayo_body_lower_expr .BoolFalse ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (hs : KayoProg.run (__kayo_body_eval_expr_eff .BoolFalse w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  cases hl
  cases hs
  exact ⟨1, _, Ir.eval_false 0 _ _ _, .value (.bool false)⟩

theorem str_ok {s : String}
    (hl : KayoProg.run (__kayo_body_lower_expr (.StrLit s) ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.StrLit s) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  cases hl
  cases hs
  exact ⟨1, _, Ir.eval_text 0 _ _ _ _, .value (.str _)⟩

theorem int_ok {n : Int}
    (hl : KayoProg.run (__kayo_body_lower_expr (.IntLit n) ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (modes : IntModes c)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.IntLit n) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_lower_expr at hl
  simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoProg.eval_kLift,
    KayoProg.eval_pure, checked_num_node_eq] at hl
  cases hl
  cases hs
  refine ⟨1, _, ?_, .value (.int n)⟩
  rw [int_shape modes, Ir.eval_int, number_lower_signed]

theorem var_ok {x : String}
    (hl : KayoProg.run (__kayo_body_lower_expr (.Var x) ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.Var x) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_lower_expr at hl
  simp only [KayoBody.finish, KayoProg.run_finish, KayoBody.lift, KayoProg.eval_lift] at hl
  ocases hv : __kayo_fn_lower_var x ctx at hl
  cases hl
  unfold __kayo_body_eval_expr_eff at hs
  rcases lower_var_inv hv with ⟨id, t, hid, rfl⟩ | ⟨hnone, hconst, t, rfl⟩
  · obtain ⟨_, v, v', he, hi, sv⟩ := sim.bound x id hid
    have look : __kayo_fn_lookup_var x w env = some v := by
      unfold __kayo_fn_lookup_var
      rw [he]
      rfl
    simp only [look, KayoProg.run_bind, KayoProg.run_pure] at hs
    cases hs
    refine ⟨1, .ok v', ?_, .value sv⟩
    ir_shape
    rw [Ir.eval_var, hi]
    rfl
  · have he := sim.unbound x hnone
    have look : __kayo_fn_lookup_var x w env = w.consts.get x := by
      unfold __kayo_fn_lookup_var
      rw [he]
      rfl
    have sc := sim.consts x hnone hconst
    rw [look] at hs
    generalize hsrc : w.consts.get x = sv at sc hs
    generalize hir : iw.constants.get x = iv at sc
    cases sc with
    | absent =>
      simp only [KayoProg.run_bind, KayoProg.run_pure] at hs
      cases hs
      refine ⟨1, .error (.Fault "unbound-var"), ?_, .fault _ _⟩
      ir_shape
      rw [Ir.eval_const, hir]
      rfl
    | present val =>
      simp only [KayoProg.run_bind, KayoProg.run_pure] at hs
      cases hs
      refine ⟨1, .ok _, ?_, .value val⟩
      ir_shape
      rw [Ir.eval_const, hir]
      rfl

theorem lower_neg_inv {a : KExpr} (fa : FragExpr a)
    (hl : KayoProg.run (__kayo_body_lower_expr (.Neg a) ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c)) :
    (∃ n, a = .IntLit n ∧ c = __kayo_fn_num_node (__kayo_fn_literal_ty ctx.expected) (0 - n)) ∨
    (∃ t la, __kayo_fn_lower_expr_fuel l a ctx = .ok (.ok la) ∧ c = .Typed t (.Unary "Neg" la)) := by
  cases fa
  case int n =>
    left
    unfold __kayo_body_lower_expr at hl
    simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoProg.eval_kLift,
      KayoProg.eval_pure, checked_num_node_eq] at hl
    cases hl
    exact ⟨n, rfl, rfl⟩
  all_goals
    right
    unfold __kayo_body_lower_expr at hl
    simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoBody.err,
      KayoProg.eval_err, KayoProg.eval_pure, lower_expr_request_eval, KayoBody.lift,
      KayoProg.eval_lift, KayoProg.eval_kLift] at hl
    ocases hla : __kayo_fn_lower_expr_fuel l _ ctx at hl
    ocases1 hh : __kayo_fn_expected_or_inferred _ ctx at hl
    ocases1 hty : __kayo_fn_expr_ty _ ctx at hl
    cases hl
    exact ⟨_, _, rfl, rfl⟩

theorem neg_ok (ih : ExprOk k) {a : KExpr} (fa : FragExpr a)
    (hl : KayoProg.run (__kayo_body_lower_expr (.Neg a) ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.Neg a) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_eval_expr_eff at hs
  simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
  scases ha : __kayo_fn_eval_expr_eff_fuel k a w env effs at hs
  rcases lower_neg_inv fa hl with ⟨n, rfl, rfl⟩ | ⟨t, la, hla, rfl⟩
  · obtain ⟨k', rfl, ha⟩ := eval_expr_run ha
    cases ha
    cases hs
    refine ⟨1, _, ?_, .value (.int (0 - n))⟩
    rw [int_shape modes, Ir.eval_int, number_lower_signed]
  · cases modes with
    | unary _ _ ma =>
      obtain ⟨m1, r1, h1, s1⟩ := ih fa hla ma sim ha
      cases s1 with
      | value sv =>
        cases sv
        · cases hs
          exact ⟨m1 + 1, _, by
            ir_shape; exact Ir.eval_neg_invalid _ _ _ _ _ _ h1 (.inl rfl), .fault _ _⟩
        · cases hs
          exact ⟨m1 + 1, _, by
            ir_shape; exact Ir.eval_neg_invalid _ _ _ _ _ _ h1 (.inr (.inl ⟨_, rfl⟩)), .fault _ _⟩
        · simp only [KayoProg.run_bind, KayoProg.run_kLift, KayoProg.run_pure] at hs
          cases hs
          exact ⟨m1 + 1, _, by ir_shape; exact Ir.eval_neg_int _ _ _ _ _ _ h1, .value (.int _)⟩
        · cases hs
          exact ⟨m1 + 1, _, by
            ir_shape; exact Ir.eval_neg_invalid _ _ _ _ _ _ h1 (.inr (.inr ⟨_, rfl⟩)), .fault _ _⟩
      | fault code code' =>
        cases hs
        exact ⟨m1 + 1, _, by ir_shape; exact Ir.eval_unary_error _ _ _ _ _ _ _ h1, .fault _ _⟩

theorem at_ok (ih : ExprOk k) {a : KExpr} {n : Int} (lit : a = .IntLit n ∨ a = .Neg (.IntLit n))
    (hl : KayoProg.run (__kayo_body_lower_expr (.Inst [.Int] a) ctx)
      (runFuel kayo_lower_all_step l) = .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.Inst [.Int] a) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  have frag : FragExpr a := by
    rcases lit with rfl | rfl
    · exact .int n
    · exact .neg (.int n)
  unfold __kayo_body_lower_expr at hl
  simp only [KayoBody.finish, KayoProg.run_finish, lower_inst_request_eval] at hl
  ocases hi : __kayo_fn_lower_inst_fuel l [.Int] a ctx at hl
  cases hl
  cases l with
  | zero => cases hi
  | succ l' =>
    have hla : __kayo_fn_lower_expr_fuel l' a (__kayo_fn_expecting_ty ctx .Int) = .ok (.ok c) := by
      rw [lower_inst_succ] at hi
      unfold __kayo_body_lower_inst at hi
      rcases lit with rfl | rfl <;>
        simp only [KayoBody.finish, KayoProg.run_finish, lower_expr_request_eval] at hi <;>
        ocases he : __kayo_fn_lower_expr_fuel l' _ (__kayo_fn_expecting_ty ctx .Int) at hi <;>
        cases hi <;> rfl
    refine ih frag hla modes (sim.of_eq rfl rfl rfl) (effs := effs) ?_
    unfold __kayo_body_eval_expr_eff at hs
    rcases lit with rfl | rfl
    · have at_int : __kayo_fn_literal_at .Int (.IntLit n) = .ok (.IntLit n) := rfl
      simpa only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift, KayoProg.run_kLift,
        __kayo_fn_strip_inst, at_int, eval_expr_eff_request_run] using hs
    · have at_int : __kayo_fn_literal_at .Int (.Neg (.IntLit n)) = .ok (.Neg (.IntLit n)) := rfl
      simpa only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift, KayoProg.run_kLift,
        __kayo_fn_strip_inst, at_int, eval_expr_eff_request_run] using hs

theorem if_ok (ihe : ExprOk k) (ihb : BlockOk k) {cnd : KExpr} {t : KBlock} {f : Option KExpr}
    (fc : FragExpr cnd) (ft : FragBlock t) (ff : ∀ x, f = some x → FragExpr x)
    (hl : KayoProg.run (__kayo_body_lower_expr (.If (.Wrap cnd) t f) ctx)
      (runFuel kayo_lower_all_step l) = .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.If (.Wrap cnd) t f) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_lower_expr at hl
  simp only [KayoBody.finish, KayoProg.run_finish, lower_if_request_eval] at hl
  ocases hif : __kayo_fn_lower_if_fuel l (.If (.Wrap cnd) t f) cnd t f ctx at hl
  cases hl
  obtain ⟨l', hint, ty, lc, lt, lf, rfl, hlc, hlt, hlf, rfl⟩ := lower_if_inv hif
  cases modes with
  | ite _ mc mt mf =>
    unfold __kayo_body_eval_expr_eff at hs
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    scases hc : __kayo_fn_eval_expr_eff_fuel k cnd w env effs at hs
    obtain ⟨m1, r1, h1, s1⟩ := ihe fc hlc mc (sim.of_eq rfl rfl rfl) hc
    cases s1 with
    | value sv =>
      cases sv with
      | bool flag =>
        cases flag
        · cases f with
          | some x =>
            simp only [eval_expr_eff_request_run] at hs
            dsimp only at hlf
            obtain ⟨m2, r2, h2, s2⟩ := ihe (ff x rfl) hlf mf (sim.of_eq rfl rfl rfl) hs
            refine ⟨max m1 m2 + 1, r2, ?_, s2⟩
            ir_shape
            rw [Ir.eval_if, Ir.eval_stable (Nat.le_max_left m1 m2) h1]
            exact Ir.eval_stable (Nat.le_max_right m1 m2) h2
          | none =>
            simp only [KayoProg.run_pure] at hs
            cases hs
            dsimp only at hlf
            subst hlf
            refine ⟨m1 + 2, .ok .Unit, ?_, .value .unit⟩
            ir_shape
            rw [Ir.eval_if, Ir.eval_stable (Nat.le_succ m1) h1]
            exact Ir.eval_unit m1 _ _ _
        · simp only [eval_block_eff_request_run] at hs
          obtain ⟨m2, r2, h2, s2⟩ := ihb ft hlt mt (sim.of_eq rfl rfl rfl) hs
          refine ⟨max m1 m2 + 1, r2, ?_, s2⟩
          ir_shape
          rw [Ir.eval_if, Ir.eval_stable (Nat.le_max_left m1 m2) h1]
          exact Ir.eval_stable (Nat.le_max_right m1 m2) h2
      | _ =>
        cases hs
        exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_if, h1], .fault _ _⟩
    | fault code code' =>
      cases hs
      exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_if, h1], .fault _ _⟩

theorem block_expr_ok (ihb : BlockOk k) {b : KBlock} (fb : FragBlock b)
    (hl : KayoProg.run (__kayo_body_lower_expr (.Block b) ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.Block b) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_lower_expr at hl
  simp only [KayoBody.finish, KayoProg.run_finish, lower_block_request_eval] at hl
  ocases hb : __kayo_fn_lower_block_fuel l b ctx at hl
  cases hl
  unfold __kayo_body_eval_expr_eff at hs
  simp only [eval_block_eff_request_run] at hs
  exact ihb fb hb modes sim hs

theorem resolve_binding_direct {x : String} {ty : KType} {rhs : KExpr} (simple : simpleTy ty)
    (frhs : FragExpr rhs) (plain : direct rhs) (body : KExpr) (env : KayoMap String KVal) :
    __kayo_fn_resolve_binding (.Var x) (some ty) rhs body env = .ok rhs := by
  show KayoProg.run (KayoBody.lift (__kayo_fn_resolve_literals rhs (some ty))) _ = _
  rw [resolve_literals_direct simple frhs plain]
  rfl

theorem let_ok (ih : ExprOk k) {x : String} {ty : KType} {rhs : KExpr} {body : KExpr}
    (simple : simpleTy ty) (plain : direct rhs) (frhs : FragExpr rhs) (fbody : FragExpr body)
    (hl : KayoProg.run (__kayo_body_lower_expr (.Let (.Var x) (some ty) rhs body) ctx)
      (runFuel kayo_lower_all_step l) = .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_expr_eff (.Let (.Var x) (some ty) rhs body) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_lower_expr at hl
  simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoBody.err,
    KayoProg.eval_err, KayoProg.eval_pure, lower_let_head_request_eval, lower_expr_request_eval,
    KayoBody.lift, KayoProg.eval_lift] at hl
  ocases hh : __kayo_fn_lower_let_head_fuel l (.Var x) (some ty) rhs ctx at hl
  rename_i head
  obtain ⟨lp, lty, lrhs, c1⟩ := head
  dsimp only at hl
  ocases hb : __kayo_fn_lower_expr_fuel l body c1 at hl
  ocases1 hty : __kayo_fn_expr_ty ctx.expected ctx at hl
  cases hl
  obtain ⟨l', _, hr, hsig, hpat⟩ := lower_let_head_inv hh
  obtain ⟨hp, hvars, hnext, hconsts⟩ := lower_pattern_var hpat
  obtain ⟨atom, hatom, atoms⟩ := sig_ty_simple ctx.env.nat_bounds simple
  dsimp only at hr hsig hp hvars hnext hconsts
  rw [hatom] at hsig
  cases hsig
  subst hp
  cases modes with
  | bind _ _ _ mr mb =>
    unfold __kayo_body_eval_expr_eff at hs
    simp only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift,
      resolve_binding_direct simple frhs plain, eval_expr_eff_request_run] at hs
    scases ha : __kayo_fn_eval_expr_eff_fuel k rhs w env effs at hs
    obtain ⟨m1, r1, h1, s1⟩ := ih frhs hr mr (sim.of_eq rfl rfl rfl) ha
    cases s1 with
    | fault code code' =>
      cases hs
      exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_let, h1], .fault _ _⟩
    | value sv =>
      simp only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift, coerce_simple simple sv,
        match_var, eval_expr_eff_request_run] at hs
      obtain ⟨m2, r2, h2, s2⟩ := ih fbody hb mb (sim.bind sv hvars hnext hconsts) hs
      refine ⟨max m1 m2 + 1, r2, ?_, s2⟩
      ir_shape
      rw [Ir.eval_let, Ir.eval_stable (Nat.le_max_left m1 m2) h1]
      simp only [annotate_simple atoms sv, Ir.accepts_bind]
      exact Ir.eval_stable (Nat.le_max_right m1 m2) h2

theorem let_stmt_ok (ih : ExprOk k) (ihb : BlockOk k) {x : String} {ty : KType} {rhs : KExpr} {rest : KBlock}
    (simple : simpleTy ty) (plain : direct rhs) (frhs : FragExpr rhs) (fbody : FragBlock rest)
    (hl : KayoProg.run (__kayo_body_lower_block (.StmtSeq (.Let (.Var x) (some ty) rhs) rest) ctx)
      (runFuel kayo_lower_all_step l) = .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_block_eff (.StmtSeq (.Let (.Var x) (some ty) rhs) rest) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_lower_block at hl
  simp only [KayoBody.finish, KayoProg.run_finish, KayoProg.eval_bind_op, KayoBody.err,
    KayoProg.eval_err, KayoProg.eval_pure, lower_let_head_request_eval, lower_expr_request_eval, lower_block_request_eval,
    KayoBody.lift, KayoProg.eval_lift] at hl
  ocases hh : __kayo_fn_lower_let_head_fuel l (.Var x) (some ty) rhs ctx at hl
  rename_i head
  obtain ⟨lp, lty, lrhs, c1⟩ := head
  dsimp only at hl
  ocases hb : __kayo_fn_lower_block_fuel l rest c1 at hl
  ocases1 hty : __kayo_fn_expr_ty ctx.expected ctx at hl
  cases hl
  obtain ⟨l', _, hr, hsig, hpat⟩ := lower_let_head_inv hh
  obtain ⟨hp, hvars, hnext, hconsts⟩ := lower_pattern_var hpat
  obtain ⟨atom, hatom, atoms⟩ := sig_ty_simple ctx.env.nat_bounds simple
  dsimp only at hr hsig hp hvars hnext hconsts
  rw [hatom] at hsig
  cases hsig
  subst hp
  cases modes with
  | bind _ _ _ mr mb =>
    unfold __kayo_body_eval_block_eff at hs
    simp only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift,
      resolve_binding_direct simple frhs plain, eval_expr_eff_request_run] at hs
    scases ha : __kayo_fn_eval_expr_eff_fuel k rhs w env effs at hs
    obtain ⟨m1, r1, h1, s1⟩ := ih frhs hr mr (sim.of_eq rfl rfl rfl) ha
    cases s1 with
    | fault code code' =>
      cases hs
      exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_let, h1], .fault _ _⟩
    | value sv =>
      simp only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift, coerce_simple simple sv,
        match_var, eval_block_eff_request_run] at hs
      obtain ⟨m2, r2, h2, s2⟩ := ihb fbody hb mb (sim.bind sv hvars hnext hconsts) hs
      refine ⟨max m1 m2 + 1, r2, ?_, s2⟩
      ir_shape
      rw [Ir.eval_let, Ir.eval_stable (Nat.le_max_left m1 m2) h1]
      simp only [annotate_simple atoms sv, Ir.accepts_bind]
      exact Ir.eval_stable (Nat.le_max_right m1 m2) h2

theorem empty_ok
    (hl : KayoProg.run (__kayo_body_lower_block .Empty ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (hs : KayoProg.run (__kayo_body_eval_block_eff .Empty w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  cases hl
  cases hs
  exact ⟨1, _, Ir.eval_unit 0 _ _ _, .value .unit⟩

theorem tail_ok (ih : ExprOk k) {e : KExpr} (fe : FragExpr e)
    (hl : KayoProg.run (__kayo_body_lower_block (.Tail e) ctx) (runFuel kayo_lower_all_step l) =
      .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_block_eff (.Tail e) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  unfold __kayo_body_lower_block at hl
  simp only [KayoBody.finish, KayoProg.run_finish, lower_expr_request_eval] at hl
  ocases he : __kayo_fn_lower_expr_fuel l e ctx at hl
  cases hl
  unfold __kayo_body_eval_block_eff at hs
  simp only [eval_expr_eff_request_run] at hs
  exact ih fe he modes sim hs

theorem seq_ok (ih : ExprOk k) (ihb : BlockOk k) {e : KExpr} {rest : KBlock}
    (fe : FragExpr e) (fr : FragBlock rest)
    (hl : KayoProg.run (__kayo_body_lower_block (.ExprSeq e rest) ctx)
      (runFuel kayo_lower_all_step l) = .ok (.ok c))
    (modes : IntModes c) (sim : SimEnv ctx w env iw ienv)
    (hs : KayoProg.run (__kayo_body_eval_block_eff (.ExprSeq e rest) w env effs)
      (runFuel kayo_apply_rule_writes_eff_step k) = .ok out) :
    IrEvals c ienv iw out.1 := by
  obtain ⟨ty, le, lr, hle, hlr, rfl⟩ := lower_seq_inv hl
  cases modes with
  | bind _ _ _ me mr =>
    unfold __kayo_body_eval_block_eff at hs
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    scases ha : __kayo_fn_eval_expr_eff_fuel k e w env effs at hs
    obtain ⟨m1, r1, h1, s1⟩ := ih fe hle me (sim.of_eq rfl rfl rfl) ha
    cases s1 with
    | fault code code' =>
      cases hs
      exact ⟨m1 + 1, _, by ir_shape; rw [Ir.eval_let, h1], .fault _ _⟩
    | value sv =>
      simp only [eval_block_eff_request_run] at hs
      obtain ⟨m2, r2, h2, s2⟩ := ihb fr hlr mr sim hs
      refine ⟨max m1 m2 + 1, r2, ?_, s2⟩
      ir_shape
      rw [Ir.eval_let, Ir.eval_stable (Nat.le_max_left m1 m2) h1]
      simp only [Ir.annotate_unknown, Ir.accepts_wild]
      exact Ir.eval_stable (Nat.le_max_right m1 m2) h2

end Cases

macro "lower_request " h:ident " via " req:ident " as " hreq:ident " on " t:term : tactic =>
  `(tactic| (unfold __kayo_body_lower_expr at $h:ident
             simp only [KayoBody.finish, KayoProg.run_finish, $req:ident] at $h:ident
             ocases $hreq:ident : $t at $h:ident
             cases $h:ident))

macro "binary_request " h:ident hs:ident " via " req:ident " as " hreq:ident " on " t:term : tactic =>
  `(tactic| (lower_request $h:ident via $req:ident as $hreq:ident on $t
             unfold __kayo_body_eval_expr_eff at $hs:ident
             simp only [eval_bin_eff_request_run] at $hs:ident))

theorem all_ok (n : Nat) : ExprOk n ∧ BlockOk n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro e frag lf ctx c lowered modes w env iw ienv sim effs out evaled
      obtain ⟨l, _, hl⟩ := lower_expr_run lowered
      obtain ⟨k, rfl, hs⟩ := eval_expr_run evaled
      have ihe : ExprOk k := (ih k (Nat.lt_succ_self k)).1
      have ihb : BlockOk k := (ih k (Nat.lt_succ_self k)).2
      have below : ∀ m, m < k → ExprOk m := fun m lt => (ih m (Nat.lt_succ_of_lt lt)).1
      cases frag with
      | unit => exact unit_ok hl hs
      | boolTrue => exact true_ok hl hs
      | boolFalse => exact false_ok hl hs
      | str s => exact str_ok hl hs
      | int n => exact int_ok hl modes hs
      | intAt n => exact at_ok ihe (.inl rfl) hl modes sim hs
      | negAt n => exact at_ok ihe (.inr rfl) hl modes sim hs
      | var x => exact var_ok hl sim hs
      | not fa => exact not_ok ihe fa hl modes sim hs
      | neg fa => exact neg_ok ihe fa hl modes sim hs
      | and fa fb => exact and_ok ihe fa fb hl modes sim hs
      | or fa fb => exact or_ok ihe fa fb hl modes sim hs
      | implies fa fb => exact implies_ok ihe fa fb hl modes sim hs
      | @add a b fa fb =>
        binary_request hl hs via lower_arith_request_eval as hreq on __kayo_fn_lower_arith_fuel l "Add" a b ctx
        exact arith_ok below (by simp [arithPairs]) fa fb hreq modes sim hs
      | @sub a b fa fb =>
        binary_request hl hs via lower_arith_request_eval as hreq on __kayo_fn_lower_arith_fuel l "Sub" a b ctx
        exact arith_ok below (by simp [arithPairs]) fa fb hreq modes sim hs
      | @mul a b fa fb =>
        binary_request hl hs via lower_arith_request_eval as hreq on __kayo_fn_lower_arith_fuel l "Mul" a b ctx
        exact arith_ok below (by simp [arithPairs]) fa fb hreq modes sim hs
      | @div a b fa fb =>
        binary_request hl hs via lower_arith_request_eval as hreq on __kayo_fn_lower_arith_fuel l "Div" a b ctx
        exact arith_ok below (by simp [arithPairs]) fa fb hreq modes sim hs
      | @rem a b fa fb =>
        binary_request hl hs via lower_arith_request_eval as hreq on __kayo_fn_lower_arith_fuel l "Rem" a b ctx
        exact arith_ok below (by simp [arithPairs]) fa fb hreq modes sim hs
      | @eq a b fa fb =>
        lower_request hl via lower_compare_request_eval as hreq on
          __kayo_fn_lower_compare_fuel l "Eq" a b ctx
        exact equality_ok ihe (.inl ⟨rfl, rfl⟩) fa fb hreq modes sim hs
      | @ne a b fa fb =>
        lower_request hl via lower_compare_request_eval as hreq on
          __kayo_fn_lower_compare_fuel l "Ne" a b ctx
        exact equality_ok ihe (.inr ⟨rfl, rfl⟩) fa fb hreq modes sim hs
      | @lt a b fa fb =>
        binary_request hl hs via lower_compare_request_eval as hreq on
          __kayo_fn_lower_compare_fuel l "Lt" a b ctx
        exact compare_ok below (by simp [comparePairs]) fa fb hreq modes sim hs
      | @le a b fa fb =>
        binary_request hl hs via lower_compare_request_eval as hreq on
          __kayo_fn_lower_compare_fuel l "Le" a b ctx
        exact compare_ok below (by simp [comparePairs]) fa fb hreq modes sim hs
      | @gt a b fa fb =>
        binary_request hl hs via lower_compare_request_eval as hreq on
          __kayo_fn_lower_compare_fuel l "Gt" a b ctx
        exact compare_ok below (by simp [comparePairs]) fa fb hreq modes sim hs
      | @ge a b fa fb =>
        binary_request hl hs via lower_compare_request_eval as hreq on
          __kayo_fn_lower_compare_fuel l "Ge" a b ctx
        exact compare_ok below (by simp [comparePairs]) fa fb hreq modes sim hs
      | ite fc ft ff =>
        exact if_ok ihe ihb fc ft (fun x eq => by cases eq; exact ff) hl modes sim hs
      | iteUnit fc ft => exact if_ok ihe ihb fc ft (fun x eq => by cases eq) hl modes sim hs
      | block fb => exact block_expr_ok ihb fb hl modes sim hs
      | letIn simple plain frhs fbody => exact let_ok ihe simple plain frhs fbody hl modes sim hs
    · intro b frag lf ctx c lowered modes w env iw ienv sim effs out evaled
      obtain ⟨l, _, hl⟩ := lower_block_run lowered
      obtain ⟨k, rfl, hs⟩ := eval_block_run evaled
      have ihe : ExprOk k := (ih k (Nat.lt_succ_self k)).1
      have ihb : BlockOk k := (ih k (Nat.lt_succ_self k)).2
      cases frag with
      | empty => exact empty_ok hl hs
      | tail fe => exact tail_ok ihe fe hl modes sim hs
      | seq fe fr => exact seq_ok ihe ihb fe fr hl modes sim hs
      | stmt fe fr => exact seq_ok ihe ihb fe fr hl modes sim hs
      | discard fe fr => exact seq_ok ihe ihb fe fr hl modes sim hs
      | letStmt simple plain frhs fr =>
        exact let_stmt_ok ihe ihb simple plain frhs fr hl modes sim hs

def IrAgrees (x : IrSpec.CoreExpr) (ienv : IrSpec.Env) (iw : IrSpec.World) (flow : EvalFlow) : Prop :=
  ∃ m, ∀ m', m ≤ m' → ∃ r, IrSpec.__kayo_fn_eval_fuel m' x ienv iw = .ok r ∧ SimFlow flow r

theorem IrEvals.agrees {x : IrSpec.CoreExpr} {ienv : IrSpec.Env} {iw : IrSpec.World}
    {flow : EvalFlow} (h : IrEvals x ienv iw flow) : IrAgrees x ienv iw flow := by
  obtain ⟨m, r, eval, sim⟩ := h
  exact ⟨m, fun m' le => ⟨r, Ir.eval_stable le eval, sim⟩⟩

theorem lower_expr_preserves_eval {e : KExpr} (frag : FragExpr e)
    {lf n : Nat} {ctx : LowerCtx} {c : CoreExpr} {w : EvalWorld} {env effs : KayoMap String KVal}
    {iw : IrSpec.World} {ienv : IrSpec.Env} {out : EvalFlow × KayoMap String KVal}
    (lowered : __kayo_fn_lower_expr_fuel lf e ctx = .ok (.ok c)) (modes : IntModes c)
    (sim : SimEnv ctx w env iw ienv)
    (evaled : __kayo_fn_eval_expr_eff_fuel n e w env effs = .ok out) :
    IrAgrees c ienv iw out.1 :=
  ((all_ok n).1 frag lowered modes sim evaled).agrees

theorem lower_block_preserves_eval {b : KBlock} (frag : FragBlock b)
    {lf n : Nat} {ctx : LowerCtx} {c : CoreExpr} {w : EvalWorld} {env effs : KayoMap String KVal}
    {iw : IrSpec.World} {ienv : IrSpec.Env} {out : EvalFlow × KayoMap String KVal}
    (lowered : __kayo_fn_lower_block_fuel lf b ctx = .ok (.ok c)) (modes : IntModes c)
    (sim : SimEnv ctx w env iw ienv)
    (evaled : __kayo_fn_eval_block_eff_fuel n b w env effs = .ok out) :
    IrAgrees c ienv iw out.1 :=
  ((all_ok n).2 frag lowered modes sim evaled).agrees

theorem lower_expr_preserves_default_eval {e : KExpr} (frag : FragExpr e)
    {ctx : LowerCtx} {c : CoreExpr} {w : EvalWorld} {env effs : KayoMap String KVal}
    {iw : IrSpec.World} {ienv : IrSpec.Env} {out : EvalFlow × KayoMap String KVal}
    (lowered : __kayo_fn_lower_expr e ctx = .ok (.ok c)) (modes : IntModes c)
    (sim : SimEnv ctx w env iw ienv)
    (evaled : __kayo_fn_eval_expr_eff e w env effs = .ok out) :
    IrAgrees c ienv iw out.1 :=
  lower_expr_preserves_eval frag lowered modes sim evaled

theorem SimFlow.value_eq {v : KVal} {r : Except IrSpec.Exit IrSpec.CoreVal}
    (h : SimFlow (.Ok v) r) : ∃ v', r = .ok v' ∧ SimVal v v' := by
  cases h with
  | value sim => exact ⟨_, rfl, sim⟩

theorem SimFlow.fault_eq {code : String} {r : Except IrSpec.Exit IrSpec.CoreVal}
    (h : SimFlow (.Refused code) r) : ∃ code', r = .error (.Fault code') := by
  cases h with
  | fault _ code' => exact ⟨code', rfl⟩

theorem SimVal.num_mode {v : KVal} {mode : String} {n : Int} (h : SimVal v (.Num mode n)) :
    mode = "Int" := by
  cases h
  rfl

theorem SimVal.unique {v : KVal} {a b : IrSpec.CoreVal} (ha : SimVal v a) (hb : SimVal v b) :
    a = b := by
  cases ha <;> cases hb <;> rfl

def evalLowered (checked : KChecked) : Outcome (Except String String) := do
  match ← __kayo_fn_lower_program_typed checked with
  | .ok p => IrSpec.__kayo_fn_eval_program p
  | .error e => pure (.error e)

theorem lowering_refusal_propagates {checked : KChecked} {e : String}
    (h : __kayo_fn_lower_program_typed checked = .ok (.error e)) :
    evalLowered checked = .ok (.error e) := by
  rw [evalLowered, h]
  rfl

namespace Examples

def ctx : LowerCtx :=
  { vars := .empty, next_id := 0, consts := .empty,
    env := emptyCheckEnv, expected := none }

/-- A program whose only test binds a hook, which the lowering refuses. -/
def hookBinding : KChecked :=
  { prog := .Program [] [.Test "t" (some (.With [.Bind "H" "h" [] .Unit])) (.Tail .Unit)]
    env := emptyCheckEnv }

theorem hookBinding_refused :
    __kayo_fn_lower_program_typed hookBinding = .ok (.error "unsupported:test-hook-binds") := rfl

example : evalLowered hookBinding = .ok (.error "unsupported:test-hook-binds") :=
  lowering_refusal_propagates hookBinding_refused

def world : IrSpec.World := { constants := .empty, functions := .empty, hooks := [], decls := [] }

abbrev env : IrSpec.Env := IrSpec.__kayo_fn_empty_env

abbrev source (e : KExpr) : Outcome (EvalFlow × KayoMap String KVal) :=
  __kayo_fn_eval_expr_eff_fuel 8 e __kayo_fn_empty_eval_world .empty .empty

abbrev target (c : CoreExpr) : Outcome (Except IrSpec.Exit IrSpec.CoreVal) :=
  IrSpec.__kayo_fn_eval_fuel 8 c env world

theorem sim : SimEnv ctx __kayo_fn_empty_eval_world .empty world env :=
  ⟨fun _ _ h => (by cases h), fun _ _ => rfl, fun _ _ h => (by cases h)⟩

macro "int_modes" : tactic =>
  `(tactic| repeat first
    | exact .num _ rfl
    | refine .binary _ _ (by decide) ?_ ?_
    | refine .unary _ _ ?_
    | refine .ite _ ?_ ?_ ?_
    | refine .bind _ _ _ ?_ ?_
    | constructor)

theorem disagrees {x : IrSpec.CoreExpr} {flow : EvalFlow} {r : Except IrSpec.Exit IrSpec.CoreVal}
    (eval : IrSpec.__kayo_fn_eval_fuel 8 x env world = .ok r) (differ : ¬ SimFlow flow r) :
    ¬ IrAgrees x env world flow := by
  intro ⟨m, agrees⟩
  obtain ⟨r', eval', sim⟩ := agrees (max m 8) (Nat.le_max_left m 8)
  rw [Ir.eval_stable (Nat.le_max_right m 8) eval] at eval'
  cases eval'
  exact differ sim

def int (n : Int) : KExpr := .Inst [.Int] (.IntLit n)

def ifSum : KExpr :=
  .If (.Wrap (.Lt (int 1) (int 2))) (.Tail (.Add (int 1) (int 2))) (some (int 0))

example : __kayo_fn_verify_expr ctx.env.typing ifSum none = .ok (.ok .Int) := rfl

example : ∃ c effs, __kayo_fn_lower_expr_fuel 8 ifSum ctx = .ok (.ok c) ∧
    source ifSum = .ok (.Ok (.Int .Int 3), effs) ∧ target c = .ok (.ok (.Num "Int" 3)) :=
  ⟨_, _, rfl, rfl, rfl⟩

example : ∃ c, __kayo_fn_lower_expr_fuel 8 ifSum ctx = .ok (.ok c) ∧
    IrAgrees c env world (.Ok (.Int .Int 3)) := by
  obtain ⟨c, lowered, modes⟩ :
      ∃ c, __kayo_fn_lower_expr_fuel 8 ifSum ctx = .ok (.ok c) ∧ IntModes c :=
    ⟨_, rfl, by int_modes⟩
  have frag : FragExpr ifSum :=
    (.ite (.lt (.intAt 1) (.intAt 2)) (.tail (.add (.intAt 1) (.intAt 2))) (.intAt 0))
  exact ⟨c, lowered, lower_expr_preserves_eval (out := (.Ok (.Int .Int 3), _)) frag lowered modes sim
    (rfl : source ifSum = _)⟩

def letProduct : KExpr :=
  .Let (.Var "x") (some .Int) (.IntLit 5) (.Mul (.Var "x") (.Neg (.IntLit 2)))

example : ∃ c effs, __kayo_fn_lower_expr_fuel 8 letProduct ctx = .ok (.ok c) ∧
    source letProduct = .ok (.Ok (.Int .Int (-10)), effs) ∧
    target c = .ok (.ok (.Num "Int" (-10))) :=
  ⟨_, _, rfl, rfl, rfl⟩

example : ∃ c, __kayo_fn_lower_expr_fuel 8 letProduct ctx = .ok (.ok c) ∧
    IrAgrees c env world (.Ok (.Int .Int (-10))) := by
  obtain ⟨c, lowered, modes⟩ :
      ∃ c, __kayo_fn_lower_expr_fuel 8 letProduct ctx = .ok (.ok c) ∧ IntModes c :=
    ⟨_, rfl, by int_modes⟩
  have frag : FragExpr letProduct :=
    (.letIn (.inl rfl) ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩ (.int 5) (.mul (.var "x") (.neg (.int 2))))
  exact ⟨c, lowered, lower_expr_preserves_eval (out := (.Ok (.Int .Int (-10)), _)) frag lowered modes sim
    (rfl : source letProduct = _)⟩

def notOne : KExpr := .Not (.IntLit 1)

example : ∃ c effs, __kayo_fn_lower_expr_fuel 8 notOne ctx = .ok (.ok c) ∧
    source notOne = .ok (.Refused "not-non-bool", effs) ∧
    target c = .ok (.error (.Fault "invalid-unary")) :=
  ⟨_, _, rfl, rfl, rfl⟩

example : ∃ c, __kayo_fn_lower_expr_fuel 8 notOne ctx = .ok (.ok c) ∧
    IrAgrees c env world (.Refused "not-non-bool") := by
  obtain ⟨c, lowered, modes⟩ :
      ∃ c, __kayo_fn_lower_expr_fuel 8 notOne ctx = .ok (.ok c) ∧ IntModes c :=
    ⟨_, rfl, by int_modes⟩
  have frag : FragExpr notOne :=
    (.not (.int 1))
  exact ⟨c, lowered, lower_expr_preserves_eval (out := (.Refused "not-non-bool", _)) frag lowered modes sim
    (rfl : source notOne = _)⟩

example : ∃ message, __kayo_fn_lower_expr_fuel 8 (.Var "missing") ctx = .ok (.error message) :=
  ⟨_, rfl⟩

def wideByte : KExpr := .FixedLit .U8 300

example : ¬ FragExpr wideByte := fun frag => by cases frag

example : ∃ c code effs v, __kayo_fn_lower_expr_fuel 8 wideByte ctx = .ok (.ok c) ∧
    source wideByte = .ok (.Refused code, effs) ∧ target c = .ok (.ok v) ∧
    ¬ IrAgrees c env world (.Refused code) :=
  ⟨_, _, _, _, rfl, rfl, rfl, disagrees rfl (fun sim => (by cases sim))⟩

def byteCtx : LowerCtx := { ctx with expected := some .U8 }

example : ∃ c effs v, __kayo_fn_lower_expr_fuel 8 (.IntLit 300) byteCtx = .ok (.ok c) ∧
    ¬ IntModes c ∧ source (.IntLit 300) = .ok (.Ok (.Int .Int 300), effs) ∧
    target c = .ok (.ok v) ∧ ¬ IrAgrees c env world (.Ok (.Int .Int 300)) :=
  ⟨_, _, _, rfl, fun modes => (by cases modes with | num _ ty => simp at ty), rfl, rfl,
    disagrees rfl (fun sim => (by cases sim with | value val => exact absurd val.num_mode (by decide)))⟩

example : ¬ SimVal (.Int .Int 1) (.Num "Int" 2) := fun sim => by cases sim

example : ¬ SimVal (.Int .U8 1) (.Num "Int" 1) := fun sim => by cases sim

example : ¬ SimVal (.Bool true) (.Num "Int" 1) := fun sim => by cases sim

example : ¬ SimFlow (.Ok .Unit) (.error (.Fault "unbound-var")) := fun sim => by cases sim

example : ¬ SimFlow .PropNone (.ok .Unit) := fun sim => by cases sim

end Examples

/--
info: 'KayoLangProofs.Lowering.lower_expr_preserves_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lower_expr_preserves_eval

/--
info: 'KayoLangProofs.Lowering.lower_block_preserves_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lower_block_preserves_eval

/--
info: 'KayoLangProofs.Lowering.lower_expr_preserves_default_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lower_expr_preserves_default_eval

/--
info: 'KayoLangProofs.Lowering.lowering_refusal_propagates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lowering_refusal_propagates

end KayoLangProofs.Lowering
