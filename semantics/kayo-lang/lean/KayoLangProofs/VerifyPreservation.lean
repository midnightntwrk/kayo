import KayoLangProofs.VerifySoundness
import KayoLangProofs.Lowering

/-!
Verified expressions evaluate to values of their verified type, on `Lowering.FragExpr` and
`Lowering.FragBlock`.

`verify_expr` rejects an integer literal that carries no type, so that form holds vacuously.
-/

open KayoSpec
open KayoLangProofs.VerifySoundness
open KayoLangProofs.Lowering (FragExpr FragBlock simpleTy direct SimVal)
namespace KayoLangProofs.VerifyPreservation

/-- The scope is reachable and binds well-formed types. -/
structure Scoped (env : VerifyEnv) : Prop where
  live : env.dead = false
  wf : ∀ x t, env.vars.get x = some t → WfTy t

/-- Every variable the scope types evaluates, when bound or constant, to a value of that type. -/
structure EnvHasTy (env : VerifyEnv) (w : EvalWorld) (venv : KayoMap String KVal) : Prop where
  scope : Scoped env
  typed : ∀ x t v, env.vars.get x = some t → __kayo_fn_lookup_var x w venv = some v →
    HasTy env.machine_states v t

def ExprOk (e : KExpr) : Prop :=
  (∀ env, __kayo_fn_narrow env e = .ok (.empty, .empty)) ∧
  ∀ {env : VerifyEnv} {want : Option KType} {t : KType},
    __kayo_fn_verify_expr env e want = .ok (.ok t) → Scoped env →
    WfTy t ∧ ∀ {n : Nat} {w : EvalWorld} {venv effs effs' : KayoMap String KVal} {v : KVal},
      EnvHasTy env w venv → __kayo_fn_eval_expr_eff_fuel n e w venv effs = .ok (.Ok v, effs') →
      HasTy env.machine_states v t

def BlockOk (b : KBlock) : Prop :=
  ∀ {env : VerifyEnv} {want : Option KType} {t : KType},
    __kayo_fn_verify_block env b want = .ok (.ok t) → Scoped env →
    WfTy t ∧ ∀ {n : Nat} {w : EvalWorld} {venv effs effs' : KayoMap String KVal} {v : KVal},
      EnvHasTy env w venv → __kayo_fn_eval_block_eff_fuel n b w venv effs = .ok (.Ok v, effs') →
      HasTy env.machine_states v t

section Verifier

variable {α β : Type}

theorem finished {x : KayoErr String (Except String α)} {a : α}
    (h : kayoFinishErr x = .ok (.ok a)) : x = .ok (.ok a) := by
  rcases (kayoFinishErr_eq_ok_iff x (.ok a)).mp h with e | ⟨_, _, e⟩
  · exact e
  · cases e

theorem bound {x : KayoErr String α} {f : α → KayoErr String β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  (KayoErr.bind_eq_ok_iff x f _).mp h

theorem expect_ok {env : VerifyEnv} {t u : KType} {want : Option KType}
    (h : __kayo_fn_expect env t want = .ok (.ok u)) : u = t := by
  cases want with
  | none =>
    cases h
    rfl
  | some w =>
    obtain ⟨b, -, r⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
    cases b <;> cases r
    rfl

theorem held {flag : Bool} {u : Unit}
    (h : (pure (__kayo_fn_holds flag) >>= kayoUnwrapErr : KayoErr String Unit) = .ok u) :
    flag = true := by
  cases flag
  · cases h
  · rfl

theorem where_true_plain {env : VerifyEnv} {e : KExpr}
    (plain : ∀ env, __kayo_fn_narrow env e = .ok (.empty, .empty)) :
    __kayo_fn_where_true env e = .ok env := by
  simp only [__kayo_fn_where_true, plain]
  rfl

theorem where_false_plain {env : VerifyEnv} {e : KExpr}
    (plain : ∀ env, __kayo_fn_narrow env e = .ok (.empty, .empty)) :
    __kayo_fn_where_false env e = .ok env := by
  simp only [__kayo_fn_where_false, plain]
  rfl

theorem scoped_ok {r : KayoRes VerifyEnv} {f : VerifyEnv → KayoRes (Except String α)} {a : α}
    (h : ((do let s ← KayoLift.kLift r; KayoLift.kLift (f s)) >>= kayoUnwrapErr :
      KayoErr String α) = .ok a) : ∃ s, r = .ok s ∧ f s = .ok (.ok a) := by
  obtain ⟨tr, inner, un⟩ := bound h
  obtain ⟨s, hr, hf⟩ := bound inner
  cases (kayoUnwrapErr_eq_ok_iff tr a).mp un
  exact ⟨s, lifted_ok hr, lifted_ok hf⟩

theorem reached_live {env : VerifyEnv} (live : env.dead = false) (t : KType) :
    __kayo_fn_reached_type env t = .ok t := by
  simp [__kayo_fn_reached_type, live]

theorem joined_ok {env : VerifyEnv} {t u j : KType} {want : Option KType}
    (h : __kayo_fn_joined_m6verify env t u want = .ok (.ok j)) :
    __kayo_fn_ty_join env.machine_states t u = .ok (some j) := by
  obtain ⟨x, found, expected⟩ := bound (finished h)
  cases expect_ok (lifted_ok expected)
  obtain ⟨tr, joined, un⟩ := bound found
  obtain ⟨o, hj, e⟩ := bound joined
  cases e
  cases o with
  | none => cases un
  | some y =>
    cases un
    exact lifted_ok hj

theorem pat_scope_var {env scope : VerifyEnv} {x : String} {ty : KType} (simple : simpleTy ty)
    (live : env.dead = false) (h : __kayo_fn_pat_scope env (.Var x) ty = .ok (.ok scope)) :
    scope = { env with vars := env.vars.insert x ty } := by
  obtain ⟨vars, bounds, generics, structs, kinds, variants, fns, ops, machines, rules,
    machine_states, hosts, abis, param_abis, events, tapes_groups, tokens_groups, effect_scope,
    fn_ret, callback_ret, in_rule, prunes, dead, machine, entries⟩ := env
  cases live
  rcases simple with rfl | rfl | rfl | rfl <;> cases h <;> rfl

end Verifier

section Values

variable {ms : States}

theorem bool_val {v : KVal} (h : HasTy ms v .Bool) : ∃ flag, v = .Bool flag := by
  cases h <;> first | exact ⟨_, rfl⟩ | exact absurd ‹Names _ _› id

theorem simple_val {ty : KType} {v : KVal} (simple : simpleTy ty) (h : HasTy ms v ty) :
    ∃ v', SimVal v v' := by
  rcases simple with rfl | rfl | rfl | rfl <;> cases h <;>
    first
      | exact ⟨_, .int _⟩ | exact ⟨_, .bool _⟩ | exact ⟨_, .str _⟩ | exact ⟨_, .unit⟩
      | exact absurd ‹Names _ _› id

theorem simple_wf {ty : KType} (simple : simpleTy ty) : WfTy ty := by
  rcases simple with rfl | rfl | rfl | rfl <;> trivial

def widthTy : KWidth → KType
  | .U8 => .U8
  | .U16 => .U16
  | .U32 => .U32
  | .U64 => .U64
  | .I64 => .I64
  | .U256 => .U256
  | .Int => .Int

theorem checked_int_ty {w : KWidth} {n : Int} {v : KVal}
    (h : __kayo_checked_checked_int w n = .ok (.ok v)) : HasTy ms v (widthTy w) := by
  cases w <;> simp only [__kayo_checked_checked_int] at h
  case I64 =>
    obtain ⟨_, -, h⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
    split at h
    · cases h
    · split at h <;> cases h
      exact .i64 n
  case Int =>
    cases h
    exact .int n
  case U256 =>
    split at h
    · split at h <;> cases h
      exact .wide _
    · cases h
  all_goals
    split at h
    · cases h
    · split at h <;> cases h
      first | exact .u8 n | exact .u16 n | exact .u32 n | exact .u64 n

theorem merge_same (w : KWidth) : __kayo_fn_merge_widths w w = w := by
  cases w <;> rfl

theorem wrapped {r : Except String KVal} {v : KVal}
    (h : __kayo_fn_wrap_res_flow r = .Ok v) : r = .ok v := by
  cases r <;> cases h
  rfl

inductive ArithOp : String → Prop
  | add : ArithOp "+"
  | sub : ArithOp "-"
  | mul : ArithOp "*"
  | div : ArithOp "/"
  | rem : ArithOp "%"

theorem int_arith {op : String} (hop : ArithOp op) {w : KWidth} {x y : Int}
    {v : KVal} (h : __kayo_checked_eval_bin_arith op (.Int w x) (.Int w y) = .ok (.Ok v)) :
    HasTy ms v (widthTy w) := by
  cases hop <;>
    simp [__kayo_checked_eval_bin_arith, merge_same, __kayo_checked_checked_mul_int] at h
  all_goals
    obtain ⟨r, hr, e⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
    cases wrapped (KayoRes.ok.inj e)
    first | exact checked_int_ty hr | skip
  all_goals
    first | unfold __kayo_checked_checked_div at hr | unfold __kayo_checked_checked_rem at hr
    split at hr
    · cases hr
    · obtain ⟨_, -, checked⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp hr
      exact checked_int_ty checked

theorem int_cmp {op : String} (hop : op = "<" ∨ op = "<=" ∨ op = ">" ∨ op = ">=") {w : KWidth}
    {x y : Int} {v : KVal}
    (h : __kayo_checked_eval_bin_arith op (.Int w x) (.Int w y) = .ok (.Ok v)) :
    ∃ flag, v = .Bool flag := by
  rcases hop with rfl | rfl | rfl | rfl <;> simp [__kayo_checked_eval_bin_arith] at h <;>
    exact ⟨_, h.symm⟩

theorem arith_ty {op : String} (hop : ArithOp op) {t : KType} {a b v : KVal}
    (num : __kayo_fn_is_number t = true) (ha : HasTy ms a t) (hb : HasTy ms b t)
    (h : __kayo_checked_eval_bin_arith op a b = .ok (.Ok v)) : HasTy ms v t := by
  cases t <;> first | (cases num; done) | skip
  all_goals cases ha <;> first | exact absurd ‹Names _ _› id | skip
  all_goals cases hb <;> first | exact absurd ‹Names _ _› id | skip
  all_goals first | exact int_arith hop h | skip
  all_goals
    cases hop <;>
      simp [__kayo_checked_eval_bin_arith, __kayo_fn_eval_u256_binop, __kayo_fn_eval_f32_binop,
        __kayo_fn_eval_f64_binop] at h
  all_goals first
    | (split at h <;> cases h
       exact .wide _)
    | (subst h
       first | exact .f32 _ | exact .f64 _)

theorem cmp_ty {op : String} (hop : op = "<" ∨ op = "<=" ∨ op = ">" ∨ op = ">=") {t : KType}
    {a b v : KVal} (num : __kayo_fn_is_number t = true) (ha : HasTy ms a t) (hb : HasTy ms b t)
    (h : __kayo_checked_eval_bin_arith op a b = .ok (.Ok v)) : ∃ flag, v = .Bool flag := by
  cases t <;> first | (cases num; done) | skip
  all_goals cases ha <;> first | exact absurd ‹Names _ _› id | skip
  all_goals cases hb <;> first | exact absurd ‹Names _ _› id | skip
  all_goals first | exact int_cmp hop h | skip
  all_goals
    rcases hop with rfl | rfl | rfl | rfl <;>
      simp [__kayo_checked_eval_bin_arith, __kayo_fn_eval_u256_binop, __kayo_fn_eval_f32_binop,
        __kayo_fn_eval_f64_binop] at h <;>
      exact ⟨_, h.symm⟩

end Values

section Cases

variable {a b : KExpr}

syntax "flows " ident " : " term " at " ident " with " ident ident : tactic
macro_rules
  | `(tactic| flows $hF:ident : $t:term at $h:ident with $f:ident $s:ident) =>
    `(tactic| (rcases $hF:ident : $t with ⟨$f:ident, $s:ident⟩ | _ | _ <;> rw [$hF:ident] at $h:ident <;>
        first | (simp at $h:ident; done) | dsimp only at $h:ident))

theorem unit_ok : ExprOk .Unit := by
  refine ⟨fun _ => rfl, fun verified _ => ?_⟩
  simp only [__kayo_fn_verify_expr] at verified
  cases expect_ok (lifted_ok (finished verified))
  refine ⟨trivial, fun _ evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
  cases hs
  exact .unit

theorem true_ok : ExprOk .BoolTrue := by
  refine ⟨fun _ => rfl, fun verified _ => ?_⟩
  simp only [__kayo_fn_verify_expr] at verified
  cases expect_ok (lifted_ok (finished verified))
  refine ⟨trivial, fun _ evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
  cases hs
  exact .bool true

theorem false_ok : ExprOk .BoolFalse := by
  refine ⟨fun _ => rfl, fun verified _ => ?_⟩
  simp only [__kayo_fn_verify_expr] at verified
  cases expect_ok (lifted_ok (finished verified))
  refine ⟨trivial, fun _ evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
  cases hs
  exact .bool false

theorem str_ok {s : String} : ExprOk (.StrLit s) := by
  refine ⟨fun _ => rfl, fun verified _ => ?_⟩
  simp only [__kayo_fn_verify_expr] at verified
  cases expect_ok (lifted_ok (finished verified))
  refine ⟨trivial, fun _ evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
  cases hs
  exact .str _

theorem int_ok {n : Int} : ExprOk (.IntLit n) := by
  refine ⟨fun _ => rfl, fun verified _ => ?_⟩
  simp only [__kayo_fn_verify_expr] at verified
  cases finished verified

theorem var_ok {x : String} : ExprOk (.Var x) := by
  refine ⟨fun _ => rfl, fun {env _ t} verified sc => ?_⟩
  simp only [__kayo_fn_verify_expr] at verified
  obtain ⟨u, found, expected⟩ := bound (finished verified)
  have same := expect_ok (lifted_ok expected)
  subst same
  have bound_x : env.vars.get x = some t := by
    cases e : env.vars.get x with
    | none =>
      rw [e] at found
      cases found
    | some t =>
      rw [e] at found
      cases found
      rfl
  refine ⟨sc.wf x t bound_x, fun {_ w venv _ _ _} typed evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
  unfold __kayo_body_eval_expr_eff at hs
  cases look : __kayo_fn_lookup_var x w venv with
  | none =>
    simp only [look, KayoProg.run_bind, KayoProg.run_pure] at hs
    cases hs
  | some v =>
    simp only [look, KayoProg.run_bind, KayoProg.run_pure] at hs
    cases hs
    exact typed.typed x t _ bound_x look

theorem not_ok (ia : ExprOk a) : ExprOk (.Not a) := by
  refine ⟨fun env => ?_, fun {env _ t} verified sc => ?_⟩
  · simp [__kayo_fn_narrow, ia.1]
  simp only [__kayo_fn_verify_expr] at verified
  obtain ⟨_, va, expected⟩ := bound (finished verified)
  cases expect_ok (lifted_ok expected)
  refine ⟨trivial, fun {_ w venv effs _ _} typed evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
  unfold __kayo_body_eval_expr_eff at hs
  simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
  flows ha : __kayo_fn_eval_expr_eff_fuel k a w venv effs at hs with flow rest
  cases flow <;> first | (cases hs; done) | skip
  obtain ⟨flag, rfl⟩ := bool_val (hasTy_sub trivial (verify_expr_mode_correct (unwrapped_ok va))
    ((ia.2 (unwrapped_ok va) sc).2 typed ha))
  cases hs
  exact .bool _

theorem neg_ok (ia : ExprOk a) : ExprOk (.Neg a) := by
  refine ⟨fun _ => rfl, fun {env _ t} verified sc => ?_⟩
  simp only [__kayo_fn_verify_expr] at verified
  obtain ⟨u, va, rest⟩ := bound (finished verified)
  obtain ⟨_, num, done⟩ := bound rest
  cases done
  have num := held num
  obtain ⟨wf, pres⟩ := ia.2 (unwrapped_ok va) sc
  refine ⟨wf, fun {_ w venv effs _ _} typed evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
  unfold __kayo_body_eval_expr_eff at hs
  simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
  flows ha : __kayo_fn_eval_expr_eff_fuel k a w venv effs at hs with flow rest
  cases flow <;> first | (cases hs; done) | skip
  have hv := pres typed ha
  cases t <;> first | (cases num; done) | skip
  all_goals cases hv <;> first | exact absurd ‹Names _ _› id | skip
  all_goals simp only [KayoProg.run_bind, KayoProg.run_kLift, KayoProg.run_pure, int_kSub] at hs
  all_goals first
    | (cases hs <;> first | exact .f32 _ | exact .f64 _)
    | (generalize hr : __kayo_checked_checked_int _ _ = res at hs
       cases res with
       | refused c => cases hs
       | ok r =>
         injection hs with hs
         injection hs with flow
         cases wrapped flow
         exact checked_int_ty hr)

theorem logical_ok (ia : ExprOk a) (ib : ExprOk b) :
    ExprOk (.And a b) ∧ ExprOk (.Or a b) ∧ ExprOk (.Implies a b) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine ⟨fun env => ?_, fun {env _ t} verified sc => ?_⟩
    · first
        | rfl
        | (simp [__kayo_fn_narrow, ia.1, ib.1]
           rfl)
    simp only [__kayo_fn_verify_expr] at verified
    obtain ⟨_, va, rest⟩ := bound (finished verified)
    obtain ⟨_, vb, expected⟩ := bound rest
    cases expect_ok (lifted_ok expected)
    have vb : ∃ u, __kayo_fn_verify_expr env b (some .Bool) = .ok (.ok u) := by
      first
        | exact ⟨_, unwrapped_ok vb⟩
        | (obtain ⟨s, hw, hb⟩ := scoped_ok vb
           first
             | rw [where_true_plain ia.1] at hw
             | rw [where_false_plain ia.1] at hw
           cases hw
           exact ⟨_, hb⟩)
    obtain ⟨u, vb⟩ := vb
    refine ⟨trivial, fun {_ w venv effs _ _} typed evaled => ?_⟩
    obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
    unfold __kayo_body_eval_expr_eff at hs
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    flows ha : __kayo_fn_eval_expr_eff_fuel k a w venv effs at hs with flow rest
    cases flow <;> first | (cases hs; done) | skip
    obtain ⟨flag, rfl⟩ := bool_val (hasTy_sub trivial (verify_expr_mode_correct (unwrapped_ok va))
      ((ia.2 (unwrapped_ok va) sc).2 typed ha))
    cases flag
    all_goals first
      | (cases hs
         exact .bool _)
      | (simp only [eval_expr_eff_request_run] at hs
         exact hasTy_sub trivial (verify_expr_mode_correct vb) ((ib.2 vb sc).2 typed hs))

theorem at_ok {n : Int} :
    ExprOk (.Inst [.Int] (.IntLit n)) ∧ ExprOk (.Inst [.Int] (.Neg (.IntLit n))) := by
  refine ⟨?_, ?_⟩
  all_goals
    refine ⟨fun _ => rfl, fun {env _ t} verified sc => ?_⟩
    simp only [__kayo_fn_verify_expr, __kayo_fn_inst_form] at verified
    have verified : __kayo_fn_verify_inst env [.Int] _ _ = .ok (.ok t) := lifted_ok (finished verified)
    simp only [__kayo_fn_verify_inst] at verified
    obtain ⟨_, -, expected⟩ := bound (finished verified)
    cases expect_ok (lifted_ok expected)
    refine ⟨trivial, fun {_ w venv effs _ _} typed evaled => ?_⟩
    obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
    unfold __kayo_body_eval_expr_eff at hs
  · have at_int : __kayo_fn_literal_at .Int (.IntLit n) = .ok (.IntLit n) := rfl
    simp only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift, __kayo_fn_strip_inst, at_int,
      eval_expr_eff_request_run] at hs
    obtain ⟨k', rfl, inner⟩ := Lowering.eval_expr_run hs
    cases inner
    exact .int n
  · have at_int : __kayo_fn_literal_at .Int (.Neg (.IntLit n)) = .ok (.Neg (.IntLit n)) := rfl
    simp only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift, __kayo_fn_strip_inst, at_int,
      eval_expr_eff_request_run] at hs
    obtain ⟨k', rfl, inner⟩ := Lowering.eval_expr_run hs
    unfold __kayo_body_eval_expr_eff at inner
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at inner
    flows ha : __kayo_fn_eval_expr_eff_fuel k' (.IntLit n) w venv effs at inner with flow rest
    obtain ⟨k'', rfl, lit⟩ := Lowering.eval_expr_run ha
    cases lit
    cases inner
    exact .int _

theorem bin_vals {k : Nat} {op : String} {w : EvalWorld} {venv effs effs' : KayoMap String KVal}
    {v : KVal} (hs : __kayo_fn_eval_bin_eff_fuel k op a b w venv effs = .ok (.Ok v, effs')) :
    ∃ k' va vb e1 e2, __kayo_fn_eval_expr_eff_fuel k' a w venv effs = .ok (.Ok va, e1) ∧
      __kayo_fn_eval_expr_eff_fuel k' b w venv e1 = .ok (.Ok vb, e2) ∧
      __kayo_checked_eval_bin_arith op va vb = .ok (.Ok v) := by
  cases k with
  | zero => cases hs
  | succ k' =>
    rw [eval_bin_eff_succ] at hs
    unfold __kayo_body_eval_bin_eff at hs
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    flows ha : __kayo_fn_eval_expr_eff_fuel k' a w venv effs at hs with fa e1
    cases fa <;> first | (cases hs; done) | skip
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    flows hb : __kayo_fn_eval_expr_eff_fuel k' b w venv e1 at hs with fb e2
    cases fb <;> first | (cases hs; done) | skip
    rename_i va vb
    cases hop : __kayo_checked_eval_bin_arith op va vb with
    | ok flow =>
      simp only [KayoProg.run_bind, KayoProg.run_kLift, hop, KayoProg.run_pure] at hs
      cases hs
      exact ⟨k', va, vb, e1, _, ha, hb, hop⟩
    | refused c =>
      simp only [KayoProg.run_bind, KayoProg.run_kLift, hop] at hs
      cases hs

theorem arith_ok_of {e : KExpr} {op : String} (hop : ArithOp op)
    (ia : ExprOk a) (ib : ExprOk b)
    (plain : ∀ env, __kayo_fn_narrow env e = .ok (.empty, .empty))
    (parts : ∀ {env : VerifyEnv} {want : Option KType} {t : KType},
      __kayo_fn_verify_expr env e want = .ok (.ok t) →
      ∃ u, __kayo_fn_verify_expr env a want = .ok (.ok t) ∧
        __kayo_fn_verify_expr env b (some t) = .ok (.ok u) ∧ __kayo_fn_is_number t = true)
    (runs : ∀ {k : Nat} {w : EvalWorld} {venv effs : KayoMap String KVal}
      {out : EvalFlow × KayoMap String KVal},
      __kayo_fn_eval_expr_eff_fuel k e w venv effs = .ok out →
      ∃ k', __kayo_fn_eval_bin_eff_fuel k' op a b w venv effs = .ok out) : ExprOk e := by
  refine ⟨plain, fun {env _ t} verified sc => ?_⟩
  obtain ⟨u, va, vb, num⟩ := parts verified
  obtain ⟨wf, pres⟩ := ia.2 va sc
  refine ⟨wf, fun typed evaled => ?_⟩
  obtain ⟨k', hs⟩ := runs evaled
  obtain ⟨_, x, y, _, _, ha, hb, hv⟩ := bin_vals hs
  exact arith_ty hop num (pres typed ha)
    (hasTy_sub wf (verify_expr_mode_correct vb) ((ib.2 vb sc).2 typed hb)) hv

theorem cmp_ok_of {e : KExpr} {op : String} (hop : op = "<" ∨ op = "<=" ∨ op = ">" ∨ op = ">=")
    (ia : ExprOk a) (ib : ExprOk b)
    (plain : ∀ env, __kayo_fn_narrow env e = .ok (.empty, .empty))
    (parts : ∀ {env : VerifyEnv} {want : Option KType} {t : KType},
      __kayo_fn_verify_expr env e want = .ok (.ok t) →
      t = .Bool ∧ ∃ s u, __kayo_fn_verify_expr env a none = .ok (.ok s) ∧
        __kayo_fn_verify_expr env b (some s) = .ok (.ok u) ∧ __kayo_fn_is_number s = true)
    (runs : ∀ {k : Nat} {w : EvalWorld} {venv effs : KayoMap String KVal}
      {out : EvalFlow × KayoMap String KVal},
      __kayo_fn_eval_expr_eff_fuel k e w venv effs = .ok out →
      ∃ k', __kayo_fn_eval_bin_eff_fuel k' op a b w venv effs = .ok out) : ExprOk e := by
  refine ⟨plain, fun {env _ t} verified sc => ?_⟩
  obtain ⟨rfl, s, u, va, vb, num⟩ := parts verified
  obtain ⟨wf, pres⟩ := ia.2 va sc
  refine ⟨trivial, fun typed evaled => ?_⟩
  obtain ⟨k', hs⟩ := runs evaled
  obtain ⟨_, x, y, _, _, ha, hb, hv⟩ := bin_vals hs
  obtain ⟨flag, rfl⟩ := cmp_ty hop num (pres typed ha)
    (hasTy_sub wf (verify_expr_mode_correct vb) ((ib.2 vb sc).2 typed hb)) hv
  exact .bool flag

macro "arith_parts" : tactic => `(tactic|
  (intro _ _ _ verified
   simp only [__kayo_fn_verify_expr] at verified
   obtain ⟨_, va, rest⟩ := bound (finished verified)
   obtain ⟨u, vb, rest⟩ := bound rest
   obtain ⟨_, num, done⟩ := bound rest
   cases done
   exact ⟨u, unwrapped_ok va, unwrapped_ok vb, held num⟩))

macro "cmp_parts" : tactic => `(tactic|
  (intro _ _ _ verified
   simp only [__kayo_fn_verify_expr] at verified
   obtain ⟨s, va, rest⟩ := bound (finished verified)
   obtain ⟨u, vb, rest⟩ := bound rest
   obtain ⟨_, num, expected⟩ := bound rest
   exact ⟨expect_ok (lifted_ok expected), s, u, unwrapped_ok va, unwrapped_ok vb, held num⟩))

macro "bin_runs" : tactic => `(tactic|
  (intro _ _ _ _ _ evaled
   obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
   unfold __kayo_body_eval_expr_eff at hs
   simp only [eval_bin_eff_request_run] at hs
   exact ⟨k, hs⟩))

theorem add_ok (ia : ExprOk a) (ib : ExprOk b) : ExprOk (.Add a b) :=
  arith_ok_of .add ia ib (fun _ => rfl) (by arith_parts) (by bin_runs)

theorem sub_ok (ia : ExprOk a) (ib : ExprOk b) : ExprOk (.Sub a b) :=
  arith_ok_of .sub ia ib (fun _ => rfl) (by arith_parts) (by bin_runs)

theorem mul_ok (ia : ExprOk a) (ib : ExprOk b) : ExprOk (.Mul a b) :=
  arith_ok_of .mul ia ib (fun _ => rfl) (by arith_parts) (by bin_runs)

theorem div_ok (ia : ExprOk a) (ib : ExprOk b) : ExprOk (.Div a b) :=
  arith_ok_of .div ia ib (fun _ => rfl) (by arith_parts) (by bin_runs)

theorem rem_ok (ia : ExprOk a) (ib : ExprOk b) : ExprOk (.Rem a b) :=
  arith_ok_of .rem ia ib (fun _ => rfl) (by arith_parts) (by bin_runs)

theorem equality_ok : ExprOk (.Eq a b) ∧ ExprOk (.Ne a b) := by
  constructor
  all_goals
    refine ⟨fun _ => rfl, fun verified _ => ?_⟩
    simp only [__kayo_fn_verify_expr] at verified
    obtain ⟨_, -, rest⟩ := bound (finished verified)
    obtain ⟨_, -, rest⟩ := bound rest
    obtain ⟨_, -, expected⟩ := bound rest
    cases expect_ok (lifted_ok expected)
    refine ⟨trivial, fun {_ w venv effs _ _} _ evaled => ?_⟩
    obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
    unfold __kayo_body_eval_expr_eff at hs
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    flows ha : __kayo_fn_eval_expr_eff_fuel k a w venv effs at hs with fa e1
    cases fa <;> first | (cases hs; done) | skip
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    flows hb : __kayo_fn_eval_expr_eff_fuel k b w venv e1 at hs with fb e2
    cases fb <;> first | (cases hs; done) | skip
    rename_i va vb
    cases he : __kayo_fn_vals_eq va vb <;>
      simp only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift, he, KayoProg.run_pure] at hs <;>
      cases hs
    exact .bool _

theorem lt_ok (ia : ExprOk a) (ib : ExprOk b) : ExprOk (.Lt a b) :=
  cmp_ok_of (op := "<") (.inl rfl) ia ib (fun _ => rfl) (by cmp_parts) (by bin_runs)

theorem le_ok (ia : ExprOk a) (ib : ExprOk b) : ExprOk (.Le a b) :=
  cmp_ok_of (op := "<=") (.inr (.inl rfl)) ia ib (fun _ => rfl) (by cmp_parts) (by bin_runs)

theorem gt_ok (ia : ExprOk a) (ib : ExprOk b) : ExprOk (.Gt a b) :=
  cmp_ok_of (op := ">") (.inr (.inr (.inl rfl))) ia ib (fun _ => rfl) (by cmp_parts) (by bin_runs)

theorem ge_ok (ia : ExprOk a) (ib : ExprOk b) : ExprOk (.Ge a b) :=
  cmp_ok_of (op := ">=") (.inr (.inr (.inr rfl))) ia ib (fun _ => rfl) (by cmp_parts) (by bin_runs)

theorem ite_ok {c f : KExpr} {tb : KBlock} (ic : ExprOk c) (it : BlockOk tb) (ix : ExprOk f) :
    ExprOk (.If (.Wrap c) tb (some f)) := by
  refine ⟨fun _ => rfl, fun {env _ t} verified sc => ?_⟩
  simp only [__kayo_fn_verify_expr] at verified
  obtain ⟨_, vc, rest⟩ := bound (finished verified)
  obtain ⟨yes, hy, rest⟩ := bound rest
  obtain ⟨no, hn, rest⟩ := bound rest
  have hy := lifted_ok hy
  have hn := lifted_ok hn
  rw [where_true_plain ic.1] at hy
  rw [where_false_plain ic.1] at hn
  cases hy
  cases hn
  obtain ⟨t1, vt, rest⟩ := bound rest
  obtain ⟨t2, vx, rest⟩ := bound rest
  obtain ⟨r1, h1, rest⟩ := bound rest
  obtain ⟨r2, h2, rest⟩ := bound rest
  have h1 := lifted_ok h1
  have h2 := lifted_ok h2
  rw [reached_live sc.live] at h1 h2
  cases h1
  cases h2
  have join := joined_ok (lifted_ok rest)
  obtain ⟨w1, p1⟩ := it (unwrapped_ok vt) sc
  obtain ⟨w2, p2⟩ := ix.2 (unwrapped_ok vx) sc
  have wj := ty_join_wf w1 w2 join
  refine ⟨wj, fun {_ w venv effs _ _} typed evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
  unfold __kayo_body_eval_expr_eff at hs
  simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
  flows hc : __kayo_fn_eval_expr_eff_fuel k c w venv effs at hs with flow rest
  cases flow <;> first | (cases hs; done) | skip
  obtain ⟨flag, rfl⟩ := bool_val (hasTy_sub trivial (verify_expr_mode_correct (unwrapped_ok vc))
    ((ic.2 (unwrapped_ok vc) sc).2 typed hc))
  cases flag
  · simp only [eval_expr_eff_request_run] at hs
    exact hasTy_sub wj (ty_join_upper_right w1 w2 join) (p2 typed hs)
  · simp only [eval_block_eff_request_run] at hs
    exact hasTy_sub wj (ty_join_upper_left w1 w2 join) (p1 typed hs)

theorem ite_unit_ok {c : KExpr} {tb : KBlock} (ic : ExprOk c) (it : BlockOk tb) :
    ExprOk (.If (.Wrap c) tb none) := by
  refine ⟨fun _ => rfl, fun {env _ t} verified sc => ?_⟩
  simp only [__kayo_fn_verify_expr] at verified
  obtain ⟨_, vc, rest⟩ := bound (finished verified)
  obtain ⟨_, vt, expected⟩ := bound rest
  cases expect_ok (lifted_ok expected)
  obtain ⟨s, hw, vt⟩ := scoped_ok vt
  rw [where_true_plain ic.1] at hw
  cases hw
  refine ⟨trivial, fun {_ w venv effs _ _} typed evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
  unfold __kayo_body_eval_expr_eff at hs
  simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
  flows hc : __kayo_fn_eval_expr_eff_fuel k c w venv effs at hs with flow rest
  cases flow <;> first | (cases hs; done) | skip
  obtain ⟨flag, rfl⟩ := bool_val (hasTy_sub trivial (verify_expr_mode_correct (unwrapped_ok vc))
    ((ic.2 (unwrapped_ok vc) sc).2 typed hc))
  cases flag
  · cases hs
    exact .unit
  · simp only [eval_block_eff_request_run] at hs
    exact hasTy_sub trivial (verify_block_mode_correct vt) ((it vt sc).2 typed hs)

theorem block_expr_ok {blk : KBlock} (ib : BlockOk blk) : ExprOk (.Block blk) := by
  refine ⟨fun _ => rfl, fun {env _ t} verified sc => ?_⟩
  simp only [__kayo_fn_verify_expr] at verified
  obtain ⟨wf, pres⟩ := ib (lifted_ok (finished verified)) sc
  refine ⟨wf, fun typed evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
  unfold __kayo_body_eval_expr_eff at hs
  simp only [eval_block_eff_request_run] at hs
  exact pres typed hs

theorem Scoped.bind {env : VerifyEnv} (sc : Scoped env) (x : String) {ty : KType} (wf : WfTy ty) :
    Scoped { env with vars := env.vars.insert x ty } := by
  refine ⟨sc.live, fun y t h => ?_⟩
  by_cases same : x = y
  · subst same
    rw [KayoMap.get_insert_self] at h
    cases h
    exact wf
  · rw [KayoMap.get_insert_ne _ _ _ _ same] at h
    exact sc.wf y t h

theorem EnvHasTy.bind {env : VerifyEnv} {w : EvalWorld} {venv : KayoMap String KVal}
    (typed : EnvHasTy env w venv) (x : String) {ty : KType} {v : KVal} (wf : WfTy ty)
    (hv : HasTy env.machine_states v ty) :
    EnvHasTy { env with vars := env.vars.insert x ty } w (venv.insert x v) := by
  refine ⟨typed.scope.bind x wf, fun y t u h look => ?_⟩
  unfold __kayo_fn_lookup_var at look
  by_cases same : x = y
  · subst same
    rw [KayoMap.get_insert_self] at h look
    cases h
    cases look
    exact hv
  · rw [KayoMap.get_insert_ne _ _ _ _ same] at h look
    exact typed.typed y t u h look

theorem let_ok {x : String} {ty : KType} {rhs body : KExpr} (simple : simpleTy ty)
    (plain : direct rhs) (frhs : FragExpr rhs) (ir : ExprOk rhs) (ibody : ExprOk body) :
    ExprOk (.Let (.Var x) (some ty) rhs body) := by
  refine ⟨fun _ => rfl, fun {env _ t} verified sc => ?_⟩
  simp only [__kayo_fn_verify_expr] at verified
  obtain ⟨t1, vr, rest⟩ := bound (finished verified)
  obtain ⟨scope, hp, vb⟩ := bound rest
  cases pat_scope_var simple sc.live (unwrapped_ok hp)
  obtain ⟨wf, pres⟩ := ibody.2 (lifted_ok vb) (sc.bind x (simple_wf simple))
  refine ⟨wf, fun {_ w venv effs _ _} typed evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_expr_run evaled
  unfold __kayo_body_eval_expr_eff at hs
  simp only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift,
    Lowering.resolve_binding_direct simple frhs plain, eval_expr_eff_request_run] at hs
  flows ha : __kayo_fn_eval_expr_eff_fuel k rhs w venv effs at hs with flow rest
  cases flow <;> first | (cases hs; done) | skip
  have hv := hasTy_sub (simple_wf simple) (verify_expr_mode_correct (unwrapped_ok vr))
    ((ir.2 (unwrapped_ok vr) sc).2 typed ha)
  obtain ⟨v', sv⟩ := simple_val simple hv
  simp only [KayoProg.run_bind, KayoProg.run_lift, Lowering.coerce_simple simple sv,
    Lowering.match_var, eval_expr_eff_request_run] at hs
  exact pres (typed.bind x (simple_wf simple) hv) hs

end Cases

section Blocks

variable {e : KExpr} {rest : KBlock}

theorem empty_ok : BlockOk .Empty := by
  intro env _ t verified sc
  simp only [__kayo_fn_verify_block] at verified
  cases expect_ok (lifted_ok (finished verified))
  refine ⟨trivial, fun _ evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_block_run evaled
  cases hs
  exact .unit

theorem tail_ok (ie : ExprOk e) : BlockOk (.Tail e) := by
  intro env _ t verified sc
  simp only [__kayo_fn_verify_block] at verified
  obtain ⟨wf, pres⟩ := ie.2 (lifted_ok (finished verified)) sc
  refine ⟨wf, fun typed evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_block_run evaled
  unfold __kayo_body_eval_block_eff at hs
  simp only [eval_expr_eff_request_run] at hs
  exact pres typed hs

theorem seq_ok (ir : BlockOk rest) :
    BlockOk (.ExprSeq e rest) ∧ BlockOk (.StmtSeq (.Expr e) rest) ∧
      BlockOk (.StmtSeq (.Discard e) rest) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro env _ t verified sc
    simp only [__kayo_fn_verify_block] at verified
    obtain ⟨_, -, vr⟩ := bound (finished verified)
    obtain ⟨wf, pres⟩ := ir (lifted_ok vr) sc
    refine ⟨wf, fun {_ w venv effs _ _} typed evaled => ?_⟩
    obtain ⟨k, rfl, hs⟩ := Lowering.eval_block_run evaled
    unfold __kayo_body_eval_block_eff at hs
    simp only [KayoProg.run_bind, eval_expr_eff_request_run] at hs
    flows ha : __kayo_fn_eval_expr_eff_fuel k e w venv effs at hs with flow others
    cases flow <;> first | (cases hs; done) | skip
    simp only [eval_block_eff_request_run] at hs
    exact pres typed hs

theorem let_stmt_ok {x : String} {ty : KType} {rhs : KExpr} (simple : simpleTy ty)
    (plain : direct rhs) (frhs : FragExpr rhs) (ir : ExprOk rhs) (ib : BlockOk rest) :
    BlockOk (.StmtSeq (.Let (.Var x) (some ty) rhs) rest) := by
  intro env _ t verified sc
  simp only [__kayo_fn_verify_block] at verified
  obtain ⟨t1, vr, more⟩ := bound (finished verified)
  obtain ⟨scope, hp, vb⟩ := bound more
  cases pat_scope_var simple sc.live (unwrapped_ok hp)
  obtain ⟨wf, pres⟩ := ib (lifted_ok vb) (sc.bind x (simple_wf simple))
  refine ⟨wf, fun {_ w venv effs _ _} typed evaled => ?_⟩
  obtain ⟨k, rfl, hs⟩ := Lowering.eval_block_run evaled
  unfold __kayo_body_eval_block_eff at hs
  simp only [KayoProg.run_bind, KayoBody.lift, KayoProg.run_lift,
    Lowering.resolve_binding_direct simple frhs plain, eval_expr_eff_request_run] at hs
  flows ha : __kayo_fn_eval_expr_eff_fuel k rhs w venv effs at hs with flow others
  cases flow <;> first | (cases hs; done) | skip
  have hv := hasTy_sub (simple_wf simple) (verify_expr_mode_correct (unwrapped_ok vr))
    ((ir.2 (unwrapped_ok vr) sc).2 typed ha)
  obtain ⟨v', sv⟩ := simple_val simple hv
  simp only [KayoProg.run_bind, KayoProg.run_lift, Lowering.coerce_simple simple sv,
    Lowering.match_var, eval_block_eff_request_run] at hs
  exact pres (typed.bind x (simple_wf simple) hv) hs

end Blocks

mutual
theorem expr_ok : {e : KExpr} → FragExpr e → ExprOk e
  | _, .unit => unit_ok
  | _, .boolTrue => true_ok
  | _, .boolFalse => false_ok
  | _, .str _ => str_ok
  | _, .int _ => int_ok
  | _, .intAt _ => at_ok.1
  | _, .negAt _ => at_ok.2
  | _, .var _ => var_ok
  | _, .not fa => not_ok (expr_ok fa)
  | _, .neg fa => neg_ok (expr_ok fa)
  | _, .and fa fb => (logical_ok (expr_ok fa) (expr_ok fb)).1
  | _, .or fa fb => (logical_ok (expr_ok fa) (expr_ok fb)).2.1
  | _, .implies fa fb => (logical_ok (expr_ok fa) (expr_ok fb)).2.2
  | _, .add fa fb => add_ok (expr_ok fa) (expr_ok fb)
  | _, .sub fa fb => sub_ok (expr_ok fa) (expr_ok fb)
  | _, .mul fa fb => mul_ok (expr_ok fa) (expr_ok fb)
  | _, .div fa fb => div_ok (expr_ok fa) (expr_ok fb)
  | _, .rem fa fb => rem_ok (expr_ok fa) (expr_ok fb)
  | _, .eq _ _ => equality_ok.1
  | _, .ne _ _ => equality_ok.2
  | _, .lt fa fb => lt_ok (expr_ok fa) (expr_ok fb)
  | _, .le fa fb => le_ok (expr_ok fa) (expr_ok fb)
  | _, .gt fa fb => gt_ok (expr_ok fa) (expr_ok fb)
  | _, .ge fa fb => ge_ok (expr_ok fa) (expr_ok fb)
  | _, .ite fc ft ff => ite_ok (expr_ok fc) (block_ok ft) (expr_ok ff)
  | _, .iteUnit fc ft => ite_unit_ok (expr_ok fc) (block_ok ft)
  | _, .block fb => block_expr_ok (block_ok fb)
  | _, .letIn simple plain frhs fbody =>
    let_ok simple plain frhs (expr_ok frhs) (expr_ok fbody)

theorem block_ok : {b : KBlock} → FragBlock b → BlockOk b
  | _, .empty => empty_ok
  | _, .tail fe => tail_ok (expr_ok fe)
  | _, .seq _ fr => (seq_ok (block_ok fr)).1
  | _, .stmt _ fr => (seq_ok (block_ok fr)).2.1
  | _, .discard _ fr => (seq_ok (block_ok fr)).2.2
  | _, .letStmt simple plain frhs fr =>
    let_stmt_ok simple plain frhs (expr_ok frhs) (block_ok fr)
end

section Preservation

variable {e : KExpr} {b : KBlock} {env : VerifyEnv} {want : Option KType} {t expected : KType}
  {n : Nat} {w : EvalWorld} {venv effs effs' : KayoMap String KVal} {v : KVal}

/-- A verified fragment expression evaluates only to values of its verified type. -/
theorem verify_expr_preservation_eff (frag : FragExpr e)
    (verified : __kayo_fn_verify_expr env e want = .ok (.ok t)) (typed : EnvHasTy env w venv)
    (evaled : __kayo_fn_eval_expr_eff_fuel n e w venv effs = .ok (.Ok v, effs')) :
    HasTy env.machine_states v t :=
  ((expr_ok frag).2 verified typed.scope).2 typed evaled

/-- A completed source run returns a value of the verified type whenever the lowered run succeeds. -/
theorem verify_lowered_expr_preservation {ctx : LowerCtx} {c : IrSpec.CoreExpr}
    {lf m : Nat} {iw : IrSpec.World} {ienv : IrSpec.Env} {iv : IrSpec.CoreVal} {flow : EvalFlow}
    (frag : FragExpr e) (verified : __kayo_fn_verify_expr ctx.env.typing e want = .ok (.ok t))
    (typed : EnvHasTy ctx.env.typing w venv)
    (lowered : __kayo_fn_lower_expr_fuel lf e ctx = .ok (.ok c)) (modes : Lowering.IntModes c)
    (sim : Lowering.SimEnv ctx w venv iw ienv)
    (evaled : __kayo_fn_eval_expr_eff_fuel n e w venv effs = .ok (flow, effs'))
    (target : IrSpec.__kayo_fn_eval_fuel m c ienv iw = .ok (.ok iv)) :
    ∃ v, flow = .Ok v ∧ HasTy ctx.env.typing.machine_states v t ∧ SimVal v iv := by
  obtain ⟨k, agrees⟩ := Lowering.lower_expr_preserves_eval frag lowered modes sim evaled
  obtain ⟨r, run, related⟩ := agrees (max k m) (Nat.le_max_left k m)
  rw [Lowering.Ir.eval_stable (Nat.le_max_right k m) target] at run
  cases run
  cases related with
  | value sv => exact ⟨_, rfl, verify_expr_preservation_eff frag verified typed evaled, sv⟩

theorem verify_block_preservation_eff (frag : FragBlock b)
    (verified : __kayo_fn_verify_block env b want = .ok (.ok t)) (typed : EnvHasTy env w venv)
    (evaled : __kayo_fn_eval_block_eff_fuel n b w venv effs = .ok (.Ok v, effs')) :
    HasTy env.machine_states v t :=
  (block_ok frag verified typed.scope).2 typed evaled

/-- A verified fragment expression evaluates only to values of its verified type. -/
theorem verify_expr_preservation (frag : FragExpr e)
    (verified : __kayo_fn_verify_expr env e want = .ok (.ok t)) (typed : EnvHasTy env w venv)
    (evaled : __kayo_fn_eval_expr_fuel n e w venv = .ok (.Ok v)) : HasTy env.machine_states v t := by
  cases n with
  | zero => cases evaled
  | succ k =>
    rw [eval_expr_step] at evaled
    cases run : __kayo_fn_eval_expr_eff_fuel k e w venv .empty with
    | ok out =>
      rw [run] at evaled
      obtain ⟨flow, rest⟩ := out
      cases evaled
      exact verify_expr_preservation_eff frag verified typed run
    | refused c =>
      rw [run] at evaled
      cases evaled
    | timeout =>
      rw [run] at evaled
      cases evaled

/-- A fragment expression verified against an expected type evaluates only to values of it. -/
theorem verify_expr_preservation_checked (frag : FragExpr e) (wf : WfTy expected)
    (verified : __kayo_fn_verify_expr env e (some expected) = .ok (.ok t))
    (typed : EnvHasTy env w venv) (evaled : __kayo_fn_eval_expr_fuel n e w venv = .ok (.Ok v)) :
    HasTy env.machine_states v expected :=
  hasTy_sub wf (verify_expr_mode_correct verified)
    (verify_expr_preservation frag verified typed evaled)

/-- A verified fragment block evaluates only to values of its verified type. -/
theorem verify_block_preservation (frag : FragBlock b)
    (verified : __kayo_fn_verify_block env b want = .ok (.ok t)) (typed : EnvHasTy env w venv)
    (evaled : __kayo_fn_eval_block_fuel n b w venv = .ok (.Ok v)) :
    HasTy env.machine_states v t := by
  cases n with
  | zero => cases evaled
  | succ k =>
    rw [eval_block_succ] at evaled
    simp only [__kayo_body_eval_block, KayoProg.run_bind, eval_block_eff_request_run] at evaled
    cases run : __kayo_fn_eval_block_eff_fuel k b w venv .empty with
    | ok out =>
      rw [run] at evaled
      obtain ⟨flow, rest⟩ := out
      cases evaled
      exact verify_block_preservation_eff frag verified typed run
    | refused c =>
      rw [run] at evaled
      cases evaled
    | timeout =>
      rw [run] at evaled
      cases evaled

theorem verify_block_preservation_checked (frag : FragBlock b) (wf : WfTy expected)
    (verified : __kayo_fn_verify_block env b (some expected) = .ok (.ok t))
    (typed : EnvHasTy env w venv) (evaled : __kayo_fn_eval_block_fuel n b w venv = .ok (.Ok v)) :
    HasTy env.machine_states v expected :=
  hasTy_sub wf (verify_block_mode_correct verified)
    (verify_block_preservation frag verified typed evaled)

end Preservation

namespace Witness

open Lowering.Examples (int)

def scope : VerifyEnv := Lowering.Examples.ctx.env.typing

theorem scope_typed : EnvHasTy scope __kayo_fn_empty_eval_world .empty :=
  ⟨⟨rfl, fun _ _ h => (by cases h)⟩, fun _ _ _ h => (by cases h)⟩

def binding : VerifyEnv := { scope with vars := scope.vars.insert "x" .Int }

theorem binding_typed :
    EnvHasTy binding __kayo_fn_empty_eval_world (KayoMap.empty.insert "x" (.Int .Int 7)) :=
  scope_typed.bind "x" (ty := .Int) trivial (.int 7)

/-- `if true { let x: Int = 2 + 3; x * 4 } else { 0 }` -/
def guarded : KExpr :=
  .If (.Wrap .BoolTrue)
    (.StmtSeq (.Let (.Var "x") (some .Int) (.Add (int 2) (int 3)))
      (.Tail (.Mul (.Var "x") (int 4))))
    (some (int 0))

theorem guarded_frag : FragExpr guarded :=
  .ite .boolTrue
    (.letStmt (.inl rfl) ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
      (.add (.intAt 2) (.intAt 3)) (.tail (.mul (.var "x") (.intAt 4))))
    (.intAt 0)

theorem guarded_verified : __kayo_fn_verify_expr scope guarded none = .ok (.ok .Int) := rfl

theorem guarded_evaled :
    __kayo_fn_eval_expr_fuel 8 guarded __kayo_fn_empty_eval_world .empty =
      .ok (.Ok (.Int .Int 20)) := rfl

example : HasTy scope.machine_states (.Int .Int 20) .Int :=
  verify_expr_preservation guarded_frag guarded_verified scope_typed guarded_evaled

example : HasTy scope.machine_states (.Int .Int 20) .Int :=
  verify_expr_preservation_checked guarded_frag (expected := .Int) trivial rfl scope_typed
    guarded_evaled

/-- `x + 1` with `x` bound to 7. -/
example : HasTy binding.machine_states (.Int .Int 8) .Int :=
  verify_expr_preservation (e := .Add (.Var "x") (int 1)) (.add (.var "x") (.intAt 1))
    (rfl : __kayo_fn_verify_expr binding _ none = .ok (.ok .Int)) binding_typed
    (rfl : __kayo_fn_eval_expr_fuel 8 _ _ _ = .ok (.Ok (.Int .Int 8)))

/-- `{ let x: Int = 2 + 3; x < 4 }` -/
example : HasTy scope.machine_states (.Bool false) .Bool :=
  verify_block_preservation
    (b := .StmtSeq (.Let (.Var "x") (some .Int) (.Add (int 2) (int 3)))
      (.Tail (.Lt (.Var "x") (int 4))))
    (.letStmt (.inl rfl) ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
      (.add (.intAt 2) (.intAt 3)) (.tail (.lt (.var "x") (.intAt 4))))
    (rfl : __kayo_fn_verify_block scope _ none = .ok (.ok .Bool)) scope_typed
    (rfl : __kayo_fn_eval_block_fuel 8 _ _ _ = .ok (.Ok (.Bool false)))

def VerifiedRun (env : VerifyEnv) (venv : KayoMap String KVal) (e : KExpr) (t : KType) (v : KVal) : Prop :=
  FragExpr e ∧ __kayo_fn_verify_expr env e none = .ok (.ok t) ∧
  __kayo_fn_eval_expr_fuel 8 e __kayo_fn_empty_eval_world venv = .ok (.Ok v) ∧
  HasTy env.machine_states v t

theorem verified_run {env : VerifyEnv} {venv : KayoMap String KVal} {e : KExpr} {t : KType} {v : KVal}
    (typed : EnvHasTy env __kayo_fn_empty_eval_world venv) (frag : FragExpr e)
    (verified : __kayo_fn_verify_expr env e none = .ok (.ok t))
    (evaled : __kayo_fn_eval_expr_fuel 8 e __kayo_fn_empty_eval_world venv = .ok (.Ok v)) :
    VerifiedRun env venv e t v :=
  ⟨frag, verified, evaled, verify_expr_preservation frag verified typed evaled⟩

theorem div_negative :
    VerifiedRun scope .empty (.Div (.Neg (int 7)) (int 3)) .Int (.Int .Int (-3)) :=
  verified_run scope_typed (.div (.neg (.intAt 7)) (.intAt 3)) rfl rfl

theorem rem_negative :
    VerifiedRun scope .empty (.Rem (.Neg (int 7)) (int 3)) .Int (.Int .Int 2) :=
  verified_run scope_typed (.rem (.neg (.intAt 7)) (.intAt 3)) rfl rfl

theorem eq_quotient :
    VerifiedRun binding (KayoMap.empty.insert "x" (.Int .Int 7))
      (.Eq (.Div (.Var "x") (int 3)) (int 2)) .Bool (.Bool true) :=
  verified_run binding_typed (.eq (.div (.var "x") (.intAt 3)) (.intAt 2)) rfl rfl

theorem ne_strings :
    VerifiedRun scope .empty (.Ne (.StrLit "abc") (.StrLit "abc")) .Bool (.Bool false) :=
  verified_run scope_typed (.ne (.str "abc") (.str "abc")) rfl rfl

open Lowering.Examples (ctx source target sim)

def different : KExpr :=
  .Ne (.Div (int 7) (int 3)) (.Rem (int 7) (int 3))

theorem different_lowered :
    FragExpr different ∧ __kayo_fn_verify_expr scope different none = .ok (.ok .Bool) ∧
    ∃ c, __kayo_fn_lower_expr_fuel 12 different ctx = .ok (.ok c) ∧
      target c = .ok (.ok (.Bool true)) ∧
      ∃ v, source different = .ok (.Ok v, .empty) ∧ HasTy scope.machine_states v .Bool ∧
        SimVal v (.Bool true) := by
  obtain ⟨c, lowered, modes, result⟩ :
      ∃ c, __kayo_fn_lower_expr_fuel 12 different ctx = .ok (.ok c) ∧
        Lowering.IntModes c ∧ target c = .ok (.ok (.Bool true)) :=
    ⟨_, rfl, by int_modes, rfl⟩
  have frag : FragExpr different :=
    .ne (.div (.intAt 7) (.intAt 3)) (.rem (.intAt 7) (.intAt 3))
  have run : source different = .ok (.Ok (.Bool true), .empty) := rfl
  have verified : __kayo_fn_verify_expr scope different none = .ok (.ok .Bool) := rfl
  obtain ⟨v, hv, typed, sv⟩ := verify_lowered_expr_preservation frag verified scope_typed
    lowered modes sim run result
  exact ⟨frag, verified, c, lowered, result, v, by rw [run, hv], typed, sv⟩

example : __kayo_fn_eval_expr_fuel 8 (.Div (int 7) (int 0)) __kayo_fn_empty_eval_world .empty =
    .ok (.Refused "div-by-zero") := rfl

example : __kayo_fn_eval_expr_fuel 8 (.Rem (int 7) (int 0)) __kayo_fn_empty_eval_world .empty =
    .ok (.Refused "div-by-zero") := rfl

/-- An integer literal that carries no type does not verify. -/
example : __kayo_fn_verify_expr scope (.IntLit 1) none = .ok (.error "elab-verify-failed") := rfl

end Witness

end KayoLangProofs.VerifyPreservation
