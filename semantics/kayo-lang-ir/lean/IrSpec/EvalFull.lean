module
public import IrSpec.EvalFullDecls
public import IrSpec.EvalFullCmp
public import IrSpec.EvalFullCanon
public import IrSpec.Types
public import IrSpec.CoreAst
public import IrSpec.EvalCore
public import IrSpec.Limits

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
def __kayo_fn_is_readonly_tape (ts : (List CoreTape)) (name : String) : KayoRes Bool :=
  (match ts with | [] => (pure false) | (t :: rest) => (if ((t).name == name) then (pure (t).is_readonly) else (KayoLift.kLift (__kayo_fn_is_readonly_tape rest name))))
def __kayo_fn_flow_value (f : CoreFlow) (code : String) : KayoRes StepValue :=
  (match f with | (CoreFlow.Value v) => (pure (StepValue.Done v)) | (CoreFlow.Escape (CoreVal.Opt Option.none)) => (pure StepValue.Skip) | (CoreFlow.Escape _) => (pure (StepValue.Fail code)) | (CoreFlow.Fault c) => (pure (StepValue.Fail c)))
def __kayo_fn_rule_value (x : CoreExpr) (code : String) (locals : (KayoMap Int CoreVal)) (w : World) : Outcome StepValue :=
  ((do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_eval_core_expr_flow x locals w)); KayoLift.kLift (__kayo_fn_flow_value __k_arg_0 code)) : KayoBody Unit Unit Empty StepValue).run (fun _ => .timeout)
def __kayo_fn_tape_type (ts : (List CoreTape)) (name : String) : KayoRes (Option CoreTy) :=
  (match ts with | [] => (pure Option.none) | (t :: rest) => (if ((t).name == name) then (pure (Option.some (t).ty)) else (KayoLift.kLift (__kayo_fn_tape_type rest name))))
def __kayo_fn_apply_diffs (diffs : (List CoreTapeDiff)) (m : CoreMachine) (tps : (KayoMap String CoreVal)) (locals : (KayoMap Int CoreVal)) (w : World) : Outcome (Except String (Option (KayoMap String CoreVal))) :=
  ((match diffs with | [] => (pure (Except.ok (Option.some tps))) | (d :: rest) => (let __k_scrut_0 := (d).after; (match __k_scrut_0 with | (MaybeExpr.Absent ) => (KayoBody.lift (__kayo_fn_apply_diffs rest m tps locals w)) | (MaybeExpr.Present rhs) => (do let __k_if_1 ← (KayoLift.kLift (__kayo_fn_is_readonly_tape (m).tape_decls (d).tape)); if __k_if_1 then (pure (Except.error "readonly-tape-write")) else (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_rule_value rhs "after-eval-error" locals w)); (match __k_scrut_2 with | (StepValue.Skip ) => (pure (Except.ok Option.none)) | (StepValue.Fail code) => (pure (Except.error code)) | (StepValue.Done raw) => (do let __k_lv_4 ← (do let __k_scrut_3 ← (KayoLift.kLift (__kayo_fn_tape_type (m).tape_decls (d).tape)); (match __k_scrut_3 with | (Option.some ty) => (KayoBody.lift (__kayo_fn_annotate_core_val ty raw)) | Option.none => (pure raw))); (let coerced := __k_lv_4; (KayoBody.lift (__kayo_fn_apply_diffs rest m (KayoMap.insert tps (d).tape coerced) locals w)))))))))) : KayoBody Unit Unit Empty (Except String (Option (KayoMap String CoreVal)))).run (fun _ => .timeout)
def __kayo_fn_eval_mapping_arms (arms : (List CoreMappingArm)) (decode : Bool) (input : CoreVal) (w : World) : Outcome (Except String (Option CoreVal)) :=
  (KayoBody.finish ((match arms with | [] => (pure (Except.ok Option.none)) | (arm :: rest) => (do let __k_lv_0 ← (if decode then (pure (arm).src_pat) else (pure (arm).dst_pat)); (let pat := __k_lv_0; (do let __k_lv_1 ← (if decode then (pure (arm).dst_expr) else (pure (arm).src_expr)); (let rhs := __k_lv_1; (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_match_core_pat pat input (KayoMap.empty : KayoMap Int CoreVal))); (match __k_scrut_2 with | (Option.some locals) => (do let __k_arg_5 ← (do let __k_arg_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_eval_core_expr_with_locals rhs locals w)); KayoBody.err __k_tr_3); pure (Option.some __k_arg_4)); pure (Except.ok __k_arg_5)) | Option.none => (KayoBody.lift (__kayo_fn_eval_mapping_arms rest decode input w))))))))) : KayoBody Unit Unit String (Except String (Option CoreVal))) Except.error : KayoBody Unit Unit Empty (Except String (Option CoreVal))).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_core_mapping_decode (mp : CoreMapping) (input : CoreVal) (w : World) : Outcome (Except String (Option CoreVal)) :=
  ((KayoBody.lift (__kayo_fn_eval_mapping_arms (mp).arms true input w)) : KayoBody Unit Unit Empty (Except String (Option CoreVal))).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_core_mapping_encode (mp : CoreMapping) (input : CoreVal) (w : World) : Outcome (Except String (Option CoreVal)) :=
  ((KayoBody.lift (__kayo_fn_eval_mapping_arms (mp).arms false input w)) : KayoBody Unit Unit Empty (Except String (Option CoreVal))).run (fun _ => .timeout)
def __kayo_fn_eval_expr_list_full (xs : (List CoreExpr)) (locals : (KayoMap Int CoreVal)) (w : World) : Outcome (Except String (List CoreVal)) :=
  (KayoBody.finish ((match xs with | [] => (pure (Except.ok ([] : List CoreVal))) | (x :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_eval_core_expr_with_locals x locals w)); KayoBody.err __k_tr_0); (let v := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_eval_expr_list_full rest locals w)); KayoBody.err __k_tr_2); (let tail := __k_lv_3; (pure (Except.ok (KayoConcat.kConcat [v] tail)))))))) : KayoBody Unit Unit String (Except String (List CoreVal))) Except.error : KayoBody Unit Unit Empty (Except String (List CoreVal))).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_hook_binds (binds : (List CoreHookBind)) (w : World) : Outcome (Except String (List EvalHookEntry)) :=
  (KayoBody.finish ((match binds with | [] => (pure (Except.ok ([] : List EvalHookEntry))) | (b :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_eval_expr_list_full (b).args (KayoMap.empty : KayoMap Int CoreVal) w)); KayoBody.err __k_tr_0); (let args := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_eval_core_expr_with_locals (b).result (KayoMap.empty : KayoMap Int CoreVal) w)); KayoBody.err __k_tr_2); (let res := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_eval_hook_binds rest w)); KayoBody.err __k_tr_4); (let tail := __k_lv_5; (pure (Except.ok (KayoConcat.kConcat [({ hook_ns := (b).hook_ns, op_name := (b).op_name, args := args, result := res } : EvalHookEntry)] tail)))))))))) : KayoBody Unit Unit String (Except String (List EvalHookEntry))) Except.error : KayoBody Unit Unit Empty (Except String (List EvalHookEntry))).run (fun _ => .timeout)
def __kayo_fn_eval_full_test (t : CoreTestFull) (w : World) : Outcome (Except String String) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_eval_hook_binds (t).hook_binds w)); KayoBody.err __k_tr_0); (let binds := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_eval_core_expr_with_locals (t).body (KayoMap.empty : KayoMap Int CoreVal) ({ w with hooks := binds } : World))); KayoBody.err __k_tr_2); (let v := __k_lv_3; (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_render_core_val w v)); pure (Except.ok __k_arg_4)))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_fn_eval_full_tests (ts : (List CoreTestFull)) (w : World) : Outcome (List (String × (Except String String))) :=
  ((match ts with | [] => (pure ([] : List (String × (Except String String)))) | (t :: rest) => (do let __k_a_2 ← (do let __k_el_1 ← (do let __k_t2_0 ← (KayoBody.lift (__kayo_fn_eval_full_test t w)); pure ((t).name, __k_t2_0)); pure [__k_el_1]); let __k_b_3 ← (KayoBody.lift (__kayo_fn_eval_full_tests rest w)); pure (KayoConcat.kConcat __k_a_2 __k_b_3))) : KayoBody Unit Unit Empty (List (String × (Except String String)))).run (fun _ => .timeout)
def __kayo_fn_machine_state_decl (m : CoreMachine) : DataDecl :=
  Id.run ((pure (DataDecl.Enum (m).name ([] : List ParamName) (m).state_decls)) : Id DataDecl)
@[expose] def __kayo_fn_eval_full_program (prog : CoreProgramFull) : Outcome (Except String (List (String × (Except String String)))) :=
  (KayoBody.finish ((do let __k_lv_4 ← (do let __k_b_3 ← (do let __k_fl_0 ← (pure (prog).machines); let __k_fi_1 ← (pure ([] : List DataDecl)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let m := __fold_el_1; (pure (__fold_acc_0 ++ [(__kayo_fn_machine_state_decl m)])))) __k_fi_1); pure (KayoConcat.kConcat (KayoConcat.kConcat (prog).enums (prog).structs) __k_b_3)); (let decls := __k_lv_4; (do let __k_lv_5 ← (KayoLift.kLift (__kayo_fn_make_world decls (prog).fns (KayoMap.empty : KayoMap String CoreVal))); (let w0 := __k_lv_5; (do let __k_lv_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_eval_core_consts (prog).consts w0)); KayoBody.err __k_tr_6); (let w1 := __k_lv_7; (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_eval_full_tests (prog).tests w1)); pure (Except.ok __k_arg_8)))))))) : KayoBody Unit Unit String (Except String (List (String × (Except String String))))) Except.error : KayoBody Unit Unit Empty (Except String (List (String × (Except String String))))).run (fun _ => .timeout)
def __kayo_fn_eval_state_args (xs : (List CoreExpr)) (locals : (KayoMap Int CoreVal)) (w : World) : Outcome (Except String (Option (List CoreVal))) :=
  (KayoBody.finish ((match xs with | [] => (pure (Except.ok (Option.some ([] : List CoreVal)))) | (x :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_rule_value x "state-eval-error" locals w)); (match __k_scrut_0 with | (StepValue.Skip ) => (pure (Except.ok Option.none)) | (StepValue.Fail code) => (pure (Except.error code)) | (StepValue.Done v) => (do let __k_scrut_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_eval_state_args rest locals w)); KayoBody.err __k_tr_1); (match __k_scrut_2 with | Option.none => (pure (Except.ok Option.none)) | (Option.some vs) => (pure (Except.ok (Option.some (KayoConcat.kConcat [v] vs))))))))) : KayoBody Unit Unit String (Except String (Option (List CoreVal)))) Except.error : KayoBody Unit Unit Empty (Except String (Option (List CoreVal)))).run (fun _ => .timeout)
def __kayo_fn_eval_wheres (ws : (List CoreWhere)) (locals : (KayoMap Int CoreVal)) (ev : (Option CoreVal)) (w : World) : Outcome WhereStep :=
  ((match ws with | [] => (pure (WhereStep.Matched locals ev)) | ((CoreWhere.Requires «cond») :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_rule_value «cond» "requires-non-bool" locals w)); (match __k_scrut_0 with | (StepValue.Done (CoreVal.Bool true)) => (KayoBody.lift (__kayo_fn_eval_wheres rest locals ev w)) | (StepValue.Done (CoreVal.Bool false)) | (StepValue.Skip ) => (pure WhereStep.Rollback) | (StepValue.Done _) => (pure (WhereStep.Refused "requires-non-bool")) | (StepValue.Fail code) => (pure (WhereStep.Refused code)))) | ((CoreWhere.Let pat ty rhs) :: rest) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_rule_value rhs "where-let-error" locals w)); (match __k_scrut_1 with | (StepValue.Skip ) => (pure WhereStep.Rollback) | (StepValue.Fail code) => (pure (WhereStep.Refused code)) | (StepValue.Done v) => (do let __k_scrut_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_annotate_core_val ty v)); KayoBody.lift (__kayo_fn_match_core_pat pat __k_arg_2 locals)); (match __k_scrut_3 with | (Option.some next) => (KayoBody.lift (__kayo_fn_eval_wheres rest next ev w)) | Option.none => (pure WhereStep.Rollback))))) | ((CoreWhere.Emit e) :: rest) => (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_rule_value e "emit-eval-error" locals w)); (match __k_scrut_4 with | (StepValue.Skip ) => (pure WhereStep.Rollback) | (StepValue.Fail code) => (pure (WhereStep.Refused code)) | (StepValue.Done v) => (KayoBody.lift (__kayo_fn_eval_wheres rest locals (Option.some v) w))))) : KayoBody Unit Unit Empty WhereStep).run (fun _ => .timeout)
def __kayo_fn_init_state (m : CoreMachine) : KayoRes CoreVal :=
  (let __k_scrut_0 := (m).state_decls; (match __k_scrut_0 with | [] => (pure CoreVal.Unit) | ((Variant.Unit n) :: _) => (pure (CoreVal.Ctor (m).name n ([] : List CoreVal))) | ((Variant.Tuple n _) :: _) => (pure (CoreVal.Ctor (m).name n ([] : List CoreVal))) | ((Variant.Record n _) :: _) => (pure (CoreVal.Ctor (m).name n ([] : List CoreVal)))))
def __kayo_fn_list_contains_str (xs : (List String)) (needle : String) : KayoRes Bool :=
  (match xs with | [] => (pure false) | (x :: rest) => (if (x == needle) then (pure true) else (KayoLift.kLift (__kayo_fn_list_contains_str rest needle))))
def __kayo_fn_is_terminal_state (m : CoreMachine) (st : CoreVal) : KayoRes Bool :=
  (match st with | (CoreVal.Ctor _ k _) => (KayoLift.kLift (__kayo_fn_list_contains_str (m).terminals k)) | _ => (pure false))
def __kayo_fn_match_pat_list (ps : (List CorePat)) (vs : (List CoreVal)) (locals : (KayoMap Int CoreVal)) : Outcome (Option (KayoMap Int CoreVal)) :=
  ((match ps with | [] => (match vs with | [] => (pure (Option.some locals)) | _ => (pure Option.none)) | (p :: pr) => (match vs with | (v :: vr) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_match_core_pat p v locals)); (match __k_scrut_0 with | (Option.some next) => (KayoBody.lift (__kayo_fn_match_pat_list pr vr next)) | Option.none => (pure Option.none))) | [] => (pure Option.none))) : KayoBody Unit Unit Empty (Option (KayoMap Int CoreVal))).run (fun _ => .timeout)
def __kayo_fn_match_rule_diffs (diffs : (List CoreTapeDiff)) (tps : (KayoMap String CoreVal)) (locals : (KayoMap Int CoreVal)) : Outcome (Option (KayoMap Int CoreVal)) :=
  ((match diffs with | [] => (pure (Option.some locals)) | (d :: rest) => (let __k_scrut_0 := (KayoMap.get tps (d).tape); (match __k_scrut_0 with | Option.none => (pure Option.none) | (Option.some v) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_match_core_pat (d).pat v locals)); (match __k_scrut_1 with | Option.none => (pure Option.none) | (Option.some next) => (KayoBody.lift (__kayo_fn_match_rule_diffs rest tps next))))))) : KayoBody Unit Unit Empty (Option (KayoMap Int CoreVal))).run (fun _ => .timeout)
def __kayo_fn_match_state_trans (tr : CoreStateTrans) (mname : String) (st : CoreVal) (locals : (KayoMap Int CoreVal)) : Outcome (Option (KayoMap Int CoreVal)) :=
  ((match st with | (CoreVal.Ctor tn k args) => (do let __k_if_0 ← (if (tn == mname) then (pure (k == (tr).from_ctor)) else pure false); if __k_if_0 then (KayoBody.lift (__kayo_fn_match_pat_list (tr).from_pats args locals)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option (KayoMap Int CoreVal))).run (fun _ => .timeout)
def __kayo_fn_next_rule_state (m : CoreMachine) (trans : (Option CoreStateTrans)) (cur : CoreVal) (locals : (KayoMap Int CoreVal)) (w : World) : Outcome (Except String (Option CoreVal)) :=
  (KayoBody.finish ((match trans with | Option.none => (pure (Except.ok (Option.some cur))) | (Option.some tr) => (do let __k_scrut_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_eval_state_args (tr).to_exprs locals w)); KayoBody.err __k_tr_0); (match __k_scrut_1 with | Option.none => (pure (Except.ok Option.none)) | (Option.some args) => (pure (Except.ok (Option.some (CoreVal.Ctor (m).name (tr).to_ctor args))))))) : KayoBody Unit Unit String (Except String (Option CoreVal))) Except.error : KayoBody Unit Unit Empty (Except String (Option CoreVal))).run (fun _ => .timeout)
def __kayo_fn_try_fire_rule (m : CoreMachine) (r : CoreRule) (cur : CoreStep) (w : World) : Outcome FireOutcome :=
  ((do let __k_lv_1 ← (let __k_scrut_0 := (r).trans; (match __k_scrut_0 with | Option.none => (pure (Option.some (KayoMap.empty : KayoMap Int CoreVal))) | (Option.some tr) => (KayoBody.lift (__kayo_fn_match_state_trans tr (m).name (cur).cur_state (KayoMap.empty : KayoMap Int CoreVal))))); (let locals0 := __k_lv_1; (match locals0 with | Option.none => (pure FireOutcome.NotEnabled) | (Option.some l1) => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_match_rule_diffs (r).diffs (cur).tape_vals l1)); (match __k_scrut_2 with | Option.none => (pure FireOutcome.NotEnabled) | (Option.some l2) => (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_eval_wheres (r).wheres l2 Option.none w)); (match __k_scrut_3 with | (WhereStep.Rollback ) => (pure FireOutcome.NotEnabled) | (WhereStep.Refused code) => (pure (FireOutcome.Refused code)) | (WhereStep.Matched l3 ev) => (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_next_rule_state m (r).trans (cur).cur_state l3 w)); (match __k_scrut_4 with | (Except.error code) => (pure (FireOutcome.Refused code)) | (Except.ok Option.none) => (pure FireOutcome.NotEnabled) | (Except.ok (Option.some st)) => (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_apply_diffs (r).diffs m (cur).tape_vals l3 w)); (match __k_scrut_5 with | (Except.error code) => (pure (FireOutcome.Refused code)) | (Except.ok Option.none) => (pure FireOutcome.NotEnabled) | (Except.ok (Option.some next_tapes)) => (pure (FireOutcome.Fired ({ machine_name := (m).name, tape_vals := next_tapes, cur_state := st, event := ev } : CoreStep)))))))))))))) : KayoBody Unit Unit Empty FireOutcome).run (fun _ => .timeout)
def __kayo_fn_try_auto_rules (m : CoreMachine) (rs : (List CoreRule)) (cur : CoreStep) (w : World) : Outcome FireOutcome :=
  ((match rs with | [] => (pure FireOutcome.NotEnabled) | (r :: rest) => (if (r).is_input then (KayoBody.lift (__kayo_fn_try_auto_rules m rest cur w)) else (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_try_fire_rule m r cur w)); (match __k_scrut_0 with | (FireOutcome.NotEnabled ) => (KayoBody.lift (__kayo_fn_try_auto_rules m rest cur w)) | other => (pure other))))) : KayoBody Unit Unit Empty FireOutcome).run (fun _ => .timeout)
@[expose] section
inductive kayo_run_machine_loopIn where
  | call_run_machine_loop (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World)
inductive kayo_run_machine_loopOut where
  | ret_run_machine_loop : (Except String (List CoreStep)) → kayo_run_machine_loopOut
abbrev __kayo_req_run_machine_loop {ε : Type} (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) : KayoBody kayo_run_machine_loopIn kayo_run_machine_loopOut ε (Except String (List CoreStep)) :=
  KayoBody.bind (KayoBody.request (.call_run_machine_loop m fuel trace cur w)) fun
    | .ret_run_machine_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_run_machine_loop (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) : KayoBody kayo_run_machine_loopIn kayo_run_machine_loopOut Empty (Except String (List CoreStep)) :=
  (do let __k_if_0 ← (KayoLift.kLift (__kayo_fn_is_terminal_state m (cur).cur_state)); if __k_if_0 then (pure (Except.ok trace)) else (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_try_auto_rules m (m).rules cur w)); (match __k_scrut_1 with | (FireOutcome.NotEnabled ) => (pure (Except.ok trace)) | (FireOutcome.Refused code) => (pure (Except.error code)) | (FireOutcome.Fired nxt) => (if (decide (fuel <= (0 : Int))) then (pure (Except.error (__kayo_fn_incomplete_fuel_exhausted ))) else (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); (__kayo_req_run_machine_loop m __k_arg_2 (trace ++ [nxt]) nxt w))))))
def kayo_run_machine_loop_body : kayo_run_machine_loopIn → KayoBody kayo_run_machine_loopIn kayo_run_machine_loopOut Empty kayo_run_machine_loopOut
  | .call_run_machine_loop m fuel trace cur w => do let v ← __kayo_body_run_machine_loop m fuel trace cur w; pure (.ret_run_machine_loop v)
def kayo_run_machine_loop_step (r : kayo_run_machine_loopIn → Outcome kayo_run_machine_loopOut) (s : kayo_run_machine_loopIn) := (kayo_run_machine_loop_body s).run r
theorem kayo_run_machine_loop_fuel_mono : FuelMono (runFuel kayo_run_machine_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_run_machine_loop_body)
def __kayo_fn_run_machine_loop_fuel (fuel' : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) : Outcome (Except String (List CoreStep)) := do
  match ← runFuel kayo_run_machine_loop_step fuel' (.call_run_machine_loop m fuel trace cur w) with
  | .ret_run_machine_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_run_machine_loop := @__kayo_fn_run_machine_loop_fuel
def __kayo_fn_run_machine_loop (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) : Outcome (Except String (List CoreStep)) := __kayo_fn_run_machine_loop_fuel defaultFuel m fuel trace cur w
end
@[expose] def __kayo_fn_run_core_machine (m : CoreMachine) (init_tapes : (KayoMap String CoreVal)) (w : World) : Outcome (Except String (List CoreStep)) :=
  ((do let __k_lv_1 ← (do let __k_sf_0 ← (KayoLift.kLift (__kayo_fn_init_state m)); pure ({ machine_name := (m).name, tape_vals := init_tapes, cur_state := __k_sf_0, event := Option.none } : CoreStep)); (let s0 := __k_lv_1; (KayoBody.lift (__kayo_fn_run_machine_loop_fuel irMachineDispatcherFuel m (__kayo_fn_machine_steps_limit ) [s0] s0 w)))) : KayoBody Unit Unit Empty (Except String (List CoreStep))).run (fun _ => .timeout)

theorem run_machine_loop_zero (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    __kayo_fn_run_machine_loop_fuel 0 m fuel trace cur w = .timeout := rfl

theorem run_machine_loop_raw_succ (__k : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    runFuel kayo_run_machine_loop_step (__k + 1) (.call_run_machine_loop m fuel trace cur w) =
      tagOutcome kayo_run_machine_loopOut.ret_run_machine_loop (KayoProg.run (__kayo_body_run_machine_loop m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_run_machine_loop m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k) kayo_run_machine_loopOut.ret_run_machine_loop

theorem run_machine_loop_succ (__k : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    __kayo_fn_run_machine_loop_fuel (__k + 1) m fuel trace cur w = KayoProg.run (__kayo_body_run_machine_loop m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k) := by
  unfold __kayo_fn_run_machine_loop_fuel
  rw [run_machine_loop_raw_succ]
  cases KayoProg.run (__kayo_body_run_machine_loop m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k) <;> rfl

theorem run_machine_loop_dispatch (__k : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    runFuel kayo_run_machine_loop_step __k (.call_run_machine_loop m fuel trace cur w) = tagOutcome kayo_run_machine_loopOut.ret_run_machine_loop (__kayo_fn_run_machine_loop_fuel __k m fuel trace cur w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [run_machine_loop_raw_succ, run_machine_loop_succ]

theorem run_machine_loop_request_eval {ε : Type} (__k : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    KayoProg.eval (__kayo_req_run_machine_loop (ε := ε) m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k) =
      match __kayo_fn_run_machine_loop_fuel __k m fuel trace cur w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_run_machine_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, run_machine_loop_dispatch]
  cases __kayo_fn_run_machine_loop_fuel __k m fuel trace cur w <;> rfl

theorem run_machine_loop_request_run (__k : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    KayoProg.run (__kayo_req_run_machine_loop (ε := Empty) m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k) = __kayo_fn_run_machine_loop_fuel __k m fuel trace cur w := by
  unfold KayoProg.run
  rw [run_machine_loop_request_eval]
  cases __kayo_fn_run_machine_loop_fuel __k m fuel trace cur w <;> rfl

theorem ordinary_dispatcher_budget : defaultFuel = 4096 := by decide
theorem machine_dispatcher_budget : irMachineDispatcherFuel = 10001 := by decide
theorem machine_step_limit : __kayo_fn_machine_steps_limit = 200000 := rfl

theorem machine_zero_dispatcher (m : CoreMachine) (remaining : Int) (tr : List CoreStep)
    (s : CoreStep) (w : World) :
    __kayo_fn_run_machine_loop_fuel 0 m remaining tr s w = .timeout :=
  run_machine_loop_zero m remaining tr s w

theorem machine_zero_counter (k : Nat) (m : CoreMachine) (tr : List CoreStep) (s : CoreStep) (w : World)
    {next : CoreStep} (ht : __kayo_fn_is_terminal_state m s.cur_state = .ok false)
    (hf : __kayo_fn_try_auto_rules m m.rules s w = .ok (.Fired next)) :
    __kayo_fn_run_machine_loop_fuel (k + 1) m 0 tr s w =
      .ok (.error __kayo_fn_incomplete_fuel_exhausted) := by
  rw [run_machine_loop_succ]
  simp only [__kayo_body_run_machine_loop, ht, hf, KayoProg.run_bind, KayoProg.run_kLift,
    KayoBody.lift, KayoProg.run_lift, Bool.false_eq_true, ↓reduceIte]
  rfl

def AlwaysFires (m : CoreMachine) (w : World) : Prop :=
  ∀ s : CoreStep, __kayo_fn_is_terminal_state m s.cur_state = .ok false ∧
    ∃ next, __kayo_fn_try_auto_rules m m.rules s w = .ok (.Fired next)

theorem machine_firing_step (m : CoreMachine) (w : World) (fires : AlwaysFires m w)
    (n k : Nat) (tr : List CoreStep) (s : CoreStep) :
    ∃ next, __kayo_fn_run_machine_loop_fuel (k + 1) m (Int.ofNat (n + 1)) tr s w =
      __kayo_fn_run_machine_loop_fuel k m (Int.ofNat n) (tr ++ [next]) next w := by
  obtain ⟨ht, next, hf⟩ := fires s
  refine ⟨next, ?_⟩
  rw [run_machine_loop_succ]
  have sub : KayoInt.kSub (Int.ofNat (n + 1)) 1 = .ok (Int.ofNat n) := by
    change KayoRes.ok (Int.ofNat (n + 1) - 1) = _
    congr 1
    change ((n : Int) + 1) - 1 = (n : Int)
    omega
  have pos : ¬ Int.ofNat (n + 1) ≤ 0 := by
    change ¬ (n : Int) + 1 ≤ 0
    omega
  simp only [__kayo_body_run_machine_loop, decide_eq_true_eq, pos, ht, hf, sub,
    KayoProg.run_bind, KayoProg.run_kLift, KayoBody.lift, KayoProg.run_lift,
    Bool.false_eq_true, ↓reduceIte, run_machine_loop_request_run]

theorem machine_limit_exact (m : CoreMachine) (w : World) (fires : AlwaysFires m w)
    (n : Nat) (tr : List CoreStep) (s : CoreStep) :
    __kayo_fn_run_machine_loop_fuel (n + 1) m (Int.ofNat n) tr s w =
      .ok (.error __kayo_fn_incomplete_fuel_exhausted) := by
  induction n generalizing tr s with
  | zero =>
    obtain ⟨ht, next, hf⟩ := fires s
    exact machine_zero_counter 0 m tr s w ht hf
  | succ n ih =>
    obtain ⟨next, h⟩ := machine_firing_step m w fires n (n + 1) tr s
    exact h.trans (ih _ _)

theorem machine_limit_one_short (m : CoreMachine) (w : World) (fires : AlwaysFires m w)
    (n : Nat) (tr : List CoreStep) (s : CoreStep) :
    __kayo_fn_run_machine_loop_fuel n m (Int.ofNat n) tr s w = .timeout := by
  induction n generalizing tr s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨next, h⟩ := machine_firing_step m w fires n n tr s
    exact h.trans (ih _ _)

end KayoSpec.IrSpec
