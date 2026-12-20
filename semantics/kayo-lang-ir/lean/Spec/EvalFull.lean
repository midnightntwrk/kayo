module
public import Spec.Types
public import Spec.CoreAst
public import Spec.EvalCore

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
structure EvalHookEntry where
  hook_ns : String
  op_name : String
  args : (List CoreVal)
  result : CoreVal
inductive FireOutcome where
  | Fired : CoreStep → FireOutcome
  | NotEnabled : FireOutcome
  | Refused : String → FireOutcome
inductive WhereStep where
  | Matched : (KayoMap Int CoreVal) → (Option CoreVal) → WhereStep
  | Rollback : WhereStep
  | Refused : String → WhereStep

end KayoSpec
end

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
def __kayo_canon_EvalHookEntry (x : EvalHookEntry) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(EvalHookEntry{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a2)), ("hook_ns: " ++ (KayoCanon.kCanon a0)), ("op_name: " ++ (KayoCanon.kCanon a1)), ("result: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon EvalHookEntry := ⟨__kayo_canon_EvalHookEntry⟩
instance : Repr EvalHookEntry where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_EvalHookEntry (x y : EvalHookEntry) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp EvalHookEntry := ⟨__kayo_cmp_EvalHookEntry⟩
instance : BEq EvalHookEntry := ⟨fun x y => __kayo_cmp_EvalHookEntry x y == .eq⟩
instance : KayoKeyOrd EvalHookEntry := ⟨fun x y => __kayo_cmp_EvalHookEntry x y == .lt⟩
def __kayo_canon_FireOutcome (x : FireOutcome) : String :=
  match x with
  | .Fired a0 => "ctor(FireOutcome::Fired(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NotEnabled => "ctor(FireOutcome::NotEnabled" ++ String.intercalate ", " [] ++ ")"
  | .Refused a0 => "ctor(FireOutcome::Refused(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon FireOutcome := ⟨__kayo_canon_FireOutcome⟩
instance : Repr FireOutcome where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_FireOutcome : FireOutcome → Nat
  | .Fired _ => 0
  | .NotEnabled => 1
  | .Refused _ => 2
def __kayo_cmp_FireOutcome (x y : FireOutcome) : Ordering :=
  match x with
  | .Fired a0 => match y with | .Fired b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_FireOutcome y)
  | .NotEnabled => match y with | .NotEnabled => Ordering.eq | _ => compare 1 (__kayo_tag_FireOutcome y)
  | .Refused a0 => match y with | .Refused b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_FireOutcome y)
instance : KayoCmp FireOutcome := ⟨__kayo_cmp_FireOutcome⟩
instance : BEq FireOutcome := ⟨fun x y => __kayo_cmp_FireOutcome x y == .eq⟩
instance : KayoKeyOrd FireOutcome := ⟨fun x y => __kayo_cmp_FireOutcome x y == .lt⟩
def __kayo_canon_WhereStep (x : WhereStep) : String :=
  match x with
  | .Matched a0 a1 => "ctor(WhereStep::Matched(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Rollback => "ctor(WhereStep::Rollback" ++ String.intercalate ", " [] ++ ")"
  | .Refused a0 => "ctor(WhereStep::Refused(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon WhereStep := ⟨__kayo_canon_WhereStep⟩
instance : Repr WhereStep where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_WhereStep : WhereStep → Nat
  | .Matched _ _ => 0
  | .Rollback => 1
  | .Refused _ => 2
def __kayo_cmp_WhereStep (x y : WhereStep) : Ordering :=
  match x with
  | .Matched a0 a1 => match y with | .Matched b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_WhereStep y)
  | .Rollback => match y with | .Rollback => Ordering.eq | _ => compare 1 (__kayo_tag_WhereStep y)
  | .Refused a0 => match y with | .Refused b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_WhereStep y)
instance : KayoCmp WhereStep := ⟨__kayo_cmp_WhereStep⟩
instance : BEq WhereStep := ⟨fun x y => __kayo_cmp_WhereStep x y == .eq⟩
instance : KayoKeyOrd WhereStep := ⟨fun x y => __kayo_cmp_WhereStep x y == .lt⟩

end KayoSpec
end

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
def __kayo_fn_is_readonly_tape (ts : (List CoreTape)) (name : String) : KayoRes Bool :=
  (match ts with | [] => (pure false) | (t :: rest) => (if ((t).name == name) then (pure (t).is_readonly) else (KayoLift.kLift (__kayo_fn_is_readonly_tape rest name))))
def __kayo_fn_tape_type (ts : (List CoreTape)) (name : String) : KayoRes (Option CoreTy) :=
  (match ts with | [] => (pure Option.none) | (t :: rest) => (if ((t).name == name) then (pure (Option.some (t).ty)) else (KayoLift.kLift (__kayo_fn_tape_type rest name))))
def __kayo_fn_apply_diffs (diffs : (List CoreTapeDiff)) (m : CoreMachine) (tps : (KayoMap String CoreVal)) (locals : (KayoMap Int CoreVal)) (w : World) : Outcome (Except String (KayoMap String CoreVal)) :=
  (KayoBody.finish ((match diffs with | [] => (pure (Except.ok tps)) | (d :: rest) => (let __k_scrut_0 := (d).after; (match __k_scrut_0 with | (MaybeExpr.Absent ) => (KayoBody.lift (__kayo_fn_apply_diffs rest m tps locals w)) | (MaybeExpr.Present rhs) => (do let __k_if_1 ← (KayoLift.kLift (__kayo_fn_is_readonly_tape (m).tape_decls (d).tape)); if __k_if_1 then (pure (Except.error "readonly-tape-write")) else (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_eval_core_expr_with_locals rhs locals w)); KayoBody.err __k_tr_2); (let raw := __k_lv_3; (do let __k_lv_5 ← (do let __k_scrut_4 ← (KayoLift.kLift (__kayo_fn_tape_type (m).tape_decls (d).tape)); (match __k_scrut_4 with | (Option.some ty) => (KayoBody.lift (__kayo_fn_annotate_core_val ty raw)) | Option.none => (pure raw))); (let coerced := __k_lv_5; (KayoBody.lift (__kayo_fn_apply_diffs rest m (KayoMap.insert tps (d).tape coerced) locals w)))))))))) : KayoBody Unit Unit String (Except String (KayoMap String CoreVal))) Except.error : KayoBody Unit Unit Empty (Except String (KayoMap String CoreVal))).run (fun _ => .timeout)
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
@[expose] def __kayo_fn_eval_full_program (prog : CoreProgramFull) : Outcome (Except String String) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_make_world (prog).fns (KayoMap.empty : KayoMap String CoreVal))); (let w0 := __k_lv_0; (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_eval_core_consts (prog).consts w0)); KayoBody.err __k_tr_1); (let w1 := __k_lv_2; (let __k_scrut_3 := (prog).tests; (match __k_scrut_3 with | [] => (pure (Except.ok "unit")) | (t :: _) => (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_eval_hook_binds (t).hook_binds w1)); KayoBody.err __k_tr_4); (let _binds := __k_lv_5; (do let __k_lv_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_eval_core_expr_with_locals (t).body (KayoMap.empty : KayoMap Int CoreVal) w1)); KayoBody.err __k_tr_6); (let v := __k_lv_7; (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_render_core_val v)); pure (Except.ok __k_arg_8)))))))))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_fn_eval_wheres (ws : (List CoreWhere)) (locals : (KayoMap Int CoreVal)) (ev : (Option CoreVal)) (w : World) : Outcome WhereStep :=
  ((match ws with | [] => (pure (WhereStep.Matched locals ev)) | ((CoreWhere.Requires «cond») :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_eval_core_expr_with_locals «cond» locals w)); (match __k_scrut_0 with | (Except.ok (CoreVal.Bool true)) => (KayoBody.lift (__kayo_fn_eval_wheres rest locals ev w)) | (Except.ok (CoreVal.Bool false)) => (pure WhereStep.Rollback) | (Except.ok _) => (pure (WhereStep.Refused "requires-non-bool")) | (Except.error code) => (pure (WhereStep.Refused code)))) | ((CoreWhere.Let pat ty rhs) :: rest) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_eval_core_expr_with_locals rhs locals w)); (match __k_scrut_1 with | (Except.error code) => (pure (WhereStep.Refused code)) | (Except.ok v) => (do let __k_scrut_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_annotate_core_val ty v)); KayoBody.lift (__kayo_fn_match_core_pat pat __k_arg_2 locals)); (match __k_scrut_3 with | (Option.some next) => (KayoBody.lift (__kayo_fn_eval_wheres rest next ev w)) | Option.none => (pure WhereStep.Rollback))))) | ((CoreWhere.Emit e) :: rest) => (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_eval_core_expr_with_locals e locals w)); (match __k_scrut_4 with | (Except.error code) => (pure (WhereStep.Refused code)) | (Except.ok v) => (KayoBody.lift (__kayo_fn_eval_wheres rest locals (Option.some v) w))))) : KayoBody Unit Unit Empty WhereStep).run (fun _ => .timeout)
def __kayo_fn_init_state (m : CoreMachine) : KayoRes CoreVal :=
  (let __k_scrut_0 := (m).state_decls; (match __k_scrut_0 with | [] => (pure CoreVal.Unit) | ((Variant.Unit n) :: _) => (pure (CoreVal.Ctor (m).name n ([] : List CoreVal))) | ((Variant.Tuple n _) :: _) => (pure (CoreVal.Ctor (m).name n ([] : List CoreVal))) | ((Variant.Record n _) :: _) => (pure (CoreVal.Ctor (m).name n ([] : List CoreVal)))))
def __kayo_fn_list_contains_str (xs : (List String)) (needle : String) : KayoRes Bool :=
  (match xs with | [] => (pure false) | (x :: rest) => (if (x == needle) then (pure true) else (KayoLift.kLift (__kayo_fn_list_contains_str rest needle))))
def __kayo_fn_is_terminal_state (m : CoreMachine) (st : CoreVal) : KayoRes Bool :=
  (match st with | (CoreVal.Ctor _ k _) => (KayoLift.kLift (__kayo_fn_list_contains_str (m).terminals k)) | _ => (pure false))
@[expose] def __kayo_fn_lookup_hook_bind (entries : (List EvalHookEntry)) (hook_ns : String) (op_name : String) (args : (List CoreVal)) : KayoRes (Option CoreVal) :=
  (match entries with | [] => (pure Option.none) | (e :: rest) => (do let __k_if_1 ← (do let __k_sc_0 ← (if ((e).hook_ns == hook_ns) then (pure ((e).op_name == op_name)) else pure false); if __k_sc_0 then (pure ((e).args == args)) else pure false); if __k_if_1 then (pure (Option.some (e).result)) else (KayoLift.kLift (__kayo_fn_lookup_hook_bind rest hook_ns op_name args))))
def __kayo_fn_match_pat_list (ps : (List CorePat)) (vs : (List CoreVal)) (locals : (KayoMap Int CoreVal)) : Outcome (Option (KayoMap Int CoreVal)) :=
  ((match ps with | [] => (match vs with | [] => (pure (Option.some locals)) | _ => (pure Option.none)) | (p :: pr) => (match vs with | (v :: vr) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_match_core_pat p v locals)); (match __k_scrut_0 with | (Option.some next) => (KayoBody.lift (__kayo_fn_match_pat_list pr vr next)) | Option.none => (pure Option.none))) | [] => (pure Option.none))) : KayoBody Unit Unit Empty (Option (KayoMap Int CoreVal))).run (fun _ => .timeout)
def __kayo_fn_match_rule_diffs (diffs : (List CoreTapeDiff)) (tps : (KayoMap String CoreVal)) (locals : (KayoMap Int CoreVal)) : Outcome (Option (KayoMap Int CoreVal)) :=
  ((match diffs with | [] => (pure (Option.some locals)) | (d :: rest) => (let __k_scrut_0 := (KayoMap.get tps (d).tape); (match __k_scrut_0 with | Option.none => (pure Option.none) | (Option.some v) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_match_core_pat (d).pat v locals)); (match __k_scrut_1 with | Option.none => (pure Option.none) | (Option.some next) => (KayoBody.lift (__kayo_fn_match_rule_diffs rest tps next))))))) : KayoBody Unit Unit Empty (Option (KayoMap Int CoreVal))).run (fun _ => .timeout)
def __kayo_fn_match_state_trans (tr : CoreStateTrans) (mname : String) (st : CoreVal) (locals : (KayoMap Int CoreVal)) : Outcome (Option (KayoMap Int CoreVal)) :=
  ((match st with | (CoreVal.Ctor tn k args) => (do let __k_if_0 ← (if (tn == mname) then (pure (k == (tr).from_ctor)) else pure false); if __k_if_0 then (KayoBody.lift (__kayo_fn_match_pat_list (tr).from_pats args locals)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option (KayoMap Int CoreVal))).run (fun _ => .timeout)
def __kayo_fn_try_fire_rule (m : CoreMachine) (r : CoreRule) (cur : CoreStep) (w : World) : Outcome FireOutcome :=
  ((do let __k_lv_1 ← (let __k_scrut_0 := (r).trans; (match __k_scrut_0 with | Option.none => (pure (Option.some (KayoMap.empty : KayoMap Int CoreVal))) | (Option.some tr) => (KayoBody.lift (__kayo_fn_match_state_trans tr (m).name (cur).cur_state (KayoMap.empty : KayoMap Int CoreVal))))); (let locals0 := __k_lv_1; (match locals0 with | Option.none => (pure FireOutcome.NotEnabled) | (Option.some l1) => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_match_rule_diffs (r).diffs (cur).tape_vals l1)); (match __k_scrut_2 with | Option.none => (pure FireOutcome.NotEnabled) | (Option.some l2) => (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_eval_wheres (r).wheres l2 Option.none w)); (match __k_scrut_3 with | (WhereStep.Rollback ) => (pure FireOutcome.NotEnabled) | (WhereStep.Refused code) => (pure (FireOutcome.Refused code)) | (WhereStep.Matched l3 ev) => (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_apply_diffs (r).diffs m (cur).tape_vals l3 w)); (match __k_scrut_4 with | (Except.error code) => (pure (FireOutcome.Refused code)) | (Except.ok next_tapes) => (let __k_scrut_5 := (r).trans; (match __k_scrut_5 with | Option.none => (pure (FireOutcome.Fired ({ machine_name := (m).name, tape_vals := next_tapes, cur_state := (cur).cur_state, event := ev } : CoreStep))) | (Option.some tr) => (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_eval_expr_list_full (tr).to_exprs l3 w)); (match __k_scrut_6 with | (Except.error code) => (pure (FireOutcome.Refused code)) | (Except.ok st_args) => (pure (FireOutcome.Fired ({ machine_name := (m).name, tape_vals := next_tapes, cur_state := (CoreVal.Ctor (m).name (tr).to_ctor st_args), event := ev } : CoreStep)))))))))))))))) : KayoBody Unit Unit Empty FireOutcome).run (fun _ => .timeout)
def __kayo_fn_try_auto_rules (m : CoreMachine) (rs : (List CoreRule)) (cur : CoreStep) (w : World) : Outcome FireOutcome :=
  ((match rs with | [] => (pure FireOutcome.NotEnabled) | (r :: rest) => (if (r).is_input then (KayoBody.lift (__kayo_fn_try_auto_rules m rest cur w)) else (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_try_fire_rule m r cur w)); (match __k_scrut_0 with | (FireOutcome.NotEnabled ) => (KayoBody.lift (__kayo_fn_try_auto_rules m rest cur w)) | other => (pure other))))) : KayoBody Unit Unit Empty FireOutcome).run (fun _ => .timeout)
inductive kayo_run_machine_loopIn where
  | call_run_machine_loop (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World)
inductive kayo_run_machine_loopOut where
  | ret_run_machine_loop : (Except String (List CoreStep)) → kayo_run_machine_loopOut
abbrev __kayo_req_run_machine_loop {ε : Type} (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) : KayoBody kayo_run_machine_loopIn kayo_run_machine_loopOut ε (Except String (List CoreStep)) :=
  KayoBody.bind (KayoBody.request (.call_run_machine_loop m fuel trace cur w)) fun
    | .ret_run_machine_loop v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_run_machine_loop (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) : KayoBody kayo_run_machine_loopIn kayo_run_machine_loopOut Empty (Except String (List CoreStep)) :=
  (if (decide (fuel <= (0 : Int))) then (pure (Except.error "machine-step-limit")) else (do let __k_if_0 ← (KayoLift.kLift (__kayo_fn_is_terminal_state m (cur).cur_state)); if __k_if_0 then (pure (Except.ok trace)) else (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_try_auto_rules m (m).rules cur w)); (match __k_scrut_1 with | (FireOutcome.NotEnabled ) => (pure (Except.ok trace)) | (FireOutcome.Refused code) => (pure (Except.error code)) | (FireOutcome.Fired nxt) => (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); (__kayo_req_run_machine_loop m __k_arg_2 (trace ++ [nxt]) nxt w))))))
def kayo_run_machine_loop_body : kayo_run_machine_loopIn → KayoBody kayo_run_machine_loopIn kayo_run_machine_loopOut Empty kayo_run_machine_loopOut
  | .call_run_machine_loop m fuel trace cur w => do let v ← __kayo_body_run_machine_loop m fuel trace cur w; pure (.ret_run_machine_loop v)
def kayo_run_machine_loop_step (r : kayo_run_machine_loopIn → Outcome kayo_run_machine_loopOut) (s : kayo_run_machine_loopIn) := (kayo_run_machine_loop_body s).run r
theorem kayo_run_machine_loop_fuel_mono : FuelMono (runFuel kayo_run_machine_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_run_machine_loop_body)
def __kayo_fn_run_machine_loop_fuel (fuel' : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) : Outcome (Except String (List CoreStep)) := do
  match ← runFuel kayo_run_machine_loop_step fuel' (.call_run_machine_loop m fuel trace cur w) with
  | .ret_run_machine_loop v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_run_machine_loop (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) : Outcome (Except String (List CoreStep)) := __kayo_fn_run_machine_loop_fuel defaultFuel m fuel trace cur w
@[expose] def __kayo_fn_run_core_machine (m : CoreMachine) (init_tapes : (KayoMap String CoreVal)) (w : World) : Outcome (Except String (List CoreStep)) :=
  ((do let __k_lv_1 ← (do let __k_sf_0 ← (KayoLift.kLift (__kayo_fn_init_state m)); pure ({ machine_name := (m).name, tape_vals := init_tapes, cur_state := __k_sf_0, event := Option.none } : CoreStep)); (let s0 := __k_lv_1; (KayoBody.lift (__kayo_fn_run_machine_loop m (10000 : Int) [s0] s0 w)))) : KayoBody Unit Unit Empty (Except String (List CoreStep))).run (fun _ => .timeout)

end KayoSpec
