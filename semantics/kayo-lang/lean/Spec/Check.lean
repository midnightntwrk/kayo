module
public import Spec.CheckDecls
public import Spec.CheckCmp
public import Spec.CheckCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Elaborate
public import Spec.EvalBase
public import RegexSpec.Regex
public import Spec.Helpers
public import Spec.Tyforms
public import Spec.Usefulness
public import Spec.Verify

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
def __kayo_fn_accept_elaborated (decls : (List KTopItem)) (entries : (KayoMap String (KayoMap String (KayoMap String KType)))) («elab» : KProgram) (src : KProgram) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_verify_elaborated decls entries «elab» src)); KayoBody.err __k_tr_0); (do let __k_if_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_verify_env decls)); KayoBody.lift (__kayo_fn_program_covered __k_arg_2 «elab»)); if __k_if_3 then (pure (Except.ok ())) else (pure (Except.error "elab-verify-failed")))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_list_elem_exprs (es : (List KListElem)) : (List KExpr) :=
  Id.run ((do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let el := __fold_el_1; (do let __k_e_3 ← (match el with | (KListElem.Expr e) => (pure e) | (KListElem.Spread e) => (pure e)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) : Id (List KExpr))
@[expose] section
inductive kayo_unwrap_trivial_blockIn where
  | call_unwrap_trivial_block (e : KExpr)
inductive kayo_unwrap_trivial_blockOut where
  | ret_unwrap_trivial_block : KExpr → kayo_unwrap_trivial_blockOut
abbrev __kayo_req_unwrap_trivial_block {ε : Type} (e : KExpr) : KayoBody kayo_unwrap_trivial_blockIn kayo_unwrap_trivial_blockOut ε KExpr :=
  KayoBody.bind (KayoBody.request (.call_unwrap_trivial_block e)) fun
    | .ret_unwrap_trivial_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unwrap_trivial_block (e : KExpr) : KayoBody kayo_unwrap_trivial_blockIn kayo_unwrap_trivial_blockOut Empty KExpr :=
  (match e with | (KExpr.Block (KBlock.Tail inner)) => ((__kayo_req_unwrap_trivial_block inner)) | _ => (pure e))
def kayo_unwrap_trivial_block_body : kayo_unwrap_trivial_blockIn → KayoBody kayo_unwrap_trivial_blockIn kayo_unwrap_trivial_blockOut Empty kayo_unwrap_trivial_blockOut
  | .call_unwrap_trivial_block e => do let v ← __kayo_body_unwrap_trivial_block e; pure (.ret_unwrap_trivial_block v)
def kayo_unwrap_trivial_block_step (r : kayo_unwrap_trivial_blockIn → Outcome kayo_unwrap_trivial_blockOut) (s : kayo_unwrap_trivial_blockIn) := (kayo_unwrap_trivial_block_body s).run r
theorem kayo_unwrap_trivial_block_fuel_mono : FuelMono (runFuel kayo_unwrap_trivial_block_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unwrap_trivial_block_body)
def __kayo_fn_unwrap_trivial_block_fuel (fuel : Nat) (e : KExpr) : Outcome KExpr := do
  match ← runFuel kayo_unwrap_trivial_block_step fuel (.call_unwrap_trivial_block e) with
  | .ret_unwrap_trivial_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unwrap_trivial_block := @__kayo_fn_unwrap_trivial_block_fuel
def __kayo_fn_unwrap_trivial_block (e : KExpr) : Outcome KExpr := __kayo_fn_unwrap_trivial_block_fuel defaultFuel e
end
@[expose] section
inductive kayo_all_direct_readsIn where
  | call_all_direct_reads (es : (List KExpr))
  | call_direct_reads (e : KExpr)
  | call_pipe_target_reads (target : KExpr)
inductive kayo_all_direct_readsOut where
  | ret_all_direct_reads : (List String) → kayo_all_direct_readsOut
  | ret_direct_reads : (List String) → kayo_all_direct_readsOut
  | ret_pipe_target_reads : (List String) → kayo_all_direct_readsOut
abbrev __kayo_req_all_direct_reads {ε : Type} (es : (List KExpr)) : KayoBody kayo_all_direct_readsIn kayo_all_direct_readsOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_all_direct_reads es)) fun
    | .ret_all_direct_reads v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_direct_reads {ε : Type} (e : KExpr) : KayoBody kayo_all_direct_readsIn kayo_all_direct_readsOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_direct_reads e)) fun
    | .ret_direct_reads v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_pipe_target_reads {ε : Type} (target : KExpr) : KayoBody kayo_all_direct_readsIn kayo_all_direct_readsOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_pipe_target_reads target)) fun
    | .ret_pipe_target_reads v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_all_direct_reads (es : (List KExpr)) : KayoBody kayo_all_direct_readsIn kayo_all_direct_readsOut Empty (List String) :=
  (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc e => (do let __k_b_2 ← ((__kayo_req_direct_reads e)); pure (acc ++ __k_b_2))) __k_fi_1)
def __kayo_body_direct_reads (e : KExpr) : KayoBody kayo_all_direct_readsIn kayo_all_direct_readsOut Empty (List String) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_unwrap_trivial_block e)); (match __k_scrut_0 with | (KExpr.Var x) => (pure [x]) | (KExpr.Pipe a target) => (do let __k_a_1 ← ((__kayo_req_direct_reads a)); let __k_b_2 ← ((__kayo_req_pipe_target_reads target)); pure (__k_a_1 ++ __k_b_2)) | (KExpr.Inst _ target) => ((__kayo_req_direct_reads target)) | (KExpr.Turbofish n ts tail) => ((__kayo_req_direct_reads (__kayo_fn_turbofish_inst n ts tail))) | (KExpr.Call _ args) | (KExpr.QualCall _ _ args) => ((__kayo_req_all_direct_reads args)) | (KExpr.Tuple a rest) => (do let __k_a_3 ← ((__kayo_req_direct_reads a)); let __k_b_4 ← ((__kayo_req_all_direct_reads rest)); pure (__k_a_3 ++ __k_b_4)) | (KExpr.List es) => ((__kayo_req_all_direct_reads (__kayo_fn_list_elem_exprs es))) | (KExpr.Field a _) | (KExpr.Index a _) | (KExpr.Neg a) | (KExpr.Not a) => ((__kayo_req_direct_reads a)) | (KExpr.Mul a b) | (KExpr.Div a b) | (KExpr.Rem a b) | (KExpr.Add a b) | (KExpr.Sub a b) | (KExpr.Concat a b) | (KExpr.Shl a b) | (KExpr.Shr a b) | (KExpr.BitAnd a b) | (KExpr.BitXor a b) | (KExpr.BitOr a b) | (KExpr.Eq a b) | (KExpr.Ne a b) | (KExpr.Lt a b) | (KExpr.Le a b) | (KExpr.Gt a b) | (KExpr.Ge a b) | (KExpr.And a b) | (KExpr.Or a b) | (KExpr.Implies a b) => (do let __k_a_5 ← ((__kayo_req_direct_reads a)); let __k_b_6 ← ((__kayo_req_direct_reads b)); pure (__k_a_5 ++ __k_b_6)) | _ => (pure ([] : List String))))
def __kayo_body_pipe_target_reads (target : KExpr) : KayoBody kayo_all_direct_readsIn kayo_all_direct_readsOut Empty (List String) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_unwrap_trivial_block target)); (match __k_scrut_0 with | (KExpr.Var _) => (pure ([] : List String)) | (KExpr.Inst _ inner) => ((__kayo_req_pipe_target_reads inner)) | (KExpr.Turbofish n ts tail) => ((__kayo_req_pipe_target_reads (__kayo_fn_turbofish_inst n ts tail))) | other => ((__kayo_req_direct_reads other))))
def kayo_all_direct_reads_body : kayo_all_direct_readsIn → KayoBody kayo_all_direct_readsIn kayo_all_direct_readsOut Empty kayo_all_direct_readsOut
  | .call_all_direct_reads es => do let v ← __kayo_body_all_direct_reads es; pure (.ret_all_direct_reads v)
  | .call_direct_reads e => do let v ← __kayo_body_direct_reads e; pure (.ret_direct_reads v)
  | .call_pipe_target_reads target => do let v ← __kayo_body_pipe_target_reads target; pure (.ret_pipe_target_reads v)
def kayo_all_direct_reads_step (r : kayo_all_direct_readsIn → Outcome kayo_all_direct_readsOut) (s : kayo_all_direct_readsIn) := (kayo_all_direct_reads_body s).run r
theorem kayo_all_direct_reads_fuel_mono : FuelMono (runFuel kayo_all_direct_reads_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_all_direct_reads_body)
theorem kayo_all_direct_reads_step_eq (__r : kayo_all_direct_readsIn → Outcome kayo_all_direct_readsOut) (es : (List KExpr)) :
    kayo_all_direct_reads_step __r (.call_all_direct_reads es) =
      KayoProg.run (do let v ← __kayo_body_all_direct_reads es; pure (.ret_all_direct_reads v)) __r := rfl
abbrev kayo_direct_readsIn := kayo_all_direct_readsIn
abbrev kayo_direct_readsOut := kayo_all_direct_readsOut
abbrev kayo_direct_reads_step := kayo_all_direct_reads_step
theorem kayo_direct_reads_fuel_mono : FuelMono (runFuel kayo_direct_reads_step) := kayo_all_direct_reads_fuel_mono
theorem kayo_direct_reads_step_eq (__r : kayo_all_direct_readsIn → Outcome kayo_all_direct_readsOut) (e : KExpr) :
    kayo_direct_reads_step __r (.call_direct_reads e) =
      KayoProg.run (do let v ← __kayo_body_direct_reads e; pure (.ret_direct_reads v)) __r := rfl
abbrev kayo_pipe_target_readsIn := kayo_all_direct_readsIn
abbrev kayo_pipe_target_readsOut := kayo_all_direct_readsOut
abbrev kayo_pipe_target_reads_step := kayo_all_direct_reads_step
theorem kayo_pipe_target_reads_fuel_mono : FuelMono (runFuel kayo_pipe_target_reads_step) := kayo_all_direct_reads_fuel_mono
theorem kayo_pipe_target_reads_step_eq (__r : kayo_all_direct_readsIn → Outcome kayo_all_direct_readsOut) (target : KExpr) :
    kayo_pipe_target_reads_step __r (.call_pipe_target_reads target) =
      KayoProg.run (do let v ← __kayo_body_pipe_target_reads target; pure (.ret_pipe_target_reads v)) __r := rfl
def __kayo_fn_all_direct_reads_fuel (fuel : Nat) (es : (List KExpr)) : Outcome (List String) := do
  match ← runFuel kayo_all_direct_reads_step fuel (.call_all_direct_reads es) with
  | .ret_all_direct_reads v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_all_direct_reads := @__kayo_fn_all_direct_reads_fuel
def __kayo_fn_all_direct_reads (es : (List KExpr)) : Outcome (List String) := __kayo_fn_all_direct_reads_fuel defaultFuel es
def __kayo_fn_direct_reads_fuel (fuel : Nat) (e : KExpr) : Outcome (List String) := do
  match ← runFuel kayo_all_direct_reads_step fuel (.call_direct_reads e) with
  | .ret_direct_reads v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_direct_reads := @__kayo_fn_direct_reads_fuel
def __kayo_fn_direct_reads (e : KExpr) : Outcome (List String) := __kayo_fn_direct_reads_fuel defaultFuel e
def __kayo_fn_pipe_target_reads_fuel (fuel : Nat) (target : KExpr) : Outcome (List String) := do
  match ← runFuel kayo_all_direct_reads_step fuel (.call_pipe_target_reads target) with
  | .ret_pipe_target_reads v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pipe_target_reads := @__kayo_fn_pipe_target_reads_fuel
def __kayo_fn_pipe_target_reads (target : KExpr) : Outcome (List String) := __kayo_fn_pipe_target_reads_fuel defaultFuel target
end
def __kayo_fn_all_params (params : (List KParam)) : (List KType) :=
  Id.run ((do let __k_fl_0 ← (pure params); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_3 ← (match p with | (KParam.Param _ t) => (pure t)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) : Id (List KType))
def __kayo_fn_args_have_var (args : (List KExpr)) (x : String) : KayoRes Bool :=
  (match args with | [] => (pure false) | ((KExpr.Var y) :: rest) => (if (y == x) then pure true else (KayoLift.kLift (__kayo_fn_args_have_var rest x))) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_args_have_var rest x)))
def __kayo_fn_attrs_have_decreases (attrs : (List KAttr)) : KayoRes Bool :=
  (match attrs with | [] => (pure false) | ((KAttr.Decreases _) :: _) => (pure true) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_attrs_have_decreases rest)))
def __kayo_fn_bind_bit_fields_names_set (fs : (List KBitField)) (acc : (KayoSet String)) : KayoRes (KayoSet String) :=
  (match fs with | [] => (pure acc) | ((KBitField.Var n _) :: rest) => (KayoLift.kLift (__kayo_fn_bind_bit_fields_names_set rest (KayoSet.insert acc n))) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_bind_bit_fields_names_set rest acc)))
@[expose] section
inductive kayo_bind_field_pats_names_setIn where
  | call_bind_field_pats_names_set (fs : (List KFieldPat)) (acc : (KayoSet String))
  | call_bind_list_pat_elems_names_set (es : (List KListPatElem)) (acc : (KayoSet String))
  | call_bind_pat_names_set (p : KPat) (acc : (KayoSet String))
  | call_bind_pats_names_set (ps : (List KPat)) (acc : (KayoSet String))
inductive kayo_bind_field_pats_names_setOut where
  | ret_bind_field_pats_names_set : (KayoSet String) → kayo_bind_field_pats_names_setOut
  | ret_bind_list_pat_elems_names_set : (KayoSet String) → kayo_bind_field_pats_names_setOut
  | ret_bind_pat_names_set : (KayoSet String) → kayo_bind_field_pats_names_setOut
  | ret_bind_pats_names_set : (KayoSet String) → kayo_bind_field_pats_names_setOut
abbrev __kayo_req_bind_field_pats_names_set {ε : Type} (fs : (List KFieldPat)) (acc : (KayoSet String)) : KayoBody kayo_bind_field_pats_names_setIn kayo_bind_field_pats_names_setOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_bind_field_pats_names_set fs acc)) fun
    | .ret_bind_field_pats_names_set v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_bind_list_pat_elems_names_set {ε : Type} (es : (List KListPatElem)) (acc : (KayoSet String)) : KayoBody kayo_bind_field_pats_names_setIn kayo_bind_field_pats_names_setOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_bind_list_pat_elems_names_set es acc)) fun
    | .ret_bind_list_pat_elems_names_set v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_bind_pat_names_set {ε : Type} (p : KPat) (acc : (KayoSet String)) : KayoBody kayo_bind_field_pats_names_setIn kayo_bind_field_pats_names_setOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_bind_pat_names_set p acc)) fun
    | .ret_bind_pat_names_set v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_bind_pats_names_set {ε : Type} (ps : (List KPat)) (acc : (KayoSet String)) : KayoBody kayo_bind_field_pats_names_setIn kayo_bind_field_pats_names_setOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_bind_pats_names_set ps acc)) fun
    | .ret_bind_pats_names_set v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bind_field_pats_names_set (fs : (List KFieldPat)) (acc : (KayoSet String)) : KayoBody kayo_bind_field_pats_names_setIn kayo_bind_field_pats_names_setOut Empty (KayoSet String) :=
  (match fs with | [] => (pure acc) | ((KFieldPat.Shorthand n) :: rest) => ((__kayo_req_bind_field_pats_names_set rest (KayoSet.insert acc n))) | ((KFieldPat.Field _ p) :: rest) => (do let __k_arg_0 ← ((__kayo_req_bind_pat_names_set p acc)); (__kayo_req_bind_field_pats_names_set rest __k_arg_0)))
def __kayo_body_bind_list_pat_elems_names_set (es : (List KListPatElem)) (acc : (KayoSet String)) : KayoBody kayo_bind_field_pats_names_setIn kayo_bind_field_pats_names_setOut Empty (KayoSet String) :=
  (match es with | [] => (pure acc) | ((KListPatElem.Elem p) :: rest) => (do let __k_arg_0 ← ((__kayo_req_bind_pat_names_set p acc)); (__kayo_req_bind_list_pat_elems_names_set rest __k_arg_0)) | ((KListPatElem.RestBind n) :: rest) => ((__kayo_req_bind_list_pat_elems_names_set rest (KayoSet.insert acc n))) | ((KListPatElem.RestWild ) :: rest) => ((__kayo_req_bind_list_pat_elems_names_set rest acc)))
def __kayo_body_bind_pat_names_set (p : KPat) (acc : (KayoSet String)) : KayoBody kayo_bind_field_pats_names_setIn kayo_bind_field_pats_names_setOut Empty (KayoSet String) :=
  (match p with | (KPat.Var n) => (pure (KayoSet.insert acc n)) | (KPat.At n sub) => ((__kayo_req_bind_pat_names_set sub (KayoSet.insert acc n))) | (KPat.Tuple a rest) => (do let __k_arg_0 ← ((__kayo_req_bind_pat_names_set a acc)); (__kayo_req_bind_pats_names_set (__kayo_fn_pat_list_vec rest) __k_arg_0)) | (KPat.CtorTuple _ _ ps) => ((__kayo_req_bind_pats_names_set (__kayo_fn_pat_list_vec ps) acc)) | (KPat.CtorStruct _ _ fs) | (KPat.Struct _ fs) | (KPat.AnonStruct fs) => (do let __k_lv_1 ← (pure (__kayo_fn_field_pat_list_unpack fs)); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let fields := __k_p1_2; ((__kayo_req_bind_field_pats_names_set fields acc))))) | (KPat.List es) => ((__kayo_req_bind_list_pat_elems_names_set (__kayo_fn_list_pat_elem_list_vec es) acc)) | (KPat.Bits bf) => (KayoLift.kLift (__kayo_fn_bind_bit_fields_names_set bf acc)) | (KPat.Or a b) => (do let __k_arg_4 ← ((__kayo_req_bind_pat_names_set a acc)); (__kayo_req_bind_pat_names_set b __k_arg_4)) | _ => (pure acc))
def __kayo_body_bind_pats_names_set (ps : (List KPat)) (acc : (KayoSet String)) : KayoBody kayo_bind_field_pats_names_setIn kayo_bind_field_pats_names_setOut Empty (KayoSet String) :=
  (match ps with | [] => (pure acc) | (p :: rest) => (do let __k_arg_0 ← ((__kayo_req_bind_pat_names_set p acc)); (__kayo_req_bind_pats_names_set rest __k_arg_0)))
def kayo_bind_field_pats_names_set_body : kayo_bind_field_pats_names_setIn → KayoBody kayo_bind_field_pats_names_setIn kayo_bind_field_pats_names_setOut Empty kayo_bind_field_pats_names_setOut
  | .call_bind_field_pats_names_set fs acc => do let v ← __kayo_body_bind_field_pats_names_set fs acc; pure (.ret_bind_field_pats_names_set v)
  | .call_bind_list_pat_elems_names_set es acc => do let v ← __kayo_body_bind_list_pat_elems_names_set es acc; pure (.ret_bind_list_pat_elems_names_set v)
  | .call_bind_pat_names_set p acc => do let v ← __kayo_body_bind_pat_names_set p acc; pure (.ret_bind_pat_names_set v)
  | .call_bind_pats_names_set ps acc => do let v ← __kayo_body_bind_pats_names_set ps acc; pure (.ret_bind_pats_names_set v)
def kayo_bind_field_pats_names_set_step (r : kayo_bind_field_pats_names_setIn → Outcome kayo_bind_field_pats_names_setOut) (s : kayo_bind_field_pats_names_setIn) := (kayo_bind_field_pats_names_set_body s).run r
theorem kayo_bind_field_pats_names_set_fuel_mono : FuelMono (runFuel kayo_bind_field_pats_names_set_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bind_field_pats_names_set_body)
theorem kayo_bind_field_pats_names_set_step_eq (__r : kayo_bind_field_pats_names_setIn → Outcome kayo_bind_field_pats_names_setOut) (fs : (List KFieldPat)) (acc : (KayoSet String)) :
    kayo_bind_field_pats_names_set_step __r (.call_bind_field_pats_names_set fs acc) =
      KayoProg.run (do let v ← __kayo_body_bind_field_pats_names_set fs acc; pure (.ret_bind_field_pats_names_set v)) __r := rfl
abbrev kayo_bind_list_pat_elems_names_setIn := kayo_bind_field_pats_names_setIn
abbrev kayo_bind_list_pat_elems_names_setOut := kayo_bind_field_pats_names_setOut
abbrev kayo_bind_list_pat_elems_names_set_step := kayo_bind_field_pats_names_set_step
theorem kayo_bind_list_pat_elems_names_set_fuel_mono : FuelMono (runFuel kayo_bind_list_pat_elems_names_set_step) := kayo_bind_field_pats_names_set_fuel_mono
theorem kayo_bind_list_pat_elems_names_set_step_eq (__r : kayo_bind_field_pats_names_setIn → Outcome kayo_bind_field_pats_names_setOut) (es : (List KListPatElem)) (acc : (KayoSet String)) :
    kayo_bind_list_pat_elems_names_set_step __r (.call_bind_list_pat_elems_names_set es acc) =
      KayoProg.run (do let v ← __kayo_body_bind_list_pat_elems_names_set es acc; pure (.ret_bind_list_pat_elems_names_set v)) __r := rfl
abbrev kayo_bind_pat_names_setIn := kayo_bind_field_pats_names_setIn
abbrev kayo_bind_pat_names_setOut := kayo_bind_field_pats_names_setOut
abbrev kayo_bind_pat_names_set_step := kayo_bind_field_pats_names_set_step
theorem kayo_bind_pat_names_set_fuel_mono : FuelMono (runFuel kayo_bind_pat_names_set_step) := kayo_bind_field_pats_names_set_fuel_mono
theorem kayo_bind_pat_names_set_step_eq (__r : kayo_bind_field_pats_names_setIn → Outcome kayo_bind_field_pats_names_setOut) (p : KPat) (acc : (KayoSet String)) :
    kayo_bind_pat_names_set_step __r (.call_bind_pat_names_set p acc) =
      KayoProg.run (do let v ← __kayo_body_bind_pat_names_set p acc; pure (.ret_bind_pat_names_set v)) __r := rfl
abbrev kayo_bind_pats_names_setIn := kayo_bind_field_pats_names_setIn
abbrev kayo_bind_pats_names_setOut := kayo_bind_field_pats_names_setOut
abbrev kayo_bind_pats_names_set_step := kayo_bind_field_pats_names_set_step
theorem kayo_bind_pats_names_set_fuel_mono : FuelMono (runFuel kayo_bind_pats_names_set_step) := kayo_bind_field_pats_names_set_fuel_mono
theorem kayo_bind_pats_names_set_step_eq (__r : kayo_bind_field_pats_names_setIn → Outcome kayo_bind_field_pats_names_setOut) (ps : (List KPat)) (acc : (KayoSet String)) :
    kayo_bind_pats_names_set_step __r (.call_bind_pats_names_set ps acc) =
      KayoProg.run (do let v ← __kayo_body_bind_pats_names_set ps acc; pure (.ret_bind_pats_names_set v)) __r := rfl
def __kayo_fn_bind_field_pats_names_set_fuel (fuel : Nat) (fs : (List KFieldPat)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_bind_field_pats_names_set_step fuel (.call_bind_field_pats_names_set fs acc) with
  | .ret_bind_field_pats_names_set v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bind_field_pats_names_set := @__kayo_fn_bind_field_pats_names_set_fuel
def __kayo_fn_bind_field_pats_names_set (fs : (List KFieldPat)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_bind_field_pats_names_set_fuel defaultFuel fs acc
def __kayo_fn_bind_list_pat_elems_names_set_fuel (fuel : Nat) (es : (List KListPatElem)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_bind_field_pats_names_set_step fuel (.call_bind_list_pat_elems_names_set es acc) with
  | .ret_bind_list_pat_elems_names_set v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bind_list_pat_elems_names_set := @__kayo_fn_bind_list_pat_elems_names_set_fuel
def __kayo_fn_bind_list_pat_elems_names_set (es : (List KListPatElem)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_bind_list_pat_elems_names_set_fuel defaultFuel es acc
def __kayo_fn_bind_pat_names_set_fuel (fuel : Nat) (p : KPat) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_bind_field_pats_names_set_step fuel (.call_bind_pat_names_set p acc) with
  | .ret_bind_pat_names_set v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bind_pat_names_set := @__kayo_fn_bind_pat_names_set_fuel
def __kayo_fn_bind_pat_names_set (p : KPat) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_bind_pat_names_set_fuel defaultFuel p acc
def __kayo_fn_bind_pats_names_set_fuel (fuel : Nat) (ps : (List KPat)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_bind_field_pats_names_set_step fuel (.call_bind_pats_names_set ps acc) with
  | .ret_bind_pats_names_set v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bind_pats_names_set := @__kayo_fn_bind_pats_names_set_fuel
def __kayo_fn_bind_pats_names_set (ps : (List KPat)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_bind_pats_names_set_fuel defaultFuel ps acc
end
def __kayo_fn_bind_diffs_names_set (diffs : (List KTapeDiff)) (acc : (KayoSet String)) : Outcome (KayoSet String) :=
  ((match diffs with | [] => (pure acc) | ((KTapeDiff.Read _ p) :: rest) | ((KTapeDiff.Write _ p _) :: rest) => (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p acc)); KayoBody.lift (__kayo_fn_bind_diffs_names_set rest __k_arg_0))) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_bind_names (names : (List String)) (env : CheckEnv) : CheckEnv :=
  Id.run ((do let __k_sf_2 ← (do let __k_fl_0 ← (pure names); let __k_fi_1 ← (pure (env).private_items); __k_fl_0.foldlM (fun items n => (pure (KayoMap.remove items (KayoConcat.kConcat "const:" n)))) __k_fi_1); let __k_sf_5 ← (do let __k_fl_3 ← (pure names); let __k_fi_4 ← (pure (env).bound_vars); __k_fl_3.foldlM (fun acc n => (pure (KayoSet.insert acc n))) __k_fi_4); pure ({ env with private_items := __k_sf_2, bound_vars := __k_sf_5 } : CheckEnv)) : Id CheckEnv)
def __kayo_fn_bind_params_names_set (ps : (List KParam)) (acc : (KayoSet String)) : KayoRes (KayoSet String) :=
  (match ps with | [] => (pure acc) | ((KParam.Param n _) :: rest) => (KayoLift.kLift (__kayo_fn_bind_params_names_set rest (KayoSet.insert acc n))))
def __kayo_fn_find_field_pat (fps : (List KFieldPat)) (target : String) : KayoRes (Option KPat) :=
  (match fps with | [] => (pure Option.none) | ((KFieldPat.Shorthand n) :: rest) => (if (n == target) then (pure (Option.some (KPat.Var n))) else (KayoLift.kLift (__kayo_fn_find_field_pat rest target))) | ((KFieldPat.Field n p) :: rest) => (if (n == target) then (pure (Option.some p)) else (KayoLift.kLift (__kayo_fn_find_field_pat rest target))))
def __kayo_fn_require_copy (kind : String) : (Except String Unit) :=
  Id.run ((do let __k_if_0 ← (if (kind == "copy") then pure true else (pure (kind == "normal"))); if __k_if_0 then (pure (Except.ok ())) else (pure (Except.error (KayoConcat.kConcat kind "-unconsumed")))) : Id (Except String Unit))
def __kayo_fn_zip_types (ps : (List KPat)) (ts : (List KType)) : KayoRes (List (KPat × KType)) :=
  (match ps with | [] => (pure ([] : List (KPat × KType))) | (p :: pr) => (match ts with | (t :: tr) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_zip_types pr tr)); pure (KayoConcat.kConcat [(p, t)] __k_b_0)) | [] => (pure ([] : List (KPat × KType)))))
@[expose] section
inductive kayo_check_droppedIn where
  | call_check_dropped (p : KPat) (t : KType) (env : CheckEnv) (floor : String)
  | call_check_each_dropped (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String)
  | call_check_fields_dropped (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String)
inductive kayo_check_droppedOut where
  | ret_check_dropped : (Except String Unit) → kayo_check_droppedOut
  | ret_check_each_dropped : (Except String Unit) → kayo_check_droppedOut
  | ret_check_fields_dropped : (Except String Unit) → kayo_check_droppedOut
abbrev __kayo_req_check_dropped {ε : Type} (p : KPat) (t : KType) (env : CheckEnv) (floor : String) : KayoBody kayo_check_droppedIn kayo_check_droppedOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_dropped p t env floor)) fun
    | .ret_check_dropped v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_each_dropped {ε : Type} (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) : KayoBody kayo_check_droppedIn kayo_check_droppedOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_each_dropped ps env floor)) fun
    | .ret_check_each_dropped v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_fields_dropped {ε : Type} (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) : KayoBody kayo_check_droppedIn kayo_check_droppedOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_fields_dropped fs ds env floor)) fun
    | .ret_check_fields_dropped v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_dropped (p : KPat) (t : KType) (env : CheckEnv) (floor : String) : KayoBody kayo_check_droppedIn kayo_check_droppedOut Empty (Except String Unit) :=
  (match p with | (KPat.Wild ) => (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_type_resource_kind t (env).typing)); pure (__kayo_fn_combine_resource_kind __k_arg_0 floor)); pure (__kayo_fn_require_copy __k_arg_1)) | (KPat.At _ inner) => (do let __k_if_4 ← (do let __k_cmp_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_type_resource_kind t (env).typing)); pure (__kayo_fn_combine_resource_kind __k_arg_2 floor)); pure (__k_cmp_3 == "copy")); if __k_if_4 then ((__kayo_req_check_dropped inner t env floor)) else (pure (Except.error "linear-at-alias"))) | (KPat.Or a b) => ((__kayo_req_check_each_dropped [(a, t), (b, t)] env floor)) | (KPat.Tuple a ps) => (match t with | (KType.Tuple x xs) => (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_zip_types (KayoConcat.kConcat [a] (__kayo_fn_pat_list_vec ps)) (KayoConcat.kConcat [x] (__kayo_fn_type_list_vec xs)))); (__kayo_req_check_each_dropped __k_arg_5 env floor)) | _ => (pure (Except.ok ()))) | (KPat.List es) => (let __k_scrut_6 := (__kayo_fn_elem_type t); (match __k_scrut_6 with | (Option.some x) => (do let __k_arg_11 ← (do let __k_fl_7 ← (pure (__kayo_fn_list_pat_elem_list_vec es)); let __k_fi_8 ← (pure ([] : List (KPat × KType))); __k_fl_7.foldlM (fun __fold_acc_0 __fold_el_1 => (let el := __fold_el_1; (do let __k_e_10 ← (match el with | (KListPatElem.Elem q) => (pure (q, x)) | (KListPatElem.RestBind n) => (pure ((KPat.Var n), t)) | (KListPatElem.RestWild ) => (pure (KPat.Wild, t))); pure (__fold_acc_0 ++ [__k_e_10])))) __k_fi_8); (__kayo_req_check_each_dropped __k_arg_11 env floor)) | Option.none => (pure (Except.ok ())))) | (KPat.CtorTuple n tag ps) => (do let __k_scrut_12 ← (KayoLift.kLift (__kayo_fn_payload_at (env).typing t n tag)); (match __k_scrut_12 with | (Option.some (Payload.Tuple ts)) => (do let __k_arg_13 ← (KayoLift.kLift (__kayo_fn_zip_types (__kayo_fn_pat_list_vec ps) ts)); (__kayo_req_check_each_dropped __k_arg_13 env floor)) | _ => (pure (Except.ok ())))) | (KPat.CtorStruct n tag fs) => (do let __k_scrut_14 ← (KayoLift.kLift (__kayo_fn_payload_at (env).typing t n tag)); (match __k_scrut_14 with | (Option.some (Payload.Record ds)) => ((__kayo_req_check_fields_dropped fs ds env floor)) | _ => (pure (Except.ok ())))) | (KPat.Struct _ fs) | (KPat.AnonStruct fs) => (do let __k_scrut_15 ← (KayoLift.kLift (__kayo_fn_record_fields (env).typing t)); (match __k_scrut_15 with | (Option.some ds) => ((__kayo_req_check_fields_dropped fs ds env floor)) | Option.none => (pure (Except.ok ())))) | _ => (pure (Except.ok ())))
def __kayo_body_check_each_dropped (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) : KayoBody kayo_check_droppedIn kayo_check_droppedOut Empty (Except String Unit) :=
  KayoBody.finish ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev p => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); ((__kayo_req_check_dropped (p).fst (p).snd env floor)))) __k_fi_1) : KayoBody kayo_check_droppedIn kayo_check_droppedOut String (Except String Unit)) Except.error
def __kayo_body_check_fields_dropped (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) : KayoBody kayo_check_droppedIn kayo_check_droppedOut Empty (Except String Unit) :=
  KayoBody.finish ((do let __k_lv_0 ← (pure (__kayo_fn_field_pat_list_unpack fs)); (let __k_p1_10 := (__k_lv_0).1; let __k_p2_11 := (__k_lv_0).2; (let fields := __k_p1_10; (do let __k_fl_1 ← (pure ds); let __k_fi_2 ← (pure (Except.ok ())); __k_fl_1.foldlM (fun prev d => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure prev); KayoBody.err __k_tr_3); (do let __k_lv_5 ← (pure d); (match __k_lv_5 with | KFieldDecl.Field __k_cv_8 __k_cv_9 => (let n := __k_cv_8; (let t := __k_cv_9; (do let __k_scrut_6 ← (KayoLift.kLift (__kayo_fn_find_field_pat fields n)); (match __k_scrut_6 with | (Option.some p) => ((__kayo_req_check_dropped p t env floor)) | Option.none => (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_type_resource_kind t (env).typing)); pure (__kayo_fn_require_copy __k_arg_7)))))))))) __k_fi_2)))) : KayoBody kayo_check_droppedIn kayo_check_droppedOut String (Except String Unit)) Except.error
def kayo_check_dropped_body : kayo_check_droppedIn → KayoBody kayo_check_droppedIn kayo_check_droppedOut Empty kayo_check_droppedOut
  | .call_check_dropped p t env floor => do let v ← __kayo_body_check_dropped p t env floor; pure (.ret_check_dropped v)
  | .call_check_each_dropped ps env floor => do let v ← __kayo_body_check_each_dropped ps env floor; pure (.ret_check_each_dropped v)
  | .call_check_fields_dropped fs ds env floor => do let v ← __kayo_body_check_fields_dropped fs ds env floor; pure (.ret_check_fields_dropped v)
def kayo_check_dropped_step (r : kayo_check_droppedIn → Outcome kayo_check_droppedOut) (s : kayo_check_droppedIn) := (kayo_check_dropped_body s).run r
theorem kayo_check_dropped_fuel_mono : FuelMono (runFuel kayo_check_dropped_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_dropped_body)
theorem kayo_check_dropped_step_eq (__r : kayo_check_droppedIn → Outcome kayo_check_droppedOut) (p : KPat) (t : KType) (env : CheckEnv) (floor : String) :
    kayo_check_dropped_step __r (.call_check_dropped p t env floor) =
      KayoProg.run (do let v ← __kayo_body_check_dropped p t env floor; pure (.ret_check_dropped v)) __r := rfl
abbrev kayo_check_each_droppedIn := kayo_check_droppedIn
abbrev kayo_check_each_droppedOut := kayo_check_droppedOut
abbrev kayo_check_each_dropped_step := kayo_check_dropped_step
theorem kayo_check_each_dropped_fuel_mono : FuelMono (runFuel kayo_check_each_dropped_step) := kayo_check_dropped_fuel_mono
theorem kayo_check_each_dropped_step_eq (__r : kayo_check_droppedIn → Outcome kayo_check_droppedOut) (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) :
    kayo_check_each_dropped_step __r (.call_check_each_dropped ps env floor) =
      KayoProg.run (do let v ← __kayo_body_check_each_dropped ps env floor; pure (.ret_check_each_dropped v)) __r := rfl
abbrev kayo_check_fields_droppedIn := kayo_check_droppedIn
abbrev kayo_check_fields_droppedOut := kayo_check_droppedOut
abbrev kayo_check_fields_dropped_step := kayo_check_dropped_step
theorem kayo_check_fields_dropped_fuel_mono : FuelMono (runFuel kayo_check_fields_dropped_step) := kayo_check_dropped_fuel_mono
theorem kayo_check_fields_dropped_step_eq (__r : kayo_check_droppedIn → Outcome kayo_check_droppedOut) (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) :
    kayo_check_fields_dropped_step __r (.call_check_fields_dropped fs ds env floor) =
      KayoProg.run (do let v ← __kayo_body_check_fields_dropped fs ds env floor; pure (.ret_check_fields_dropped v)) __r := rfl
def __kayo_fn_check_dropped_fuel (fuel : Nat) (p : KPat) (t : KType) (env : CheckEnv) (floor : String) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_dropped_step fuel (.call_check_dropped p t env floor) with
  | .ret_check_dropped v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_dropped := @__kayo_fn_check_dropped_fuel
def __kayo_fn_check_dropped (p : KPat) (t : KType) (env : CheckEnv) (floor : String) : Outcome (Except String Unit) := __kayo_fn_check_dropped_fuel defaultFuel p t env floor
def __kayo_fn_check_each_dropped_fuel (fuel : Nat) (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_dropped_step fuel (.call_check_each_dropped ps env floor) with
  | .ret_check_each_dropped v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_each_dropped := @__kayo_fn_check_each_dropped_fuel
def __kayo_fn_check_each_dropped (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) : Outcome (Except String Unit) := __kayo_fn_check_each_dropped_fuel defaultFuel ps env floor
def __kayo_fn_check_fields_dropped_fuel (fuel : Nat) (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_dropped_step fuel (.call_check_fields_dropped fs ds env floor) with
  | .ret_check_fields_dropped v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_fields_dropped := @__kayo_fn_check_fields_dropped_fuel
def __kayo_fn_check_fields_dropped (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) : Outcome (Except String Unit) := __kayo_fn_check_fields_dropped_fuel defaultFuel fs ds env floor
end
def __kayo_fn_typed_in (typing : VerifyEnv) (env : CheckEnv) : CheckEnv :=
  Id.run ((pure ({ env with typing := typing } : CheckEnv)) : Id CheckEnv)
def __kayo_fn_bind_resources (p : KPat) (t : KType) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (moved : String) : Outcome (Except String ((KayoMap String (String × Bool)) × CheckEnv)) :=
  (KayoBody.finish ((do let __k_lv_2 ← (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_type_resource_kind t (env).typing)); pure (__k_cmp_0 == moved)); if __k_if_1 then (pure "copy") else (pure moved)); (let floor := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_check_dropped p t env floor)); KayoBody.err __k_tr_3); (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoLift.kLift (__kayo_fn_pat_binds (env).typing p t (KayoMap.empty : KayoMap String KType))); KayoBody.err __k_tr_5); (let binds := __k_lv_6; (do let __k_lv_11 ← (do let __k_fl_7 ← (pure (binds).entries); let __k_fi_8 ← (pure res); __k_fl_7.foldlM (fun acc b => (do let __k_scrut_10 ← (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_type_resource_kind (b).snd (env).typing)); pure (__kayo_fn_combine_resource_kind __k_arg_9 floor)); (match __k_scrut_10 with | "copy" => (pure acc) | kind => (pure (KayoMap.insert acc (b).fst (kind, false)))))) __k_fi_8); (let resources := __k_lv_11; (do let __k_arg_14 ← (do let __k_t2_13 ← (do let __k_arg_12 ← (KayoLift.kLift (__kayo_fn_bind_vars (env).typing binds)); pure (__kayo_fn_typed_in __k_arg_12 env)); pure (resources, __k_t2_13)); pure (Except.ok __k_arg_14))))))))) : KayoBody Unit Unit String (Except String ((KayoMap String (String × Bool)) × CheckEnv))) Except.error : KayoBody Unit Unit Empty (Except String ((KayoMap String (String × Bool)) × CheckEnv))).run (fun _ => .timeout)
def __kayo_fn_bind_state_pat_names_set (sp : KStatePat) (acc : (KayoSet String)) : Outcome (KayoSet String) :=
  ((match sp with | (KStatePat.Unit _) => (pure acc) | (KStatePat.Tuple _ ps) => (KayoBody.lift (__kayo_fn_bind_pats_names_set (__kayo_fn_pat_list_vec ps) acc)) | (KStatePat.Struct _ fs) => (do let __k_lv_0 ← (pure (__kayo_fn_field_pat_list_unpack fs)); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let fields := __k_p1_1; (KayoBody.lift (__kayo_fn_bind_field_pats_names_set fields acc)))))) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_bind_str_list_set (xs : (List String)) (acc : (KayoSet String)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun s x => (pure (KayoSet.insert s x))) __k_fi_1) : Id (KayoSet String))
def __kayo_fn_block_emits (b : KBlock) : Int :=
  (match b with | (KBlock.StmtSeq (KStmt.Emit _) rest) => (((1 : Int) : Int) + (__kayo_fn_block_emits rest)) | (KBlock.StmtSeq _ rest) => (__kayo_fn_block_emits rest) | (KBlock.ExprSeq _ rest) => (__kayo_fn_block_emits rest) | _ => (0 : Int))
termination_by structural b
def __kayo_checked_block_emits (b : KBlock) : KayoRes Int :=
  (match b with | (KBlock.StmtSeq (KStmt.Emit _) rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_checked_block_emits rest)); KayoLift.kLift (KayoInt.kAdd (1 : Int) __k_b_0)) | (KBlock.StmtSeq _ rest) => (KayoLift.kLift (__kayo_checked_block_emits rest)) | (KBlock.ExprSeq _ rest) => (KayoLift.kLift (__kayo_checked_block_emits rest)) | _ => (pure (0 : Int)))
termination_by structural b
def __kayo_fn_block_exprs (b : KBlock) : KayoRes (List KExpr) :=
  (match b with | (KBlock.Empty ) => (pure ([] : List KExpr)) | (KBlock.Tail e) => (pure [e]) | (KBlock.ExprSeq e rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_block_exprs rest)); pure ([e] ++ __k_b_0)) | (KBlock.StmtSeq (KStmt.Let _ _ e) rest) => (do let __k_b_1 ← (KayoLift.kLift (__kayo_fn_block_exprs rest)); pure ([e] ++ __k_b_1)) | (KBlock.StmtSeq (KStmt.Requires e) rest) => (do let __k_b_2 ← (KayoLift.kLift (__kayo_fn_block_exprs rest)); pure ([e] ++ __k_b_2)) | (KBlock.StmtSeq (KStmt.Emit e) rest) => (do let __k_b_3 ← (KayoLift.kLift (__kayo_fn_block_exprs rest)); pure ([e] ++ __k_b_3)) | (KBlock.StmtSeq (KStmt.Discard e) rest) => (do let __k_b_4 ← (KayoLift.kLift (__kayo_fn_block_exprs rest)); pure ([e] ++ __k_b_4)) | (KBlock.StmtSeq (KStmt.Expr e) rest) => (do let __k_b_5 ← (KayoLift.kLift (__kayo_fn_block_exprs rest)); pure ([e] ++ __k_b_5)))
termination_by structural b
@[expose] section
inductive kayo_collect_tape_decl_namesIn where
  | call_collect_tape_decl_names (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String))
inductive kayo_collect_tape_decl_namesOut where
  | ret_collect_tape_decl_names : (List String) → kayo_collect_tape_decl_namesOut
abbrev __kayo_req_collect_tape_decl_names {ε : Type} (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) : KayoBody kayo_collect_tape_decl_namesIn kayo_collect_tape_decl_namesOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_collect_tape_decl_names ts seen_groups visiting acc)) fun
    | .ret_collect_tape_decl_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_collect_tape_decl_names (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) : KayoBody kayo_collect_tape_decl_namesIn kayo_collect_tape_decl_namesOut Empty (List String) :=
  (match ts with | [] => (pure acc) | ((KTapeDecl.Rw n _) :: rest) | ((KTapeDecl.Ro n _) :: rest) => ((__kayo_req_collect_tape_decl_names rest seen_groups visiting (acc ++ [n]))) | ((KTapeDecl.Spread g) :: rest) => (if (KayoSet.contains visiting g) then ((__kayo_req_collect_tape_decl_names rest seen_groups visiting acc)) else (do let __k_lv_0 ← ((__kayo_req_collect_tape_decl_names (KayoMap.getOr seen_groups g ([] : List KTapeDecl)) seen_groups (KayoSet.insert visiting g) acc)); (let acc2 := __k_lv_0; ((__kayo_req_collect_tape_decl_names rest seen_groups visiting acc2))))))
def kayo_collect_tape_decl_names_body : kayo_collect_tape_decl_namesIn → KayoBody kayo_collect_tape_decl_namesIn kayo_collect_tape_decl_namesOut Empty kayo_collect_tape_decl_namesOut
  | .call_collect_tape_decl_names ts seen_groups visiting acc => do let v ← __kayo_body_collect_tape_decl_names ts seen_groups visiting acc; pure (.ret_collect_tape_decl_names v)
def kayo_collect_tape_decl_names_step (r : kayo_collect_tape_decl_namesIn → Outcome kayo_collect_tape_decl_namesOut) (s : kayo_collect_tape_decl_namesIn) := (kayo_collect_tape_decl_names_body s).run r
theorem kayo_collect_tape_decl_names_fuel_mono : FuelMono (runFuel kayo_collect_tape_decl_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_collect_tape_decl_names_body)
def __kayo_fn_collect_tape_decl_names_fuel (fuel : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) : Outcome (List String) := do
  match ← runFuel kayo_collect_tape_decl_names_step fuel (.call_collect_tape_decl_names ts seen_groups visiting acc) with
  | .ret_collect_tape_decl_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_collect_tape_decl_names := @__kayo_fn_collect_tape_decl_names_fuel
def __kayo_fn_collect_tape_decl_names (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) : Outcome (List String) := __kayo_fn_collect_tape_decl_names_fuel defaultFuel ts seen_groups visiting acc
end
@[expose] section
inductive kayo_collect_machine_item_tape_namesIn where
  | call_collect_machine_item_tape_names (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String))
inductive kayo_collect_machine_item_tape_namesOut where
  | ret_collect_machine_item_tape_names : (List String) → kayo_collect_machine_item_tape_namesOut
abbrev __kayo_req_collect_machine_item_tape_names {ε : Type} (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) : KayoBody kayo_collect_machine_item_tape_namesIn kayo_collect_machine_item_tape_namesOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_collect_machine_item_tape_names mitems seen_groups acc)) fun
    | .ret_collect_machine_item_tape_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_collect_machine_item_tape_names (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) : KayoBody kayo_collect_machine_item_tape_namesIn kayo_collect_machine_item_tape_namesOut Empty (List String) :=
  (match mitems with | [] => (pure acc) | ((KMachineItem.Tapes ts) :: rest) => (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_collect_tape_decl_names ts seen_groups (KayoSet.empty : KayoSet String) acc)); (__kayo_req_collect_machine_item_tape_names rest seen_groups __k_arg_0)) | (_ :: rest) => ((__kayo_req_collect_machine_item_tape_names rest seen_groups acc)))
def kayo_collect_machine_item_tape_names_body : kayo_collect_machine_item_tape_namesIn → KayoBody kayo_collect_machine_item_tape_namesIn kayo_collect_machine_item_tape_namesOut Empty kayo_collect_machine_item_tape_namesOut
  | .call_collect_machine_item_tape_names mitems seen_groups acc => do let v ← __kayo_body_collect_machine_item_tape_names mitems seen_groups acc; pure (.ret_collect_machine_item_tape_names v)
def kayo_collect_machine_item_tape_names_step (r : kayo_collect_machine_item_tape_namesIn → Outcome kayo_collect_machine_item_tape_namesOut) (s : kayo_collect_machine_item_tape_namesIn) := (kayo_collect_machine_item_tape_names_body s).run r
theorem kayo_collect_machine_item_tape_names_fuel_mono : FuelMono (runFuel kayo_collect_machine_item_tape_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_collect_machine_item_tape_names_body)
def __kayo_fn_collect_machine_item_tape_names_fuel (fuel : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) : Outcome (List String) := do
  match ← runFuel kayo_collect_machine_item_tape_names_step fuel (.call_collect_machine_item_tape_names mitems seen_groups acc) with
  | .ret_collect_machine_item_tape_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_collect_machine_item_tape_names := @__kayo_fn_collect_machine_item_tape_names_fuel
def __kayo_fn_collect_machine_item_tape_names (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) : Outcome (List String) := __kayo_fn_collect_machine_item_tape_names_fuel defaultFuel mitems seen_groups acc
end
def __kayo_fn_collect_initial_machine_tapes (items : (List KTopItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (mtapes : (KayoMap String (List String))) : Outcome (KayoMap String (List String)) :=
  ((match items with | [] => (pure mtapes) | ((KTopItem.TapesGroup g ts) :: rest) => (KayoBody.lift (__kayo_fn_collect_initial_machine_tapes rest (KayoMap.insert seen_groups g ts) mtapes)) | ((KTopItem.Machine (KMachineDecl.Machine _ mname _ _ mitems)) :: rest) | ((KTopItem.Machine (KMachineDecl.Typed _ mname _ _ _ mitems)) :: rest) => (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_collect_machine_item_tape_names mitems seen_groups ([] : List String))); (let own_t := __k_lv_0; (KayoBody.lift (__kayo_fn_collect_initial_machine_tapes rest seen_groups (KayoMap.insert mtapes mname own_t))))) | (_ :: rest) => (KayoBody.lift (__kayo_fn_collect_initial_machine_tapes rest seen_groups mtapes))) : KayoBody Unit Unit Empty (KayoMap String (List String))).run (fun _ => .timeout)
@[expose] def __kayo_fn_build_all_machine_tapes (items : (List KTopItem)) (initial : CheckEnv) : Outcome (KayoMap String (List String)) :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure ((initial).machine_items).entries); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String (List String))); __k_fl_0.foldlM (fun acc entry => (match entry with | (mname, mitems) => (do let __k_v_2 ← (KayoBody.lift (__kayo_fn_collect_machine_item_tape_names mitems (initial).tapes_groups ([] : List String))); pure (KayoMap.insert acc mname __k_v_2)))) __k_fi_1); (let imported_mt := __k_lv_3; (KayoBody.lift (__kayo_fn_collect_initial_machine_tapes items (initial).tapes_groups imported_mt)))) : KayoBody Unit Unit Empty (KayoMap String (List String))).run (fun _ => .timeout)
def __kayo_fn_builtin_borrows_receiver (n : String) (op : String) : Bool :=
  Id.run ((let __k_scrut_0 := (n, op); (match __k_scrut_0 with | ("List", "len") | ("Pool", "len") | ("Map", "contains") | ("Set", "contains") => (pure true) | _ => (pure false))) : Id Bool)
def __kayo_fn_builtin_drop_parts (n : String) (op : String) : String :=
  Id.run ((let __k_scrut_0 := (n, op); (match __k_scrut_0 with | ("List", "first") | ("List", "head") | ("List", "last") | ("List", "get") | ("List", "get_or") | ("List", "take") | ("List", "drop") | ("List", "filter") | ("List", "all") | ("List", "any") | ("List", "find") | ("List", "set") | ("Set", "insert") => (pure "elem") | ("Map", "insert") | ("Map", "get") | ("Map", "get_or") | ("Map", "remove") | ("Map", "retain") => (pure "entry") | _ => (pure ""))) : Id String)
def __kayo_fn_builtin_overwrites (n : String) (op : String) : Bool :=
  Id.run ((let __k_scrut_0 := (n, op); (match __k_scrut_0 with | ("List", "set") | ("Set", "insert") | ("Map", "insert") => (pure true) | _ => (pure false))) : Id Bool)
def __kayo_fn_checked_type (e : KExpr) (env : CheckEnv) : KayoRes (Except String KType) :=
  (KayoLift.kLift (__kayo_fn_verify_expr (env).typing e Option.none))
def __kayo_fn_fresh_collection (e : KExpr) : Bool :=
  (match (__kayo_fn_strip_inst e) with | (KExpr.QualCall _ "empty" []) => true | _ => false)
def __kayo_fn_builtin_drops_linear (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) : Outcome (Except String Bool) :=
  (KayoBody.finish ((let part := (__kayo_fn_builtin_drop_parts n op); (match args with | (first :: _) => (do let __k_if_1 ← (if (part == "") then pure true else (if (__kayo_fn_builtin_overwrites n op) then (pure (__kayo_fn_fresh_collection first)) else pure false)); if __k_if_1 then (pure (Except.ok false)) else (do let __k_lv_5 ← (do let __k_fb_4 ← (do let __k_arg_3 ← (do let __k_tr_2 ← (KayoLift.kLift (__kayo_fn_checked_type first env)); KayoBody.err __k_tr_2); pure (__kayo_fn_ty_head __k_arg_3)); pure (__k_fb_4).snd); (let ts := __k_lv_5; (do let __k_arg_10 ← (do let __k_fl_6 ← (do let __k_n_8 ← (if (part == "entry") then (pure (2 : UInt64)) else (pure (1 : UInt64))); pure (kayoListTake ts __k_n_8)); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun found t => (if found then pure true else (do let __k_cmp_9 ← (KayoBody.lift (__kayo_fn_type_resource_kind t (env).typing)); pure (__k_cmp_9 == "linear")))) __k_fi_7); pure (Except.ok __k_arg_10))))) | [] => (pure (Except.ok false)))) : KayoBody Unit Unit String (Except String Bool)) Except.error : KayoBody Unit Unit Empty (Except String Bool)).run (fun _ => .timeout)
def __kayo_fn_builtin_generics (n : String) : (List KGenericParam) :=
  Id.run ((match n with | "List" | "Set" | "Pool" | "Option" => (pure [(KGenericParam.Type "T")]) | "Map" => (pure [(KGenericParam.Type "K"), (KGenericParam.Type "V")]) | "Result" => (pure [(KGenericParam.Type "T"), (KGenericParam.Type "E")]) | _ => (pure ([] : List KGenericParam))) : Id (List KGenericParam))
def __kayo_fn_builtin_lends_elements (n : String) (op : String) : Bool :=
  Id.run ((let __k_scrut_0 := (n, op); (match __k_scrut_0 with | ("List", "filter") | ("List", "all") | ("List", "any") | ("List", "find") | ("List", "sort_by") | ("Map", "retain") => (pure true) | _ => (pure false))) : Id Bool)
def __kayo_fn_check_bounds_met (n : String) (ps : (List KGenericParam)) (ts : (List KType)) (env : CheckEnv) : KayoRes (Except String Unit) :=
  (do let __k_if_0 ← (KayoLift.kLift (__kayo_fn_bounds_met (env).typing n ps ts)); if __k_if_0 then (pure (Except.ok ())) else (pure (Except.error "abi-bound-unsatisfied")))
def __kayo_fn_check_abi_args (abi : KType) (env : CheckEnv) : KayoRes (Except String Unit) :=
  (do let __k_lv_0 ← (pure (__kayo_fn_ty_head abi)); (let __k_p1_2 := (__k_lv_0).1; let __k_p2_3 := (__k_lv_0).2; (let n := __k_p1_2; (let ts := __k_p2_3; (let __k_scrut_1 := (KayoMap.get ((env).typing).abis n); (match __k_scrut_1 with | (Option.some sig) => (KayoLift.kLift (__kayo_fn_check_bounds_met "" (sig).generics ts env)) | Option.none => (pure (Except.ok ()))))))))
def __kayo_fn_v2_nat_constant (terms : (KayoMap String Int)) : (Option Int) :=
  Id.run ((do let __k_if_2 ← (do let __k_fl_0 ← (pure (terms).entries); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun closed e => (if closed then (if ((e).fst == "") then pure true else (pure ((e).snd == (0 : Int)))) else pure false)) __k_fi_1); if __k_if_2 then (pure (Option.some (KayoMap.getOr terms "" (0 : Int)))) else (pure Option.none)) : Id (Option Int))
def __kayo_fn_v2_nat_plus (a : (KayoMap String Int)) (b : (KayoMap String Int)) (k : Int) : (KayoMap String Int) :=
  Id.run ((do let __k_fl_0 ← (pure (b).entries); let __k_fi_1 ← (pure a); __k_fl_0.foldlM (fun acc e => (pure (KayoMap.insert acc (e).fst (((KayoMap.getOr acc (e).fst (0 : Int)) : Int) + ((k : Int) * (e).snd))))) __k_fi_1) : Id (KayoMap String Int))
def __kayo_checked_v2_nat_plus (a : (KayoMap String Int)) (b : (KayoMap String Int)) (k : Int) : KayoRes (KayoMap String Int) :=
  (do let __k_fl_0 ← (pure (b).entries); let __k_fi_1 ← (pure a); __k_fl_0.foldlM (fun acc e => (do let __k_v_3 ← (do let __k_b_2 ← (KayoLift.kLift (KayoInt.kMul k (e).snd)); KayoLift.kLift (KayoInt.kAdd (KayoMap.getOr acc (e).fst (0 : Int)) __k_b_2)); pure (KayoMap.insert acc (e).fst __k_v_3))) __k_fi_1)
@[expose] section
inductive kayo_v2_nat_termsIn where
  | call_v2_nat_terms (t : KType)
inductive kayo_v2_nat_termsOut where
  | ret_v2_nat_terms : (Option (KayoMap String Int)) → kayo_v2_nat_termsOut
abbrev __kayo_req_v2_nat_terms {ε : Type} (t : KType) : KayoBody kayo_v2_nat_termsIn kayo_v2_nat_termsOut ε (Option (KayoMap String Int)) :=
  KayoBody.bind (KayoBody.request (.call_v2_nat_terms t)) fun
    | .ret_v2_nat_terms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_nat_terms (t : KType) : KayoBody kayo_v2_nat_termsIn kayo_v2_nat_termsOut Empty (Option (KayoMap String Int)) :=
  KayoBody.finish ((match t with | (KType.NatLit n) => (pure (Option.some (KayoMap.insert (KayoMap.empty : KayoMap String Int) "" n))) | (KType.Named x) => (pure (Option.some (KayoMap.insert (KayoMap.empty : KayoMap String Int) x (1 : Int)))) | (KType.NatAdd a b) => (do let __k_arg_4 ← (do let __k_arg_1 ← (do let __k_tr_0 ← ((__kayo_req_v2_nat_terms a)); KayoBody.opt __k_tr_0); let __k_arg_3 ← (do let __k_tr_2 ← ((__kayo_req_v2_nat_terms b)); KayoBody.opt __k_tr_2); KayoLift.kLift (__kayo_checked_v2_nat_plus __k_arg_1 __k_arg_3 (1 : Int))); pure (Option.some __k_arg_4)) | (KType.NatSub a b) => (do let __k_arg_10 ← (do let __k_arg_6 ← (do let __k_tr_5 ← ((__kayo_req_v2_nat_terms a)); KayoBody.opt __k_tr_5); let __k_arg_8 ← (do let __k_tr_7 ← ((__kayo_req_v2_nat_terms b)); KayoBody.opt __k_tr_7); let __k_arg_9 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); KayoLift.kLift (__kayo_checked_v2_nat_plus __k_arg_6 __k_arg_8 __k_arg_9)); pure (Option.some __k_arg_10)) | (KType.NatMul a b) => (do let __k_lv_12 ← (do let __k_tr_11 ← ((__kayo_req_v2_nat_terms a)); KayoBody.opt __k_tr_11); (let l := __k_lv_12; (do let __k_lv_14 ← (do let __k_tr_13 ← ((__kayo_req_v2_nat_terms b)); KayoBody.opt __k_tr_13); (let r := __k_lv_14; (let __k_scrut_15 := ((__kayo_fn_v2_nat_constant l), (__kayo_fn_v2_nat_constant r)); (match __k_scrut_15 with | ((Option.some k), _) => (do let __k_arg_17 ← (do let __k_arg_16 ← (KayoLift.kLift (__kayo_checked_v2_nat_plus (KayoMap.empty : KayoMap String Int) l (0 : Int))); KayoLift.kLift (__kayo_checked_v2_nat_plus __k_arg_16 r k)); pure (Option.some __k_arg_17)) | (_, (Option.some k)) => (do let __k_arg_19 ← (do let __k_arg_18 ← (KayoLift.kLift (__kayo_checked_v2_nat_plus (KayoMap.empty : KayoMap String Int) r (0 : Int))); KayoLift.kLift (__kayo_checked_v2_nat_plus __k_arg_18 l k)); pure (Option.some __k_arg_19)) | _ => (pure Option.none))))))) | _ => (pure Option.none)) : KayoBody kayo_v2_nat_termsIn kayo_v2_nat_termsOut Unit (Option (KayoMap String Int))) (fun _ => Option.none)
def kayo_v2_nat_terms_body : kayo_v2_nat_termsIn → KayoBody kayo_v2_nat_termsIn kayo_v2_nat_termsOut Empty kayo_v2_nat_termsOut
  | .call_v2_nat_terms t => do let v ← __kayo_body_v2_nat_terms t; pure (.ret_v2_nat_terms v)
def kayo_v2_nat_terms_step (r : kayo_v2_nat_termsIn → Outcome kayo_v2_nat_termsOut) (s : kayo_v2_nat_termsIn) := (kayo_v2_nat_terms_body s).run r
theorem kayo_v2_nat_terms_fuel_mono : FuelMono (runFuel kayo_v2_nat_terms_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_nat_terms_body)
def __kayo_fn_v2_nat_terms_fuel (fuel : Nat) (t : KType) : Outcome (Option (KayoMap String Int)) := do
  match ← runFuel kayo_v2_nat_terms_step fuel (.call_v2_nat_terms t) with
  | .ret_v2_nat_terms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_nat_terms := @__kayo_fn_v2_nat_terms_fuel
def __kayo_fn_v2_nat_terms (t : KType) : Outcome (Option (KayoMap String Int)) := __kayo_fn_v2_nat_terms_fuel defaultFuel t
end
@[expose] section
inductive kayo_check_builtin_type_aritiesIn where
  | call_check_builtin_type_arities (ts : (List KType))
inductive kayo_check_builtin_type_aritiesOut where
  | ret_check_builtin_type_arities : (Except String Unit) → kayo_check_builtin_type_aritiesOut
abbrev __kayo_req_check_builtin_type_arities {ε : Type} (ts : (List KType)) : KayoBody kayo_check_builtin_type_aritiesIn kayo_check_builtin_type_aritiesOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_builtin_type_arities ts)) fun
    | .ret_check_builtin_type_arities v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_builtin_type_arities (ts : (List KType)) : KayoBody kayo_check_builtin_type_aritiesIn kayo_check_builtin_type_aritiesOut Empty (Except String Unit) :=
  KayoBody.finish ((match ts with | [] => (pure (Except.ok ())) | (t :: rest) => (do let __k_lv_8 ← (do let __k_tr_0 ← (match t with | (KType.Named n) => (do let __k_if_1 ← (KayoLift.kLift (__kayo_fn_list_contains_str ["Option", "Result", "List", "Trace", "Map", "Set", "Pool"] n)); if __k_if_1 then (pure (Except.error "parse-error")) else (pure (Except.ok ()))) | (KType.Generic n args) => (do let __k_if_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (n == "Option") then pure true else (pure (n == "List"))); if __k_sc_2 then pure true else (pure (n == "Set"))); if __k_sc_3 then pure true else (pure (n == "Trace"))); if __k_sc_4 then pure true else (pure (n == "Pool"))); if __k_if_5 then (match args with | (KTypeList.Single a) => ((__kayo_req_check_builtin_type_arities [a])) | _ => (pure (Except.error "parse-error"))) else (do let __k_if_6 ← (if (n == "Result") then pure true else (pure (n == "Map"))); if __k_if_6 then (match args with | (KTypeList.Cons a (KTypeList.Single b)) => ((__kayo_req_check_builtin_type_arities [a, b])) | _ => (pure (Except.error "parse-error"))) else ((__kayo_req_check_builtin_type_arities (__kayo_fn_type_list_vec args))))) | (KType.MachineStates m _) => ((__kayo_req_check_builtin_type_arities [m])) | (KType.Tuple a args) => ((__kayo_req_check_builtin_type_arities ([a] ++ (__kayo_fn_type_list_vec args)))) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (do let __k_scrut_7 ← (KayoBody.lift (__kayo_fn_v2_nat_terms t)); (match __k_scrut_7 with | (Option.some _) => (pure (Except.ok ())) | Option.none => (pure (Except.error "parse-error")))) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_0); ((__kayo_req_check_builtin_type_arities rest)))) : KayoBody kayo_check_builtin_type_aritiesIn kayo_check_builtin_type_aritiesOut String (Except String Unit)) Except.error
def kayo_check_builtin_type_arities_body : kayo_check_builtin_type_aritiesIn → KayoBody kayo_check_builtin_type_aritiesIn kayo_check_builtin_type_aritiesOut Empty kayo_check_builtin_type_aritiesOut
  | .call_check_builtin_type_arities ts => do let v ← __kayo_body_check_builtin_type_arities ts; pure (.ret_check_builtin_type_arities v)
def kayo_check_builtin_type_arities_step (r : kayo_check_builtin_type_aritiesIn → Outcome kayo_check_builtin_type_aritiesOut) (s : kayo_check_builtin_type_aritiesIn) := (kayo_check_builtin_type_arities_body s).run r
theorem kayo_check_builtin_type_arities_fuel_mono : FuelMono (runFuel kayo_check_builtin_type_arities_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_builtin_type_arities_body)
def __kayo_fn_check_builtin_type_arities_fuel (fuel : Nat) (ts : (List KType)) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_builtin_type_arities_step fuel (.call_check_builtin_type_arities ts) with
  | .ret_check_builtin_type_arities v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_builtin_type_arities := @__kayo_fn_check_builtin_type_arities_fuel
def __kayo_fn_check_builtin_type_arities (ts : (List KType)) : Outcome (Except String Unit) := __kayo_fn_check_builtin_type_arities_fuel defaultFuel ts
end
def __kayo_fn_check_opt_type_arity (opt_ty : (Option KType)) : Outcome (Except String Unit) :=
  ((match opt_ty with | (Option.some t) => (KayoBody.lift (__kayo_fn_check_builtin_type_arities [t])) | Option.none => (pure (Except.ok ()))) : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] section
inductive kayo_pat_bindersIn where
  | call_pat_binders (p : KPat)
  | call_pats_binders (ps : (List KPat))
inductive kayo_pat_bindersOut where
  | ret_pat_binders : (List String) → kayo_pat_bindersOut
  | ret_pats_binders : (List String) → kayo_pat_bindersOut
abbrev __kayo_req_pat_binders {ε : Type} (p : KPat) : KayoBody kayo_pat_bindersIn kayo_pat_bindersOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_pat_binders p)) fun
    | .ret_pat_binders v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_pats_binders {ε : Type} (ps : (List KPat)) : KayoBody kayo_pat_bindersIn kayo_pat_bindersOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_pats_binders ps)) fun
    | .ret_pats_binders v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_pat_binders (p : KPat) : KayoBody kayo_pat_bindersIn kayo_pat_bindersOut Empty (List String) :=
  (match p with | (KPat.Var n) => (pure [n]) | (KPat.At n sub) => (do let __k_b_0 ← ((__kayo_req_pat_binders sub)); pure ([n] ++ __k_b_0)) | (KPat.Or a b) => (do let __k_a_1 ← ((__kayo_req_pat_binders a)); let __k_b_2 ← ((__kayo_req_pat_binders b)); pure (__k_a_1 ++ __k_b_2)) | (KPat.Tuple a rest) => ((__kayo_req_pats_binders ([a] ++ (__kayo_fn_pat_list_vec rest)))) | (KPat.CtorTuple _ _ ps) => ((__kayo_req_pats_binders (__kayo_fn_pat_list_vec ps))) | (KPat.CtorStruct _ _ fs) | (KPat.Struct _ fs) | (KPat.AnonStruct fs) => (do let __k_arg_7 ← (do let __k_fl_3 ← (pure ((__kayo_fn_field_pat_list_unpack fs)).fst); let __k_fi_4 ← (pure ([] : List KPat)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_6 ← (match f with | (KFieldPat.Shorthand n) => (pure (KPat.Var n)) | (KFieldPat.Field _ sub) => (pure sub)); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_4); (__kayo_req_pats_binders __k_arg_7)) | (KPat.List es) => (do let __k_arg_12 ← (do let __k_fl_8 ← (pure (__kayo_fn_list_pat_elem_list_vec es)); let __k_fi_9 ← (pure ([] : List KPat)); __k_fl_8.foldlM (fun __fold_acc_2 __fold_el_3 => (let e := __fold_el_3; (do let __k_e_11 ← (match e with | (KListPatElem.Elem sub) => (pure sub) | (KListPatElem.RestBind n) => (pure (KPat.Var n)) | (KListPatElem.RestWild ) => (pure KPat.Wild)); pure (__fold_acc_2 ++ [__k_e_11])))) __k_fi_9); (__kayo_req_pats_binders __k_arg_12)) | (KPat.Bits bs) => (KayoLift.kLift (__kayo_fn_bit_binders bs)) | _ => (pure ([] : List String)))
def __kayo_body_pats_binders (ps : (List KPat)) : KayoBody kayo_pat_bindersIn kayo_pat_bindersOut Empty (List String) :=
  (match ps with | [] => (pure ([] : List String)) | (p :: rest) => (do let __k_a_0 ← ((__kayo_req_pat_binders p)); let __k_b_1 ← ((__kayo_req_pats_binders rest)); pure (__k_a_0 ++ __k_b_1)))
def kayo_pat_binders_body : kayo_pat_bindersIn → KayoBody kayo_pat_bindersIn kayo_pat_bindersOut Empty kayo_pat_bindersOut
  | .call_pat_binders p => do let v ← __kayo_body_pat_binders p; pure (.ret_pat_binders v)
  | .call_pats_binders ps => do let v ← __kayo_body_pats_binders ps; pure (.ret_pats_binders v)
def kayo_pat_binders_step (r : kayo_pat_bindersIn → Outcome kayo_pat_bindersOut) (s : kayo_pat_bindersIn) := (kayo_pat_binders_body s).run r
theorem kayo_pat_binders_fuel_mono : FuelMono (runFuel kayo_pat_binders_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pat_binders_body)
theorem kayo_pat_binders_step_eq (__r : kayo_pat_bindersIn → Outcome kayo_pat_bindersOut) (p : KPat) :
    kayo_pat_binders_step __r (.call_pat_binders p) =
      KayoProg.run (do let v ← __kayo_body_pat_binders p; pure (.ret_pat_binders v)) __r := rfl
abbrev kayo_pats_bindersIn := kayo_pat_bindersIn
abbrev kayo_pats_bindersOut := kayo_pat_bindersOut
abbrev kayo_pats_binders_step := kayo_pat_binders_step
theorem kayo_pats_binders_fuel_mono : FuelMono (runFuel kayo_pats_binders_step) := kayo_pat_binders_fuel_mono
theorem kayo_pats_binders_step_eq (__r : kayo_pat_bindersIn → Outcome kayo_pat_bindersOut) (ps : (List KPat)) :
    kayo_pats_binders_step __r (.call_pats_binders ps) =
      KayoProg.run (do let v ← __kayo_body_pats_binders ps; pure (.ret_pats_binders v)) __r := rfl
def __kayo_fn_pat_binders_fuel (fuel : Nat) (p : KPat) : Outcome (List String) := do
  match ← runFuel kayo_pat_binders_step fuel (.call_pat_binders p) with
  | .ret_pat_binders v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pat_binders := @__kayo_fn_pat_binders_fuel
def __kayo_fn_pat_binders (p : KPat) : Outcome (List String) := __kayo_fn_pat_binders_fuel defaultFuel p
def __kayo_fn_pats_binders_fuel (fuel : Nat) (ps : (List KPat)) : Outcome (List String) := do
  match ← runFuel kayo_pat_binders_step fuel (.call_pats_binders ps) with
  | .ret_pats_binders v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pats_binders := @__kayo_fn_pats_binders_fuel
def __kayo_fn_pats_binders (ps : (List KPat)) : Outcome (List String) := __kayo_fn_pats_binders_fuel defaultFuel ps
end
@[expose] section
inductive kayo_lambda_params_dupIn where
  | call_lambda_params_dup (ps : (List KPat)) (seen : (KayoSet String))
inductive kayo_lambda_params_dupOut where
  | ret_lambda_params_dup : Bool → kayo_lambda_params_dupOut
abbrev __kayo_req_lambda_params_dup {ε : Type} (ps : (List KPat)) (seen : (KayoSet String)) : KayoBody kayo_lambda_params_dupIn kayo_lambda_params_dupOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_lambda_params_dup ps seen)) fun
    | .ret_lambda_params_dup v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lambda_params_dup (ps : (List KPat)) (seen : (KayoSet String)) : KayoBody kayo_lambda_params_dupIn kayo_lambda_params_dupOut Empty Bool :=
  (match ps with | [] => (pure false) | (p :: rest) => (do let __k_sc_2 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_pat_binders p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun dup n => (if dup then pure true else (pure (KayoSet.contains seen n)))) __k_fi_1); if __k_sc_2 then pure true else (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p seen)); (__kayo_req_lambda_params_dup rest __k_arg_3))))
def kayo_lambda_params_dup_body : kayo_lambda_params_dupIn → KayoBody kayo_lambda_params_dupIn kayo_lambda_params_dupOut Empty kayo_lambda_params_dupOut
  | .call_lambda_params_dup ps seen => do let v ← __kayo_body_lambda_params_dup ps seen; pure (.ret_lambda_params_dup v)
def kayo_lambda_params_dup_step (r : kayo_lambda_params_dupIn → Outcome kayo_lambda_params_dupOut) (s : kayo_lambda_params_dupIn) := (kayo_lambda_params_dup_body s).run r
theorem kayo_lambda_params_dup_fuel_mono : FuelMono (runFuel kayo_lambda_params_dup_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lambda_params_dup_body)
def __kayo_fn_lambda_params_dup_fuel (fuel : Nat) (ps : (List KPat)) (seen : (KayoSet String)) : Outcome Bool := do
  match ← runFuel kayo_lambda_params_dup_step fuel (.call_lambda_params_dup ps seen) with
  | .ret_lambda_params_dup v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lambda_params_dup := @__kayo_fn_lambda_params_dup_fuel
def __kayo_fn_lambda_params_dup (ps : (List KPat)) (seen : (KayoSet String)) : Outcome Bool := __kayo_fn_lambda_params_dup_fuel defaultFuel ps seen
end
@[expose] section
inductive kayo_check_block_parityIn where
  | call_check_block_parity (b : KBlock)
  | call_check_expr_list_parity (es : (List KExpr))
  | call_check_expr_parity (e : KExpr)
  | call_check_field_inits_parity (fs : (List KFieldInit))
  | call_check_handle_arms_parity (arms : (List KHandleArm))
  | call_check_list_elems_parity (es : (List KListElem))
  | call_check_match_arms_parity (arms : (List KMatchArm))
  | call_check_stmts_parity (ss : (List KStmt))
inductive kayo_check_block_parityOut where
  | ret_check_block_parity : (Except String Unit) → kayo_check_block_parityOut
  | ret_check_expr_list_parity : (Except String Unit) → kayo_check_block_parityOut
  | ret_check_expr_parity : (Except String Unit) → kayo_check_block_parityOut
  | ret_check_field_inits_parity : (Except String Unit) → kayo_check_block_parityOut
  | ret_check_handle_arms_parity : (Except String Unit) → kayo_check_block_parityOut
  | ret_check_list_elems_parity : (Except String Unit) → kayo_check_block_parityOut
  | ret_check_match_arms_parity : (Except String Unit) → kayo_check_block_parityOut
  | ret_check_stmts_parity : (Except String Unit) → kayo_check_block_parityOut
abbrev __kayo_req_check_block_parity {ε : Type} (b : KBlock) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_block_parity b)) fun
    | .ret_check_block_parity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_expr_list_parity {ε : Type} (es : (List KExpr)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_expr_list_parity es)) fun
    | .ret_check_expr_list_parity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_expr_parity {ε : Type} (e : KExpr) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_expr_parity e)) fun
    | .ret_check_expr_parity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_field_inits_parity {ε : Type} (fs : (List KFieldInit)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_field_inits_parity fs)) fun
    | .ret_check_field_inits_parity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_handle_arms_parity {ε : Type} (arms : (List KHandleArm)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_handle_arms_parity arms)) fun
    | .ret_check_handle_arms_parity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_list_elems_parity {ε : Type} (es : (List KListElem)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_list_elems_parity es)) fun
    | .ret_check_list_elems_parity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_match_arms_parity {ε : Type} (arms : (List KMatchArm)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_match_arms_parity arms)) fun
    | .ret_check_match_arms_parity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_stmts_parity {ε : Type} (ss : (List KStmt)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_stmts_parity ss)) fun
    | .ret_check_stmts_parity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_block_parity (b : KBlock) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut Empty (Except String Unit) :=
  KayoBody.finish ((match b with | (KBlock.Empty ) => (pure (Except.ok ())) | (KBlock.Tail e) => ((__kayo_req_check_expr_parity e)) | (KBlock.ExprSeq e rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_check_expr_parity e)); KayoBody.err __k_tr_0); ((__kayo_req_check_block_parity rest))) | (KBlock.StmtSeq s rest) => (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_check_stmts_parity [s])); KayoBody.err __k_tr_2); ((__kayo_req_check_block_parity rest)))) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut String (Except String Unit)) Except.error
def __kayo_body_check_expr_list_parity (es : (List KExpr)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut Empty (Except String Unit) :=
  KayoBody.finish ((match es with | [] => (pure (Except.ok ())) | (e :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_check_expr_parity e)); KayoBody.err __k_tr_0); ((__kayo_req_check_expr_list_parity rest)))) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut String (Except String Unit)) Except.error
def __kayo_body_check_expr_parity (e : KExpr) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut Empty (Except String Unit) :=
  KayoBody.finish ((match e with | (KExpr.Unconstrained t) => (KayoBody.lift (__kayo_fn_check_builtin_type_arities [t])) | (KExpr.Inst ts target) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_builtin_type_arities ts)); KayoBody.err __k_tr_0); ((__kayo_req_check_expr_parity target))) | (KExpr.Turbofish n ts tail) => ((__kayo_req_check_expr_parity (__kayo_fn_turbofish_inst n ts tail))) | (KExpr.Block b) => ((__kayo_req_check_block_parity b)) | (KExpr.Tuple a rest) => (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_check_expr_parity a)); KayoBody.err __k_tr_2); ((__kayo_req_check_expr_list_parity rest))) | (KExpr.List es) => ((__kayo_req_check_list_elems_parity es)) | (KExpr.StructLit _ fs) | (KExpr.QualStruct _ _ fs) | (KExpr.MachineInit _ fs) | (KExpr.MachineRun _ fs) => ((__kayo_req_check_field_inits_parity fs)) | (KExpr.Call _ args) | (KExpr.QualCall _ _ args) => ((__kayo_req_check_expr_list_parity args)) | (KExpr.MethodCall base _ args) => (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_check_expr_parity base)); KayoBody.err __k_tr_4); ((__kayo_req_check_expr_list_parity args))) | (KExpr.Field a _) | (KExpr.Index a _) | (KExpr.Try a) | (KExpr.IsPat a _) | (KExpr.Neg a) | (KExpr.Not a) | (KExpr.HandleEffect a _) | (KExpr.Forall _ _ a) | (KExpr.Exists _ _ a) => ((__kayo_req_check_expr_parity a)) | (KExpr.Lambda ps a) => (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_lambda_params_dup (__kayo_fn_pat_list_vec ps) (KayoSet.empty : KayoSet String))); if __k_if_6 then (pure (Except.error "duplicate-declaration")) else ((__kayo_req_check_expr_parity a))) | (KExpr.Handle a arms) => (do let __k_lv_8 ← (do let __k_tr_7 ← ((__kayo_req_check_expr_parity a)); KayoBody.err __k_tr_7); ((__kayo_req_check_handle_arms_parity arms))) | (KExpr.Mul a b) | (KExpr.Div a b) | (KExpr.Rem a b) | (KExpr.Add a b) | (KExpr.Sub a b) | (KExpr.Concat a b) | (KExpr.Shl a b) | (KExpr.Shr a b) | (KExpr.BitAnd a b) | (KExpr.BitXor a b) | (KExpr.BitOr a b) | (KExpr.Eq a b) | (KExpr.Ne a b) | (KExpr.Lt a b) | (KExpr.Le a b) | (KExpr.Gt a b) | (KExpr.Ge a b) | (KExpr.And a b) | (KExpr.Or a b) | (KExpr.Implies a b) | (KExpr.Pipe a b) => (do let __k_lv_10 ← (do let __k_tr_9 ← ((__kayo_req_check_expr_parity a)); KayoBody.err __k_tr_9); ((__kayo_req_check_expr_parity b))) | (KExpr.If (KCondExpr.Wrap c) tb el) => (do let __k_lv_12 ← (do let __k_tr_11 ← ((__kayo_req_check_expr_parity c)); KayoBody.err __k_tr_11); (do let __k_lv_14 ← (do let __k_tr_13 ← ((__kayo_req_check_block_parity tb)); KayoBody.err __k_tr_13); (match el with | (Option.some ee) => ((__kayo_req_check_expr_parity ee)) | Option.none => (pure (Except.ok ()))))) | (KExpr.Match (KCondExpr.Wrap scr) arms) => (do let __k_lv_16 ← (do let __k_tr_15 ← ((__kayo_req_check_expr_parity scr)); KayoBody.err __k_tr_15); ((__kayo_req_check_match_arms_parity arms))) | (KExpr.Let _ opt_ty val body) => (do let __k_lv_18 ← (do let __k_tr_17 ← (KayoBody.lift (__kayo_fn_check_opt_type_arity opt_ty)); KayoBody.err __k_tr_17); (do let __k_lv_20 ← (do let __k_tr_19 ← ((__kayo_req_check_expr_parity val)); KayoBody.err __k_tr_19); ((__kayo_req_check_expr_parity body)))) | _ => (pure (Except.ok ()))) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut String (Except String Unit)) Except.error
def __kayo_body_check_field_inits_parity (fs : (List KFieldInit)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut Empty (Except String Unit) :=
  KayoBody.finish ((match fs with | [] => (pure (Except.ok ())) | ((KFieldInit.Init _ e) :: rest) | ((KFieldInit.Spread e) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_check_expr_parity e)); KayoBody.err __k_tr_0); ((__kayo_req_check_field_inits_parity rest))) | ((KFieldInit.Shorthand _) :: rest) => ((__kayo_req_check_field_inits_parity rest))) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut String (Except String Unit)) Except.error
def __kayo_body_check_handle_arms_parity (arms : (List KHandleArm)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut Empty (Except String Unit) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok ())) | ((KHandleArm.Arm _ rhs) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_check_expr_parity rhs)); KayoBody.err __k_tr_0); ((__kayo_req_check_handle_arms_parity rest)))) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut String (Except String Unit)) Except.error
def __kayo_body_check_list_elems_parity (es : (List KListElem)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut Empty (Except String Unit) :=
  KayoBody.finish ((match es with | [] => (pure (Except.ok ())) | ((KListElem.Expr e) :: rest) | ((KListElem.Spread e) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_check_expr_parity e)); KayoBody.err __k_tr_0); ((__kayo_req_check_list_elems_parity rest)))) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut String (Except String Unit)) Except.error
def __kayo_body_check_match_arms_parity (arms : (List KMatchArm)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut Empty (Except String Unit) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok ())) | ((KMatchArm.Arm _ wh rhs) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (match wh with | (Option.some wb) => ((__kayo_req_check_block_parity wb)) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_0); (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_check_expr_parity rhs)); KayoBody.err __k_tr_2); ((__kayo_req_check_match_arms_parity rest))))) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut String (Except String Unit)) Except.error
def __kayo_body_check_stmts_parity (ss : (List KStmt)) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut Empty (Except String Unit) :=
  KayoBody.finish ((match ss with | [] => (pure (Except.ok ())) | (s :: rest) => (do let __k_lv_3 ← (do let __k_tr_0 ← (match s with | (KStmt.Let _ opt_ty val) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_opt_type_arity opt_ty)); KayoBody.err __k_tr_1); ((__kayo_req_check_expr_parity val))) | (KStmt.Requires e) | (KStmt.Emit e) | (KStmt.Discard e) | (KStmt.Expr e) => ((__kayo_req_check_expr_parity e))); KayoBody.err __k_tr_0); ((__kayo_req_check_stmts_parity rest)))) : KayoBody kayo_check_block_parityIn kayo_check_block_parityOut String (Except String Unit)) Except.error
def kayo_check_block_parity_body : kayo_check_block_parityIn → KayoBody kayo_check_block_parityIn kayo_check_block_parityOut Empty kayo_check_block_parityOut
  | .call_check_block_parity b => do let v ← __kayo_body_check_block_parity b; pure (.ret_check_block_parity v)
  | .call_check_expr_list_parity es => do let v ← __kayo_body_check_expr_list_parity es; pure (.ret_check_expr_list_parity v)
  | .call_check_expr_parity e => do let v ← __kayo_body_check_expr_parity e; pure (.ret_check_expr_parity v)
  | .call_check_field_inits_parity fs => do let v ← __kayo_body_check_field_inits_parity fs; pure (.ret_check_field_inits_parity v)
  | .call_check_handle_arms_parity arms => do let v ← __kayo_body_check_handle_arms_parity arms; pure (.ret_check_handle_arms_parity v)
  | .call_check_list_elems_parity es => do let v ← __kayo_body_check_list_elems_parity es; pure (.ret_check_list_elems_parity v)
  | .call_check_match_arms_parity arms => do let v ← __kayo_body_check_match_arms_parity arms; pure (.ret_check_match_arms_parity v)
  | .call_check_stmts_parity ss => do let v ← __kayo_body_check_stmts_parity ss; pure (.ret_check_stmts_parity v)
def kayo_check_block_parity_step (r : kayo_check_block_parityIn → Outcome kayo_check_block_parityOut) (s : kayo_check_block_parityIn) := (kayo_check_block_parity_body s).run r
theorem kayo_check_block_parity_fuel_mono : FuelMono (runFuel kayo_check_block_parity_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_block_parity_body)
theorem kayo_check_block_parity_step_eq (__r : kayo_check_block_parityIn → Outcome kayo_check_block_parityOut) (b : KBlock) :
    kayo_check_block_parity_step __r (.call_check_block_parity b) =
      KayoProg.run (do let v ← __kayo_body_check_block_parity b; pure (.ret_check_block_parity v)) __r := rfl
abbrev kayo_check_expr_list_parityIn := kayo_check_block_parityIn
abbrev kayo_check_expr_list_parityOut := kayo_check_block_parityOut
abbrev kayo_check_expr_list_parity_step := kayo_check_block_parity_step
theorem kayo_check_expr_list_parity_fuel_mono : FuelMono (runFuel kayo_check_expr_list_parity_step) := kayo_check_block_parity_fuel_mono
theorem kayo_check_expr_list_parity_step_eq (__r : kayo_check_block_parityIn → Outcome kayo_check_block_parityOut) (es : (List KExpr)) :
    kayo_check_expr_list_parity_step __r (.call_check_expr_list_parity es) =
      KayoProg.run (do let v ← __kayo_body_check_expr_list_parity es; pure (.ret_check_expr_list_parity v)) __r := rfl
abbrev kayo_check_expr_parityIn := kayo_check_block_parityIn
abbrev kayo_check_expr_parityOut := kayo_check_block_parityOut
abbrev kayo_check_expr_parity_step := kayo_check_block_parity_step
theorem kayo_check_expr_parity_fuel_mono : FuelMono (runFuel kayo_check_expr_parity_step) := kayo_check_block_parity_fuel_mono
theorem kayo_check_expr_parity_step_eq (__r : kayo_check_block_parityIn → Outcome kayo_check_block_parityOut) (e : KExpr) :
    kayo_check_expr_parity_step __r (.call_check_expr_parity e) =
      KayoProg.run (do let v ← __kayo_body_check_expr_parity e; pure (.ret_check_expr_parity v)) __r := rfl
abbrev kayo_check_field_inits_parityIn := kayo_check_block_parityIn
abbrev kayo_check_field_inits_parityOut := kayo_check_block_parityOut
abbrev kayo_check_field_inits_parity_step := kayo_check_block_parity_step
theorem kayo_check_field_inits_parity_fuel_mono : FuelMono (runFuel kayo_check_field_inits_parity_step) := kayo_check_block_parity_fuel_mono
theorem kayo_check_field_inits_parity_step_eq (__r : kayo_check_block_parityIn → Outcome kayo_check_block_parityOut) (fs : (List KFieldInit)) :
    kayo_check_field_inits_parity_step __r (.call_check_field_inits_parity fs) =
      KayoProg.run (do let v ← __kayo_body_check_field_inits_parity fs; pure (.ret_check_field_inits_parity v)) __r := rfl
abbrev kayo_check_handle_arms_parityIn := kayo_check_block_parityIn
abbrev kayo_check_handle_arms_parityOut := kayo_check_block_parityOut
abbrev kayo_check_handle_arms_parity_step := kayo_check_block_parity_step
theorem kayo_check_handle_arms_parity_fuel_mono : FuelMono (runFuel kayo_check_handle_arms_parity_step) := kayo_check_block_parity_fuel_mono
theorem kayo_check_handle_arms_parity_step_eq (__r : kayo_check_block_parityIn → Outcome kayo_check_block_parityOut) (arms : (List KHandleArm)) :
    kayo_check_handle_arms_parity_step __r (.call_check_handle_arms_parity arms) =
      KayoProg.run (do let v ← __kayo_body_check_handle_arms_parity arms; pure (.ret_check_handle_arms_parity v)) __r := rfl
abbrev kayo_check_list_elems_parityIn := kayo_check_block_parityIn
abbrev kayo_check_list_elems_parityOut := kayo_check_block_parityOut
abbrev kayo_check_list_elems_parity_step := kayo_check_block_parity_step
theorem kayo_check_list_elems_parity_fuel_mono : FuelMono (runFuel kayo_check_list_elems_parity_step) := kayo_check_block_parity_fuel_mono
theorem kayo_check_list_elems_parity_step_eq (__r : kayo_check_block_parityIn → Outcome kayo_check_block_parityOut) (es : (List KListElem)) :
    kayo_check_list_elems_parity_step __r (.call_check_list_elems_parity es) =
      KayoProg.run (do let v ← __kayo_body_check_list_elems_parity es; pure (.ret_check_list_elems_parity v)) __r := rfl
abbrev kayo_check_match_arms_parityIn := kayo_check_block_parityIn
abbrev kayo_check_match_arms_parityOut := kayo_check_block_parityOut
abbrev kayo_check_match_arms_parity_step := kayo_check_block_parity_step
theorem kayo_check_match_arms_parity_fuel_mono : FuelMono (runFuel kayo_check_match_arms_parity_step) := kayo_check_block_parity_fuel_mono
theorem kayo_check_match_arms_parity_step_eq (__r : kayo_check_block_parityIn → Outcome kayo_check_block_parityOut) (arms : (List KMatchArm)) :
    kayo_check_match_arms_parity_step __r (.call_check_match_arms_parity arms) =
      KayoProg.run (do let v ← __kayo_body_check_match_arms_parity arms; pure (.ret_check_match_arms_parity v)) __r := rfl
abbrev kayo_check_stmts_parityIn := kayo_check_block_parityIn
abbrev kayo_check_stmts_parityOut := kayo_check_block_parityOut
abbrev kayo_check_stmts_parity_step := kayo_check_block_parity_step
theorem kayo_check_stmts_parity_fuel_mono : FuelMono (runFuel kayo_check_stmts_parity_step) := kayo_check_block_parity_fuel_mono
theorem kayo_check_stmts_parity_step_eq (__r : kayo_check_block_parityIn → Outcome kayo_check_block_parityOut) (ss : (List KStmt)) :
    kayo_check_stmts_parity_step __r (.call_check_stmts_parity ss) =
      KayoProg.run (do let v ← __kayo_body_check_stmts_parity ss; pure (.ret_check_stmts_parity v)) __r := rfl
def __kayo_fn_check_block_parity_fuel (fuel : Nat) (b : KBlock) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_parity_step fuel (.call_check_block_parity b) with
  | .ret_check_block_parity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_block_parity := @__kayo_fn_check_block_parity_fuel
def __kayo_fn_check_block_parity (b : KBlock) : Outcome (Except String Unit) := __kayo_fn_check_block_parity_fuel defaultFuel b
def __kayo_fn_check_expr_list_parity_fuel (fuel : Nat) (es : (List KExpr)) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_parity_step fuel (.call_check_expr_list_parity es) with
  | .ret_check_expr_list_parity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_expr_list_parity := @__kayo_fn_check_expr_list_parity_fuel
def __kayo_fn_check_expr_list_parity (es : (List KExpr)) : Outcome (Except String Unit) := __kayo_fn_check_expr_list_parity_fuel defaultFuel es
def __kayo_fn_check_expr_parity_fuel (fuel : Nat) (e : KExpr) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_parity_step fuel (.call_check_expr_parity e) with
  | .ret_check_expr_parity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_expr_parity := @__kayo_fn_check_expr_parity_fuel
def __kayo_fn_check_expr_parity (e : KExpr) : Outcome (Except String Unit) := __kayo_fn_check_expr_parity_fuel defaultFuel e
def __kayo_fn_check_field_inits_parity_fuel (fuel : Nat) (fs : (List KFieldInit)) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_parity_step fuel (.call_check_field_inits_parity fs) with
  | .ret_check_field_inits_parity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_field_inits_parity := @__kayo_fn_check_field_inits_parity_fuel
def __kayo_fn_check_field_inits_parity (fs : (List KFieldInit)) : Outcome (Except String Unit) := __kayo_fn_check_field_inits_parity_fuel defaultFuel fs
def __kayo_fn_check_handle_arms_parity_fuel (fuel : Nat) (arms : (List KHandleArm)) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_parity_step fuel (.call_check_handle_arms_parity arms) with
  | .ret_check_handle_arms_parity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_handle_arms_parity := @__kayo_fn_check_handle_arms_parity_fuel
def __kayo_fn_check_handle_arms_parity (arms : (List KHandleArm)) : Outcome (Except String Unit) := __kayo_fn_check_handle_arms_parity_fuel defaultFuel arms
def __kayo_fn_check_list_elems_parity_fuel (fuel : Nat) (es : (List KListElem)) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_parity_step fuel (.call_check_list_elems_parity es) with
  | .ret_check_list_elems_parity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_list_elems_parity := @__kayo_fn_check_list_elems_parity_fuel
def __kayo_fn_check_list_elems_parity (es : (List KListElem)) : Outcome (Except String Unit) := __kayo_fn_check_list_elems_parity_fuel defaultFuel es
def __kayo_fn_check_match_arms_parity_fuel (fuel : Nat) (arms : (List KMatchArm)) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_parity_step fuel (.call_check_match_arms_parity arms) with
  | .ret_check_match_arms_parity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_match_arms_parity := @__kayo_fn_check_match_arms_parity_fuel
def __kayo_fn_check_match_arms_parity (arms : (List KMatchArm)) : Outcome (Except String Unit) := __kayo_fn_check_match_arms_parity_fuel defaultFuel arms
def __kayo_fn_check_stmts_parity_fuel (fuel : Nat) (ss : (List KStmt)) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_parity_step fuel (.call_check_stmts_parity ss) with
  | .ret_check_stmts_parity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_stmts_parity := @__kayo_fn_check_stmts_parity_fuel
def __kayo_fn_check_stmts_parity (ss : (List KStmt)) : Outcome (Except String Unit) := __kayo_fn_check_stmts_parity_fuel defaultFuel ss
end
def __kayo_fn_check_params_arity (ps : (List KParam)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match ps with | [] => (pure (Except.ok ())) | ((KParam.Param _ t) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_builtin_type_arities [t])); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_params_arity rest)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_law_parity (ld : KLawDecl) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (match ld with | (KLawDecl.Law _ b) | (KLawDecl.LawUsing _ b _) | (KLawDecl.Premise _ b _) => (pure b)); (let body := __k_lv_0; (match body with | (KLawBody.Expr e) | (KLawBody.ForallSlice _ _ _ e) => (KayoBody.lift (__kayo_fn_check_expr_parity e)) | (KLawBody.ForallSliceInst _ _ ts _ e) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_builtin_type_arities (__kayo_fn_type_list_vec ts))); KayoBody.err __k_tr_1); (KayoBody.lift (__kayo_fn_check_expr_parity e))) | (KLawBody.ForallVals ps e) => (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_check_params_arity ps)); KayoBody.err __k_tr_3); (KayoBody.lift (__kayo_fn_check_expr_parity e)))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_abi_items_parity (xs : (List KAbiItem)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match xs with | [] => (pure (Except.ok ())) | (x :: rest) => (do let __k_lv_5 ← (do let __k_tr_0 ← (match x with | (KAbiItem.FnSig _ ps rt) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_params_arity ps)); KayoBody.err __k_tr_1); (KayoBody.lift (__kayo_fn_check_builtin_type_arities [rt]))) | (KAbiItem.RuleSig _ ps rt) => (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_check_params_arity ps)); KayoBody.err __k_tr_3); (KayoBody.lift (__kayo_fn_check_opt_type_arity rt))) | (KAbiItem.Law ld) => (KayoBody.lift (__kayo_fn_check_law_parity ld))); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_abi_items_parity rest)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_grammar_syms_known (syms : (List KGrammarSym)) (nts : (KayoSet String)) (toks : (KayoSet String)) : KayoRes (Except String Unit) :=
  kayoFinishErr ((match syms with | [] => (pure (Except.ok ())) | (s :: rest) => (do let __k_lv_0 ← (match s with | (KGrammarSym.TypedOne _ nt) | (KGrammarSym.TypedOpt _ nt) | (KGrammarSym.TypedMany0 _ nt) | (KGrammarSym.TypedMany1 _ nt) | (KGrammarSym.TypedSep0 _ nt _) | (KGrammarSym.TypedSep1 _ nt _) => (pure (Option.some nt)) | (KGrammarSym.TypedCall _ nt _) => (pure (Option.some nt)) | (KGrammarSym.TypedSep0Trailing _ nt _) | (KGrammarSym.TypedSep1Trailing _ nt _) => (pure (Option.some nt)) | _ => (pure Option.none)); (let ref_nt := __k_lv_0; (do let __k_lv_3 ← (do let __k_tr_1 ← (match ref_nt with | (Option.some nt) => (do let __k_if_2 ← (if (!(KayoSet.contains nts nt)) then (pure (!(KayoSet.contains toks nt))) else pure false); if __k_if_2 then (pure (Except.error "unknown-nonterminal")) else (pure (Except.ok ()))) | Option.none => (pure (Except.ok ()))); kayoUnwrapErr __k_tr_1); (KayoLift.kLift (__kayo_fn_check_grammar_syms_known rest nts toks)))))) : KayoErr String (Except String Unit))
def __kayo_fn_check_nt_block_refs (sub : (List KGrammarItemDecl)) (nts : (KayoSet String)) (toks : (KayoSet String)) : KayoRes (Except String Unit) :=
  kayoFinishErr ((match sub with | [] => (pure (Except.ok ())) | (d :: rest) => (do let __k_lv_4 ← (do let __k_tr_0 ← (match d with | (KGrammarItemDecl.RuleLead first syms _) => (KayoLift.kLift (__kayo_fn_check_grammar_syms_known ([first] ++ syms) nts toks)) | (KGrammarItemDecl.IdentRule _ tail) => (match tail with | (KGrammarIdentTail.TokCapRule _ syms _) | (KGrammarIdentTail.TokVariantRule _ _ syms _) | (KGrammarIdentTail.ByteReadRule _ _ _ syms _) => (KayoLift.kLift (__kayo_fn_check_grammar_syms_known syms nts toks)) | (KGrammarIdentTail.TypedOneRule nt syms _) | (KGrammarIdentTail.TypedOptRule nt syms _) | (KGrammarIdentTail.TypedMany0Rule nt syms _) | (KGrammarIdentTail.TypedMany1Rule nt syms _) | (KGrammarIdentTail.TypedSep0Rule nt _ syms _) | (KGrammarIdentTail.TypedSep1Rule nt _ syms _) => (do let __k_if_1 ← (if (!(KayoSet.contains nts nt)) then (pure (!(KayoSet.contains toks nt))) else pure false); if __k_if_1 then (pure (Except.error "unknown-nonterminal")) else (KayoLift.kLift (__kayo_fn_check_grammar_syms_known syms nts toks))) | (KGrammarIdentTail.TypedCallRule nt _ syms _) => (do let __k_if_2 ← (if (!(KayoSet.contains nts nt)) then (pure (!(KayoSet.contains toks nt))) else pure false); if __k_if_2 then (pure (Except.error "unknown-nonterminal")) else (KayoLift.kLift (__kayo_fn_check_grammar_syms_known syms nts toks))) | (KGrammarIdentTail.TypedSep0TrailingRule nt _ syms _) | (KGrammarIdentTail.TypedSep1TrailingRule nt _ syms _) => (do let __k_if_3 ← (if (!(KayoSet.contains nts nt)) then (pure (!(KayoSet.contains toks nt))) else pure false); if __k_if_3 then (pure (Except.error "unknown-nonterminal")) else (KayoLift.kLift (__kayo_fn_check_grammar_syms_known syms nts toks))) | (KGrammarIdentTail.NonTermRule syms _) => (KayoLift.kLift (__kayo_fn_check_grammar_syms_known syms nts toks)) | (KGrammarIdentTail.NonTermBlock _ _) | (KGrammarIdentTail.NonTermBlockSelf _) | (KGrammarIdentTail.ParamNonTermBlock _ _ _) => (pure (Except.ok ()))) | _ => (pure (Except.ok ()))); kayoUnwrapErr __k_tr_0); (KayoLift.kLift (__kayo_fn_check_nt_block_refs rest nts toks)))) : KayoErr String (Except String Unit))
def __kayo_fn_check_all_nt_blocks_refs (ds : (List KGrammarItemDecl)) (nts : (KayoSet String)) (toks : (KayoSet String)) : KayoRes (Except String Unit) :=
  kayoFinishErr ((match ds with | [] => (pure (Except.ok ())) | (d :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (match d with | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlock _ sub)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlockSelf sub)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.ParamNonTermBlock _ _ sub)) => (KayoLift.kLift (__kayo_fn_check_nt_block_refs sub nts toks)) | _ => (pure (Except.ok ()))); kayoUnwrapErr __k_tr_0); (KayoLift.kLift (__kayo_fn_check_all_nt_blocks_refs rest nts toks)))) : KayoErr String (Except String Unit))
def __kayo_fn_visible_item (name : String) (env : CheckEnv) : (Except String Unit) :=
  Id.run ((if (KayoMap.contains (env).private_items name) then (pure (Except.error "private-import")) else (pure (Except.ok ()))) : Id (Except String Unit))
@[expose] section
inductive kayo_check_field_patternsIn where
  | call_check_field_patterns (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv)
  | call_check_pattern (p : KPat) (env : CheckEnv)
  | call_check_patterns (ps : (List KPat)) (env : CheckEnv)
inductive kayo_check_field_patternsOut where
  | ret_check_field_patterns : (Except String (List String)) → kayo_check_field_patternsOut
  | ret_check_pattern : (Except String (List String)) → kayo_check_field_patternsOut
  | ret_check_patterns : (Except String (List String)) → kayo_check_field_patternsOut
abbrev __kayo_req_check_field_patterns {ε : Type} (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_check_field_patternsIn kayo_check_field_patternsOut ε (Except String (List String)) :=
  KayoBody.bind (KayoBody.request (.call_check_field_patterns fs seen env)) fun
    | .ret_check_field_patterns v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_pattern {ε : Type} (p : KPat) (env : CheckEnv) : KayoBody kayo_check_field_patternsIn kayo_check_field_patternsOut ε (Except String (List String)) :=
  KayoBody.bind (KayoBody.request (.call_check_pattern p env)) fun
    | .ret_check_pattern v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_patterns {ε : Type} (ps : (List KPat)) (env : CheckEnv) : KayoBody kayo_check_field_patternsIn kayo_check_field_patternsOut ε (Except String (List String)) :=
  KayoBody.bind (KayoBody.request (.call_check_patterns ps env)) fun
    | .ret_check_patterns v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_field_patterns (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_check_field_patternsIn kayo_check_field_patternsOut Empty (Except String (List String)) :=
  KayoBody.finish ((match fs with | [] => (pure (Except.ok ([] : List String))) | (f :: rest) => (do let __k_lv_0 ← (match f with | (KFieldPat.Shorthand n) => (pure (n, (KPat.Var n))) | (KFieldPat.Field n p) => (pure (n, p))); (let __k_p1_6 := (__k_lv_0).1; let __k_p2_7 := (__k_lv_0).2; (let name := __k_p1_6; (let pat := __k_p2_7; (if (KayoSet.contains seen name) then (pure (Except.error "duplicate-pattern-field")) else (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_check_pattern pat env)); KayoBody.err __k_tr_1); (let names := __k_lv_2; (do let __k_arg_5 ← (do let __k_b_4 ← (do let __k_tr_3 ← ((__kayo_req_check_field_patterns rest (KayoSet.insert seen name) env)); KayoBody.err __k_tr_3); pure (names ++ __k_b_4)); pure (Except.ok __k_arg_5)))))))))) : KayoBody kayo_check_field_patternsIn kayo_check_field_patternsOut String (Except String (List String))) Except.error
def __kayo_body_check_pattern (p : KPat) (env : CheckEnv) : KayoBody kayo_check_field_patternsIn kayo_check_field_patternsOut Empty (Except String (List String)) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (match p with | (KPat.CtorUnit n _) | (KPat.CtorTuple n _ _) | (KPat.CtorStruct n _ _) | (KPat.Struct n _) => (pure (__kayo_fn_visible_item (KayoConcat.kConcat "type:" n) env)) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_0); (match p with | (KPat.Var x) => (pure (Except.ok [x])) | (KPat.At x inner) => (do let __k_arg_4 ← (do let __k_b_3 ← (do let __k_tr_2 ← ((__kayo_req_check_pattern inner env)); KayoBody.err __k_tr_2); pure ([x] ++ __k_b_3)); pure (Except.ok __k_arg_4)) | (KPat.Or a b) => (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_check_pattern b env)); KayoBody.err __k_tr_5); ((__kayo_req_check_pattern a env))) | (KPat.Tuple a ps) => ((__kayo_req_check_patterns ([a] ++ (__kayo_fn_pat_list_vec ps)) env)) | (KPat.List es) => (do let __k_lv_11 ← (do let __k_fl_7 ← (pure (__kayo_fn_list_pat_elem_list_vec es)); let __k_fi_8 ← (pure ([] : List KPat)); __k_fl_7.foldlM (fun __fold_acc_0 __fold_el_1 => (let elem := __fold_el_1; (do let __k_e_10 ← (match elem with | (KListPatElem.Elem q) => (pure q) | (KListPatElem.RestBind n) => (pure (KPat.Var n)) | (KListPatElem.RestWild ) => (pure KPat.Wild)); pure (__fold_acc_0 ++ [__k_e_10])))) __k_fi_8); (let ps := __k_lv_11; ((__kayo_req_check_patterns ps env)))) | (KPat.CtorTuple _ _ ps) => ((__kayo_req_check_patterns (__kayo_fn_pat_list_vec ps) env)) | (KPat.CtorStruct _ _ fs) | (KPat.Struct _ fs) | (KPat.AnonStruct fs) => (do let __k_lv_12 ← (pure (__kayo_fn_field_pat_list_unpack fs)); (let __k_p1_13 := (__k_lv_12).1; let __k_p2_14 := (__k_lv_12).2; (let fields := __k_p1_13; ((__kayo_req_check_field_patterns fields (KayoSet.empty : KayoSet String) env))))) | (KPat.Bits bs) => (do let __k_arg_15 ← (KayoLift.kLift (__kayo_fn_bit_binders bs)); pure (Except.ok __k_arg_15)) | _ => (pure (Except.ok ([] : List String))))) : KayoBody kayo_check_field_patternsIn kayo_check_field_patternsOut String (Except String (List String))) Except.error
def __kayo_body_check_patterns (ps : (List KPat)) (env : CheckEnv) : KayoBody kayo_check_field_patternsIn kayo_check_field_patternsOut Empty (Except String (List String)) :=
  KayoBody.finish ((match ps with | [] => (pure (Except.ok ([] : List String))) | (p :: rest) => (do let __k_arg_4 ← (do let __k_a_1 ← (do let __k_tr_0 ← ((__kayo_req_check_pattern p env)); KayoBody.err __k_tr_0); let __k_b_3 ← (do let __k_tr_2 ← ((__kayo_req_check_patterns rest env)); KayoBody.err __k_tr_2); pure (__k_a_1 ++ __k_b_3)); pure (Except.ok __k_arg_4))) : KayoBody kayo_check_field_patternsIn kayo_check_field_patternsOut String (Except String (List String))) Except.error
def kayo_check_field_patterns_body : kayo_check_field_patternsIn → KayoBody kayo_check_field_patternsIn kayo_check_field_patternsOut Empty kayo_check_field_patternsOut
  | .call_check_field_patterns fs seen env => do let v ← __kayo_body_check_field_patterns fs seen env; pure (.ret_check_field_patterns v)
  | .call_check_pattern p env => do let v ← __kayo_body_check_pattern p env; pure (.ret_check_pattern v)
  | .call_check_patterns ps env => do let v ← __kayo_body_check_patterns ps env; pure (.ret_check_patterns v)
def kayo_check_field_patterns_step (r : kayo_check_field_patternsIn → Outcome kayo_check_field_patternsOut) (s : kayo_check_field_patternsIn) := (kayo_check_field_patterns_body s).run r
theorem kayo_check_field_patterns_fuel_mono : FuelMono (runFuel kayo_check_field_patterns_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_field_patterns_body)
theorem kayo_check_field_patterns_step_eq (__r : kayo_check_field_patternsIn → Outcome kayo_check_field_patternsOut) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    kayo_check_field_patterns_step __r (.call_check_field_patterns fs seen env) =
      KayoProg.run (do let v ← __kayo_body_check_field_patterns fs seen env; pure (.ret_check_field_patterns v)) __r := rfl
abbrev kayo_check_patternIn := kayo_check_field_patternsIn
abbrev kayo_check_patternOut := kayo_check_field_patternsOut
abbrev kayo_check_pattern_step := kayo_check_field_patterns_step
theorem kayo_check_pattern_fuel_mono : FuelMono (runFuel kayo_check_pattern_step) := kayo_check_field_patterns_fuel_mono
theorem kayo_check_pattern_step_eq (__r : kayo_check_field_patternsIn → Outcome kayo_check_field_patternsOut) (p : KPat) (env : CheckEnv) :
    kayo_check_pattern_step __r (.call_check_pattern p env) =
      KayoProg.run (do let v ← __kayo_body_check_pattern p env; pure (.ret_check_pattern v)) __r := rfl
abbrev kayo_check_patternsIn := kayo_check_field_patternsIn
abbrev kayo_check_patternsOut := kayo_check_field_patternsOut
abbrev kayo_check_patterns_step := kayo_check_field_patterns_step
theorem kayo_check_patterns_fuel_mono : FuelMono (runFuel kayo_check_patterns_step) := kayo_check_field_patterns_fuel_mono
theorem kayo_check_patterns_step_eq (__r : kayo_check_field_patternsIn → Outcome kayo_check_field_patternsOut) (ps : (List KPat)) (env : CheckEnv) :
    kayo_check_patterns_step __r (.call_check_patterns ps env) =
      KayoProg.run (do let v ← __kayo_body_check_patterns ps env; pure (.ret_check_patterns v)) __r := rfl
def __kayo_fn_check_field_patterns_fuel (fuel : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) : Outcome (Except String (List String)) := do
  match ← runFuel kayo_check_field_patterns_step fuel (.call_check_field_patterns fs seen env) with
  | .ret_check_field_patterns v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_field_patterns := @__kayo_fn_check_field_patterns_fuel
def __kayo_fn_check_field_patterns (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) : Outcome (Except String (List String)) := __kayo_fn_check_field_patterns_fuel defaultFuel fs seen env
def __kayo_fn_check_pattern_fuel (fuel : Nat) (p : KPat) (env : CheckEnv) : Outcome (Except String (List String)) := do
  match ← runFuel kayo_check_field_patterns_step fuel (.call_check_pattern p env) with
  | .ret_check_pattern v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_pattern := @__kayo_fn_check_pattern_fuel
def __kayo_fn_check_pattern (p : KPat) (env : CheckEnv) : Outcome (Except String (List String)) := __kayo_fn_check_pattern_fuel defaultFuel p env
def __kayo_fn_check_patterns_fuel (fuel : Nat) (ps : (List KPat)) (env : CheckEnv) : Outcome (Except String (List String)) := do
  match ← runFuel kayo_check_field_patterns_step fuel (.call_check_patterns ps env) with
  | .ret_check_patterns v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_patterns := @__kayo_fn_check_patterns_fuel
def __kayo_fn_check_patterns (ps : (List KPat)) (env : CheckEnv) : Outcome (Except String (List String)) := __kayo_fn_check_patterns_fuel defaultFuel ps env
end
def __kayo_fn_pattern_scope (p : KPat) (env : CheckEnv) : Outcome (Except String CheckEnv) :=
  (KayoBody.finish ((do let __k_arg_2 ← (do let __k_arg_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_pattern p env)); KayoBody.err __k_tr_0); pure (__kayo_fn_bind_names __k_arg_1 env)); pure (Except.ok __k_arg_2)) : KayoBody Unit Unit String (Except String CheckEnv)) Except.error : KayoBody Unit Unit Empty (Except String CheckEnv)).run (fun _ => .timeout)
@[expose] section
inductive kayo_v2_is_nat_argIn where
  | call_v2_is_nat_arg (t : KType) (consts : (KayoMap String Int))
inductive kayo_v2_is_nat_argOut where
  | ret_v2_is_nat_arg : Bool → kayo_v2_is_nat_argOut
abbrev __kayo_req_v2_is_nat_arg {ε : Type} (t : KType) (consts : (KayoMap String Int)) : KayoBody kayo_v2_is_nat_argIn kayo_v2_is_nat_argOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_v2_is_nat_arg t consts)) fun
    | .ret_v2_is_nat_arg v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_is_nat_arg (t : KType) (consts : (KayoMap String Int)) : KayoBody kayo_v2_is_nat_argIn kayo_v2_is_nat_argOut Empty Bool :=
  (match t with | (KType.NatLit _) => (pure true) | (KType.NatAdd a b) | (KType.NatSub a b) | (KType.NatMul a b) => (do let __k_sc_0 ← ((__kayo_req_v2_is_nat_arg a consts)); if __k_sc_0 then ((__kayo_req_v2_is_nat_arg b consts)) else pure false) | (KType.Named x) => (pure (KayoMap.contains consts x)) | _ => (pure false))
def kayo_v2_is_nat_arg_body : kayo_v2_is_nat_argIn → KayoBody kayo_v2_is_nat_argIn kayo_v2_is_nat_argOut Empty kayo_v2_is_nat_argOut
  | .call_v2_is_nat_arg t consts => do let v ← __kayo_body_v2_is_nat_arg t consts; pure (.ret_v2_is_nat_arg v)
def kayo_v2_is_nat_arg_step (r : kayo_v2_is_nat_argIn → Outcome kayo_v2_is_nat_argOut) (s : kayo_v2_is_nat_argIn) := (kayo_v2_is_nat_arg_body s).run r
theorem kayo_v2_is_nat_arg_fuel_mono : FuelMono (runFuel kayo_v2_is_nat_arg_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_is_nat_arg_body)
def __kayo_fn_v2_is_nat_arg_fuel (fuel : Nat) (t : KType) (consts : (KayoMap String Int)) : Outcome Bool := do
  match ← runFuel kayo_v2_is_nat_arg_step fuel (.call_v2_is_nat_arg t consts) with
  | .ret_v2_is_nat_arg v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_is_nat_arg := @__kayo_fn_v2_is_nat_arg_fuel
def __kayo_fn_v2_is_nat_arg (t : KType) (consts : (KayoMap String Int)) : Outcome Bool := __kayo_fn_v2_is_nat_arg_fuel defaultFuel t consts
end
@[expose] section
inductive kayo_v2_is_nat_formIn where
  | call_v2_is_nat_form (t : KType) (consts : (KayoMap String Int))
inductive kayo_v2_is_nat_formOut where
  | ret_v2_is_nat_form : Bool → kayo_v2_is_nat_formOut
abbrev __kayo_req_v2_is_nat_form {ε : Type} (t : KType) (consts : (KayoMap String Int)) : KayoBody kayo_v2_is_nat_formIn kayo_v2_is_nat_formOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_v2_is_nat_form t consts)) fun
    | .ret_v2_is_nat_form v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_is_nat_form (t : KType) (consts : (KayoMap String Int)) : KayoBody kayo_v2_is_nat_formIn kayo_v2_is_nat_formOut Empty Bool :=
  (match t with | (KType.NatLit _) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (pure true) | (KType.Named x) => (pure (KayoMap.contains consts x)) | _ => (pure false))
def kayo_v2_is_nat_form_body : kayo_v2_is_nat_formIn → KayoBody kayo_v2_is_nat_formIn kayo_v2_is_nat_formOut Empty kayo_v2_is_nat_formOut
  | .call_v2_is_nat_form t consts => do let v ← __kayo_body_v2_is_nat_form t consts; pure (.ret_v2_is_nat_form v)
def kayo_v2_is_nat_form_step (r : kayo_v2_is_nat_formIn → Outcome kayo_v2_is_nat_formOut) (s : kayo_v2_is_nat_formIn) := (kayo_v2_is_nat_form_body s).run r
theorem kayo_v2_is_nat_form_fuel_mono : FuelMono (runFuel kayo_v2_is_nat_form_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_is_nat_form_body)
def __kayo_fn_v2_is_nat_form_fuel (fuel : Nat) (t : KType) (consts : (KayoMap String Int)) : Outcome Bool := do
  match ← runFuel kayo_v2_is_nat_form_step fuel (.call_v2_is_nat_form t consts) with
  | .ret_v2_is_nat_form v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_is_nat_form := @__kayo_fn_v2_is_nat_form_fuel
def __kayo_fn_v2_is_nat_form (t : KType) (consts : (KayoMap String Int)) : Outcome Bool := __kayo_fn_v2_is_nat_form_fuel defaultFuel t consts
end
@[expose] section
inductive kayo_visible_argsIn where
  | call_visible_args (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv)
  | call_visible_types (ts : (List KType)) (env : CheckEnv)
inductive kayo_visible_argsOut where
  | ret_visible_args : (Except String Unit) → kayo_visible_argsOut
  | ret_visible_types : (Except String Unit) → kayo_visible_argsOut
abbrev __kayo_req_visible_args {ε : Type} (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) : KayoBody kayo_visible_argsIn kayo_visible_argsOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_visible_args ps args env)) fun
    | .ret_visible_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_visible_types {ε : Type} (ts : (List KType)) (env : CheckEnv) : KayoBody kayo_visible_argsIn kayo_visible_argsOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_visible_types ts env)) fun
    | .ret_visible_types v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_visible_args (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) : KayoBody kayo_visible_argsIn kayo_visible_argsOut Empty (Except String Unit) :=
  KayoBody.finish ((let __k_scrut_0 := (ps, args); (match __k_scrut_0 with | ((p :: pr), (a :: ar)) => (do let __k_lv_6 ← (do let __k_tr_1 ← (do let __k_scrut_4 ← (do let __k_t1_2 ← (KayoLift.kLift (__kayo_fn_v2_param_min p)); let __k_t2_3 ← (KayoBody.lift (__kayo_fn_v2_is_nat_form a (env).nat_bounds)); pure (__k_t1_2, __k_t2_3)); (match __k_scrut_4 with | ((Option.some _), true) => (do let __k_if_5 ← (KayoBody.lift (__kayo_fn_v2_is_nat_arg a (env).nat_bounds)); if __k_if_5 then (pure (Except.ok ())) else (pure (Except.error "type-mismatch"))) | (Option.none, false) => ((__kayo_req_visible_types [a] env)) | _ => (pure (Except.error "type-mismatch")))); KayoBody.err __k_tr_1); ((__kayo_req_visible_args pr ar env))) | _ => (pure (Except.ok ())))) : KayoBody kayo_visible_argsIn kayo_visible_argsOut String (Except String Unit)) Except.error
def __kayo_body_visible_types (ts : (List KType)) (env : CheckEnv) : KayoBody kayo_visible_argsIn kayo_visible_argsOut Empty (Except String Unit) :=
  KayoBody.finish ((match ts with | [] => (pure (Except.ok ())) | (t :: rest) => (do let __k_lv_31 ← (do let __k_tr_0 ← (match t with | (KType.Named n) => (if (KayoMap.contains (env).nat_bounds n) then (pure (Except.error "type-mismatch")) else (do let __k_if_1 ← (if (KayoSet.contains (env).active_type_params n) then pure true else (pure (n == "Span"))); if __k_if_1 then (pure (Except.ok ())) else (do let __k_if_2 ← (if (KayoMap.contains (env).struct_fields n) then pure true else (pure (KayoMap.contains (env).enums n))); if __k_if_2 then (do let __k_lv_4 ← (do let __k_tr_3 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "type:" n) env)); KayoBody.err __k_tr_3); (if (KayoMap.contains (env).type_params n) then (pure (Except.error "type-mismatch")) else (pure (Except.ok ())))) else (do let __k_if_5 ← (KayoLift.kLift (__kayo_fn_list_contains_str ["Option", "Result", "List", "Trace", "Map", "Set", "Pool"] n)); if __k_if_5 then (pure (Except.error "parse-error")) else (if (KayoSet.contains (env).hooks n) then (pure (__kayo_fn_visible_item (KayoConcat.kConcat "hook:" n) env)) else (if (KayoSet.contains (env).declared_machines n) then (do let __k_lv_7 ← (do let __k_tr_6 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "machine:" n) env)); KayoBody.err __k_tr_6); (if (KayoMap.contains (env).type_params n) then (pure (Except.error "type-mismatch")) else (pure (Except.ok ())))) else (pure (Except.error "type-mismatch")))))))) | (KType.Generic "Pool" args) => (let arg_list := (__kayo_fn_type_list_vec args); (if ((UInt64.ofNat (arg_list).length) != (1 : UInt64)) then (pure (Except.error "parse-error")) else (match arg_list with | [(KType.Named m)] => (do let __k_lv_10 ← (do let __k_tr_9 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "machine:" m) env)); KayoBody.err __k_tr_9); (do let __k_if_11 ← (if (KayoSet.contains (env).declared_machines m) then (pure (KayoMap.contains (env).type_params m)) else pure false); if __k_if_11 then (pure (Except.error "type-mismatch")) else (if (KayoSet.contains (env).declared_machines m) then (pure (Except.ok ())) else (pure (Except.error "unknown-pool-machine"))))) | _ => (pure (Except.error "unknown-pool-machine"))))) | (KType.Generic "Trace" args) => (let arg_list := (__kayo_fn_type_list_vec args); (if ((UInt64.ofNat (arg_list).length) != (1 : UInt64)) then (pure (Except.error "parse-error")) else (match arg_list with | [(KType.Named m)] => (do let __k_lv_14 ← (do let __k_tr_13 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "machine:" m) env)); KayoBody.err __k_tr_13); (do let __k_if_15 ← (if (KayoSet.contains (env).declared_machines m) then (pure (KayoMap.contains (env).type_params m)) else pure false); if __k_if_15 then (pure (Except.error "type-mismatch")) else (if (KayoSet.contains (env).declared_machines m) then (pure (Except.ok ())) else (pure (Except.error "type-mismatch"))))) | _ => (pure (Except.error "type-mismatch"))))) | (KType.Generic n args) => (let arg_list := (__kayo_fn_type_list_vec args); (let arity := (UInt64.ofNat (arg_list).length); (do let __k_if_19 ← (do let __k_sc_18 ← (if (n == "List") then pure true else (pure (n == "Set"))); if __k_sc_18 then pure true else (pure (n == "Option"))); if __k_if_19 then (if (arity != (1 : UInt64)) then (pure (Except.error "parse-error")) else ((__kayo_req_visible_types arg_list env))) else (if (n == "Cst") then (if (arity != (1 : UInt64)) then (pure (Except.error "type-mismatch")) else ((__kayo_req_visible_types arg_list env))) else (do let __k_if_20 ← (if (n == "Map") then pure true else (pure (n == "Result"))); if __k_if_20 then (if (arity != (2 : UInt64)) then (pure (Except.error "parse-error")) else ((__kayo_req_visible_types arg_list env))) else (do let __k_if_21 ← (if (KayoMap.contains (env).struct_fields n) then pure true else (pure (KayoMap.contains (env).enums n))); if __k_if_21 then (do let __k_lv_23 ← (do let __k_tr_22 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "type:" n) env)); KayoBody.err __k_tr_22); (if (arity != (UInt64.ofNat ((KayoMap.getOr (env).type_params n ([] : List String))).length)) then (pure (Except.error "type-mismatch")) else (do let __k_lv_25 ← (do let __k_tr_24 ← ((__kayo_req_visible_args (KayoMap.getOr (env).generics n ([] : List KGenericParam)) arg_list env)); KayoBody.err __k_tr_24); (KayoLift.kLift (__kayo_fn_check_bounds_met n (KayoMap.getOr (env).generics n ([] : List KGenericParam)) arg_list env))))) else (if (KayoSet.contains (env).declared_machines n) then (do let __k_lv_27 ← (do let __k_tr_26 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "machine:" n) env)); KayoBody.err __k_tr_26); (do let __k_if_28 ← (if (arity == (0 : UInt64)) then pure true else (pure (arity != (UInt64.ofNat ((KayoMap.getOr (env).type_params n ([] : List String))).length)))); if __k_if_28 then (pure (Except.error "type-mismatch")) else (do let __k_lv_30 ← (do let __k_tr_29 ← ((__kayo_req_visible_args (KayoMap.getOr (env).generics n ([] : List KGenericParam)) arg_list env)); KayoBody.err __k_tr_29); (KayoLift.kLift (__kayo_fn_check_bounds_met n (KayoMap.getOr (env).generics n ([] : List KGenericParam)) arg_list env))))) else (pure (Except.error "type-mismatch"))))))))) | (KType.Tuple a args) => ((__kayo_req_visible_types ([a] ++ (__kayo_fn_type_list_vec args)) env)) | (KType.MachineStates m _) => ((__kayo_req_visible_types [m] env)) | (KType.NatLit _) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (pure (Except.error "type-mismatch")) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_0); ((__kayo_req_visible_types rest env)))) : KayoBody kayo_visible_argsIn kayo_visible_argsOut String (Except String Unit)) Except.error
def kayo_visible_args_body : kayo_visible_argsIn → KayoBody kayo_visible_argsIn kayo_visible_argsOut Empty kayo_visible_argsOut
  | .call_visible_args ps args env => do let v ← __kayo_body_visible_args ps args env; pure (.ret_visible_args v)
  | .call_visible_types ts env => do let v ← __kayo_body_visible_types ts env; pure (.ret_visible_types v)
def kayo_visible_args_step (r : kayo_visible_argsIn → Outcome kayo_visible_argsOut) (s : kayo_visible_argsIn) := (kayo_visible_args_body s).run r
theorem kayo_visible_args_fuel_mono : FuelMono (runFuel kayo_visible_args_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_visible_args_body)
theorem kayo_visible_args_step_eq (__r : kayo_visible_argsIn → Outcome kayo_visible_argsOut) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) :
    kayo_visible_args_step __r (.call_visible_args ps args env) =
      KayoProg.run (do let v ← __kayo_body_visible_args ps args env; pure (.ret_visible_args v)) __r := rfl
abbrev kayo_visible_typesIn := kayo_visible_argsIn
abbrev kayo_visible_typesOut := kayo_visible_argsOut
abbrev kayo_visible_types_step := kayo_visible_args_step
theorem kayo_visible_types_fuel_mono : FuelMono (runFuel kayo_visible_types_step) := kayo_visible_args_fuel_mono
theorem kayo_visible_types_step_eq (__r : kayo_visible_argsIn → Outcome kayo_visible_argsOut) (ts : (List KType)) (env : CheckEnv) :
    kayo_visible_types_step __r (.call_visible_types ts env) =
      KayoProg.run (do let v ← __kayo_body_visible_types ts env; pure (.ret_visible_types v)) __r := rfl
def __kayo_fn_visible_args_fuel (fuel : Nat) (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_visible_args_step fuel (.call_visible_args ps args env) with
  | .ret_visible_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_visible_args := @__kayo_fn_visible_args_fuel
def __kayo_fn_visible_args (ps : (List KGenericParam)) (args : (List KType)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_visible_args_fuel defaultFuel ps args env
def __kayo_fn_visible_types_fuel (fuel : Nat) (ts : (List KType)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_visible_args_step fuel (.call_visible_types ts env) with
  | .ret_visible_types v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_visible_types := @__kayo_fn_visible_types_fuel
def __kayo_fn_visible_types (ts : (List KType)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_visible_types_fuel defaultFuel ts env
end
@[expose] def __kayo_fn_inst_target (target : KExpr) : ((Option String) × String) :=
  Id.run ((match target with | (KExpr.Call f _) => (pure ((Option.some f), "")) | (KExpr.QualCall n _ _) | (KExpr.QualPath n _) | (KExpr.QualStruct n _ _) | (KExpr.StructLit n _) | (KExpr.MachineInit n _) | (KExpr.MachineRun n _) => (pure (Option.none, n)) | _ => (pure (Option.none, ""))) : Id ((Option String) × String))
def __kayo_fn_check_inst_args (ts : (List KType)) (target : KExpr) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (pure (__kayo_fn_inst_target target)); (let __k_p1_11 := (__k_lv_0).1; let __k_p2_12 := (__k_lv_0).2; (let callee := __k_p1_11; (let n := __k_p2_12; (do let __k_lv_1 ← (match callee with | (Option.some f) => (pure (KayoMap.getOr (env).fn_generics f ([] : List KGenericParam))) | Option.none => (pure ((__kayo_fn_builtin_generics n) ++ (KayoMap.getOr (env).generics n ([] : List KGenericParam))))); (let gps := __k_lv_1; (do let __k_lv_5 ← (do let __k_tr_2 ← (match callee with | (Option.some f) => (pure (__kayo_fn_visible_item (KayoConcat.kConcat "fn:" f) env)) | Option.none => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "type:" n) env)); KayoBody.err __k_tr_3); (pure (__kayo_fn_visible_item (KayoConcat.kConcat "machine:" n) env)))); KayoBody.err __k_tr_2); (do let __k_if_6 ← (if ((UInt64.ofNat (gps).length) == (0 : UInt64)) then pure true else (pure ((UInt64.ofNat (gps).length) != (UInt64.ofNat (ts).length)))); if __k_if_6 then (pure (Except.error "type-mismatch")) else (if (n == "Pool") then (do let __k_arg_8 ← (do let __k_el_7 ← (KayoLift.kLift (__kayo_fn_ty_applied n ts)); pure [__k_el_7]); KayoBody.lift (__kayo_fn_visible_types __k_arg_8 env)) else (do let __k_lv_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_visible_args gps ts env)); KayoBody.err __k_tr_9); (KayoLift.kLift (__kayo_fn_check_bounds_met n gps ts env)))))))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_form (e : KExpr) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match e with | (KExpr.MachineRun n _) => (do let __k_lv_1 ← (do let __k_tr_0 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "machine:" n) env)); KayoBody.err __k_tr_0); (if ((env).place).in_world1 then (pure (Except.error "machine-run-in-world1")) else (pure (Except.ok ())))) | (KExpr.MachineInit n _) => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "machine:" n) env)); KayoBody.err __k_tr_2); (do let __k_if_5 ← (do let __k_sc_4 ← (if ((env).place).in_world1 then (pure (!((env).place).in_rule)) else pure false); if __k_sc_4 then (pure (KayoSet.contains (env).declared_machines n)) else pure false); if __k_if_5 then (pure (Except.error "machine-run-in-world1")) else (pure (Except.ok ())))) | (KExpr.Call f args) => (do let __k_lv_7 ← (do let __k_tr_6 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "fn:" f) env)); KayoBody.err __k_tr_6); (do let __k_lv_9 ← (do let __k_tr_8 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "query:" f) env)); KayoBody.err __k_tr_8); (do let __k_lv_11 ← (do let __k_tr_10 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "law:" f) env)); KayoBody.err __k_tr_10); (if (KayoMap.contains (env).pending f) then (pure (Except.error "world2-cycle")) else (do let __k_if_12 ← (if ((env).place).in_world1 then (pure (KayoSet.contains (env).queries f)) else pure false); if __k_if_12 then (pure (Except.error "query-in-where")) else (let __k_scrut_13 := (f, args); (match __k_scrut_13 with | ("undef", [(KExpr.StrLit label)]) => (do let __k_if_14 ← (KayoBody.lift (__kayo_fn_is_ident_str (kayoStrUnescapeLit label))); if __k_if_14 then (pure (Except.ok ())) else (pure (Except.error "type-mismatch"))) | ("undef", _) => (pure (Except.error "type-mismatch")) | _ => (pure (Except.ok ()))))))))) | (KExpr.QualCall ns _ _) => (do let __k_lv_16 ← (do let __k_tr_15 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "type:" ns) env)); KayoBody.err __k_tr_15); (do let __k_lv_18 ← (do let __k_tr_17 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "machine:" ns) env)); KayoBody.err __k_tr_17); (do let __k_lv_20 ← (do let __k_tr_19 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "hook:" ns) env)); KayoBody.err __k_tr_19); (do let __k_if_22 ← (do let __k_sc_21 ← (if ((env).place).in_rule then (pure (KayoSet.contains (env).hooks ns)) else pure false); if __k_sc_21 then (pure (!(KayoSet.contains ((env).place).hooks ns))) else pure false); if __k_if_22 then (pure (Except.error "undeclared-hook")) else (pure (Except.ok ())))))) | (KExpr.StructLit n _) | (KExpr.QualStruct n _ _) | (KExpr.QualPath n _) => (pure (__kayo_fn_visible_item (KayoConcat.kConcat "type:" n) env)) | (KExpr.HandleEffect _ bindings) => (do let __k_fl_23 ← (KayoLift.kLift (__kayo_fn_effect_binds_vec bindings)); let __k_fi_24 ← (pure (Except.ok ())); __k_fl_23.foldlM (fun prev binding => (do let __k_lv_26 ← (do let __k_tr_25 ← (pure prev); KayoBody.err __k_tr_25); (do let __k_lv_28 ← (do let __k_tr_27 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "hook:" (binding).fst) env)); KayoBody.err __k_tr_27); (pure (__kayo_fn_visible_item (KayoConcat.kConcat "const:" (binding).snd) env))))) __k_fi_24) | (KExpr.IsPat _ p) => (do let __k_lv_30 ← (do let __k_tr_29 ← (KayoBody.lift (__kayo_fn_check_pattern p env)); KayoBody.err __k_tr_29); (pure (Except.ok ()))) | (KExpr.Var n) => (pure (__kayo_fn_visible_item (KayoConcat.kConcat "const:" n) env)) | (KExpr.Unconstrained t) => (KayoBody.lift (__kayo_fn_visible_types [t] env)) | (KExpr.Inst ts target) => (KayoBody.lift (__kayo_fn_check_inst_args ts target env)) | (KExpr.Pipe _ _) => (pure (Except.error "parse-error")) | _ => (pure (Except.ok ()))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_field_init_exprs (fs : (List KFieldInit)) : (List KExpr) :=
  Id.run ((do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_scrut_3 ← (match f with | (KFieldInit.Shorthand _) => (pure Option.none) | (KFieldInit.Init _ e) => (pure (Option.some e)) | (KFieldInit.Spread e) => (pure (Option.some e))); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List KExpr))
def __kayo_fn_handle_arm_exprs (arms : (List KHandleArm)) : (List KExpr) :=
  Id.run ((do let __k_fl_0 ← (pure arms); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let arm := __fold_el_1; (do let __k_e_3 ← (match arm with | (KHandleArm.Arm _ rhs) => (pure rhs)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) : Id (List KExpr))
def __kayo_fn_opt_block_exprs (b : (Option KBlock)) : KayoRes (List KExpr) :=
  (match b with | (Option.some bb) => (KayoLift.kLift (__kayo_fn_block_exprs bb)) | Option.none => (pure ([] : List KExpr)))
def __kayo_fn_match_arm_exprs (arms : (List KMatchArm)) : KayoRes (List KExpr) :=
  (match arms with | [] => (pure ([] : List KExpr)) | ((KMatchArm.Arm _ wh rhs) :: rest) => (do let __k_a_1 ← (do let __k_l_0 ← (KayoLift.kLift (__kayo_fn_opt_block_exprs wh)); pure (__k_l_0 ++ [rhs])); let __k_b_2 ← (KayoLift.kLift (__kayo_fn_match_arm_exprs rest)); pure (__k_a_1 ++ __k_b_2)))
def __kayo_fn_expr_children (e : KExpr) : KayoRes (List KExpr) :=
  (match e with | (KExpr.Try a) | (KExpr.HandleEffect a _) | (KExpr.Field a _) | (KExpr.Index a _) | (KExpr.IsPat a _) | (KExpr.Neg a) | (KExpr.Not a) | (KExpr.Lambda _ a) | (KExpr.Forall _ _ a) | (KExpr.Exists _ _ a) => (pure [a]) | (KExpr.Inst _ _) | (KExpr.Turbofish _ _ _) => (pure [(__kayo_fn_strip_inst e)]) | (KExpr.Handle a arms) => (pure ([a] ++ (__kayo_fn_handle_arm_exprs arms))) | (KExpr.Block b) => (KayoLift.kLift (__kayo_fn_block_exprs b)) | (KExpr.Tuple a rest) => (pure ([a] ++ rest)) | (KExpr.List es) => (pure (__kayo_fn_list_elem_exprs es)) | (KExpr.StructLit _ fs) | (KExpr.QualStruct _ _ fs) | (KExpr.MachineInit _ fs) | (KExpr.MachineRun _ fs) => (pure (__kayo_fn_field_init_exprs fs)) | (KExpr.Call _ args) | (KExpr.QualCall _ _ args) => (pure args) | (KExpr.MethodCall a _ args) => (pure ([a] ++ args)) | (KExpr.Mul a b) | (KExpr.Div a b) | (KExpr.Rem a b) | (KExpr.Add a b) | (KExpr.Sub a b) | (KExpr.Concat a b) | (KExpr.Shl a b) | (KExpr.Shr a b) | (KExpr.BitAnd a b) | (KExpr.BitXor a b) | (KExpr.BitOr a b) | (KExpr.Eq a b) | (KExpr.Ne a b) | (KExpr.Lt a b) | (KExpr.Le a b) | (KExpr.Gt a b) | (KExpr.Ge a b) | (KExpr.And a b) | (KExpr.Or a b) | (KExpr.Implies a b) | (KExpr.Pipe a b) | (KExpr.Let _ _ a b) => (pure [a, b]) | (KExpr.If (KCondExpr.Wrap c) th (Option.some ee)) => (do let __k_l_1 ← (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_block_exprs th)); pure ([c] ++ __k_b_0)); pure (__k_l_1 ++ [ee])) | (KExpr.If (KCondExpr.Wrap c) th Option.none) => (do let __k_b_2 ← (KayoLift.kLift (__kayo_fn_block_exprs th)); pure ([c] ++ __k_b_2)) | (KExpr.Match (KCondExpr.Wrap scr) arms) => (do let __k_b_3 ← (KayoLift.kLift (__kayo_fn_match_arm_exprs arms)); pure ([scr] ++ __k_b_3)) | _ => (pure ([] : List KExpr)))
def __kayo_fn_state_scope_m5check (p : KStatePat) (env : CheckEnv) : Outcome (Except String CheckEnv) :=
  (KayoBody.finish ((match p with | (KStatePat.Unit _) => (pure (Except.ok env)) | (KStatePat.Tuple _ ps) => (do let __k_arg_2 ← (do let __k_arg_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_patterns (__kayo_fn_pat_list_vec ps) env)); KayoBody.err __k_tr_0); pure (__kayo_fn_bind_names __k_arg_1 env)); pure (Except.ok __k_arg_2)) | (KStatePat.Struct _ fs) => (KayoBody.lift (__kayo_fn_pattern_scope (KPat.AnonStruct fs) env))) : KayoBody Unit Unit String (Except String CheckEnv)) Except.error : KayoBody Unit Unit Empty (Except String CheckEnv)).run (fun _ => .timeout)
@[expose] section
inductive kayo_check_blockIn where
  | call_check_block (b : KBlock) (env : CheckEnv)
  | call_check_expr (e : KExpr) (env : CheckEnv)
  | call_check_exprs (es : (List KExpr)) (env : CheckEnv)
  | call_check_inits (fs : (List KFieldInit)) (env : CheckEnv)
  | call_check_stmts (b : KBlock) (env : CheckEnv)
inductive kayo_check_blockOut where
  | ret_check_block : (Except String Unit) → kayo_check_blockOut
  | ret_check_expr : (Except String Unit) → kayo_check_blockOut
  | ret_check_exprs : (Except String Unit) → kayo_check_blockOut
  | ret_check_inits : (Except String Unit) → kayo_check_blockOut
  | ret_check_stmts : (Except String CheckEnv) → kayo_check_blockOut
abbrev __kayo_req_check_block {ε : Type} (b : KBlock) (env : CheckEnv) : KayoBody kayo_check_blockIn kayo_check_blockOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_block b env)) fun
    | .ret_check_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_expr {ε : Type} (e : KExpr) (env : CheckEnv) : KayoBody kayo_check_blockIn kayo_check_blockOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_expr e env)) fun
    | .ret_check_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_exprs {ε : Type} (es : (List KExpr)) (env : CheckEnv) : KayoBody kayo_check_blockIn kayo_check_blockOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_exprs es env)) fun
    | .ret_check_exprs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_inits {ε : Type} (fs : (List KFieldInit)) (env : CheckEnv) : KayoBody kayo_check_blockIn kayo_check_blockOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_inits fs env)) fun
    | .ret_check_inits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_stmts {ε : Type} (b : KBlock) (env : CheckEnv) : KayoBody kayo_check_blockIn kayo_check_blockOut ε (Except String CheckEnv) :=
  KayoBody.bind (KayoBody.request (.call_check_stmts b env)) fun
    | .ret_check_stmts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_block (b : KBlock) (env : CheckEnv) : KayoBody kayo_check_blockIn kayo_check_blockOut Empty (Except String Unit) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_check_stmts b env)); KayoBody.err __k_tr_0); (pure (Except.ok ()))) : KayoBody kayo_check_blockIn kayo_check_blockOut String (Except String Unit)) Except.error
def __kayo_body_check_expr (e : KExpr) (env : CheckEnv) : KayoBody kayo_check_blockIn kayo_check_blockOut Empty (Except String Unit) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_form e env)); KayoBody.err __k_tr_0); (match e with | (KExpr.Turbofish n ts tail) => ((__kayo_req_check_expr (__kayo_fn_turbofish_inst n ts tail) env)) | (KExpr.Block b) => ((__kayo_req_check_block b env)) | (KExpr.StructLit _ fs) | (KExpr.QualStruct _ _ fs) | (KExpr.MachineInit _ fs) | (KExpr.MachineRun _ fs) => ((__kayo_req_check_inits fs env)) | (KExpr.Handle a arms) => (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_check_expr a env)); KayoBody.err __k_tr_2); (do let __k_fl_4 ← (pure arms); let __k_fi_5 ← (pure (Except.ok ())); __k_fl_4.foldlM (fun prev arm => (do let __k_lv_7 ← (do let __k_tr_6 ← (pure prev); KayoBody.err __k_tr_6); (do let __k_lv_8 ← (pure arm); (match __k_lv_8 with | KHandleArm.Arm __k_cv_11 __k_cv_12 => (let p := __k_cv_11; (let rhs := __k_cv_12; (do let __k_arg_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_state_scope_m5check p env)); KayoBody.err __k_tr_9); (__kayo_req_check_expr rhs __k_arg_10)))))))) __k_fi_5)) | (KExpr.If (KCondExpr.Wrap c) t el) => (do let __k_lv_14 ← (do let __k_tr_13 ← ((__kayo_req_check_expr c env)); KayoBody.err __k_tr_13); (do let __k_lv_16 ← (do let __k_tr_15 ← ((__kayo_req_check_block t env)); KayoBody.err __k_tr_15); (match el with | (Option.some x) => ((__kayo_req_check_expr x env)) | Option.none => (pure (Except.ok ()))))) | (KExpr.Match (KCondExpr.Wrap scr) arms) => (do let __k_lv_18 ← (do let __k_tr_17 ← ((__kayo_req_check_expr scr env)); KayoBody.err __k_tr_17); (do let __k_fl_19 ← (pure arms); let __k_fi_20 ← (pure (Except.ok ())); __k_fl_19.foldlM (fun prev arm => (do let __k_lv_22 ← (do let __k_tr_21 ← (pure prev); KayoBody.err __k_tr_21); (do let __k_lv_23 ← (pure arm); (match __k_lv_23 with | KMatchArm.Arm __k_cv_28 __k_cv_29 __k_cv_30 => (let p := __k_cv_28; (let wh := __k_cv_29; (let rhs := __k_cv_30; (do let __k_lv_25 ← (do let __k_tr_24 ← (KayoBody.lift (__kayo_fn_pattern_scope p env)); KayoBody.err __k_tr_24); (let scope := __k_lv_25; (do let __k_arg_27 ← (match wh with | (Option.some b) => (do let __k_tr_26 ← ((__kayo_req_check_stmts b scope)); KayoBody.err __k_tr_26) | Option.none => (pure scope)); (__kayo_req_check_expr rhs __k_arg_27))))))))))) __k_fi_20)) | (KExpr.Lambda ps body) => (do let __k_arg_33 ← (do let __k_arg_32 ← (do let __k_tr_31 ← (KayoBody.lift (__kayo_fn_check_patterns (__kayo_fn_pat_list_vec ps) env)); KayoBody.err __k_tr_31); pure (__kayo_fn_bind_names __k_arg_32 env)); (__kayo_req_check_expr body __k_arg_33)) | (KExpr.Forall n xs body) | (KExpr.Exists n xs body) => (do let __k_lv_35 ← (do let __k_tr_34 ← ((__kayo_req_check_expr (KExpr.Var xs) env)); KayoBody.err __k_tr_34); ((__kayo_req_check_expr body (__kayo_fn_bind_names [n] env)))) | (KExpr.Let p ann val body) => ((__kayo_req_check_block (KBlock.StmtSeq (KStmt.Let p ann val) (KBlock.Tail body)) env)) | _ => (do let __k_arg_36 ← (KayoLift.kLift (__kayo_fn_expr_children e)); (__kayo_req_check_exprs __k_arg_36 env)))) : KayoBody kayo_check_blockIn kayo_check_blockOut String (Except String Unit)) Except.error
def __kayo_body_check_exprs (es : (List KExpr)) (env : CheckEnv) : KayoBody kayo_check_blockIn kayo_check_blockOut Empty (Except String Unit) :=
  KayoBody.finish ((do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev e => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); ((__kayo_req_check_expr e env)))) __k_fi_1) : KayoBody kayo_check_blockIn kayo_check_blockOut String (Except String Unit)) Except.error
def __kayo_body_check_inits (fs : (List KFieldInit)) (env : CheckEnv) : KayoBody kayo_check_blockIn kayo_check_blockOut Empty (Except String Unit) :=
  (do let __k_arg_4 ← (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_3 ← (match f with | (KFieldInit.Init _ e) | (KFieldInit.Spread e) => (pure e) | (KFieldInit.Shorthand n) => (pure (KExpr.Var n))); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); (__kayo_req_check_exprs __k_arg_4 env))
def __kayo_body_check_stmts (b : KBlock) (env : CheckEnv) : KayoBody kayo_check_blockIn kayo_check_blockOut Empty (Except String CheckEnv) :=
  KayoBody.finish ((match b with | (KBlock.Empty ) => (pure (Except.ok env)) | (KBlock.Tail e) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_check_expr e env)); KayoBody.err __k_tr_0); (pure (Except.ok env))) | (KBlock.ExprSeq e rest) => (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_check_expr e env)); KayoBody.err __k_tr_2); ((__kayo_req_check_stmts rest env))) | (KBlock.StmtSeq (KStmt.Let p ann e) rest) => (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_check_expr e env)); KayoBody.err __k_tr_4); (do let __k_lv_7 ← (do let __k_tr_6 ← (match ann with | (Option.some t) => (KayoBody.lift (__kayo_fn_visible_types [t] env)) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_6); (do let __k_arg_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_pattern_scope p env)); KayoBody.err __k_tr_8); (__kayo_req_check_stmts rest __k_arg_9)))) | (KBlock.StmtSeq (KStmt.Emit e) rest) => (if ((env).place).has_emits then (do let __k_lv_11 ← (do let __k_tr_10 ← ((__kayo_req_check_expr e env)); KayoBody.err __k_tr_10); ((__kayo_req_check_stmts rest env))) else (pure (Except.error "emit-without-event-tape"))) | (KBlock.StmtSeq (KStmt.Requires e) rest) | (KBlock.StmtSeq (KStmt.Discard e) rest) | (KBlock.StmtSeq (KStmt.Expr e) rest) => (do let __k_lv_13 ← (do let __k_tr_12 ← ((__kayo_req_check_expr e env)); KayoBody.err __k_tr_12); ((__kayo_req_check_stmts rest env)))) : KayoBody kayo_check_blockIn kayo_check_blockOut String (Except String CheckEnv)) Except.error
def kayo_check_block_body : kayo_check_blockIn → KayoBody kayo_check_blockIn kayo_check_blockOut Empty kayo_check_blockOut
  | .call_check_block b env => do let v ← __kayo_body_check_block b env; pure (.ret_check_block v)
  | .call_check_expr e env => do let v ← __kayo_body_check_expr e env; pure (.ret_check_expr v)
  | .call_check_exprs es env => do let v ← __kayo_body_check_exprs es env; pure (.ret_check_exprs v)
  | .call_check_inits fs env => do let v ← __kayo_body_check_inits fs env; pure (.ret_check_inits v)
  | .call_check_stmts b env => do let v ← __kayo_body_check_stmts b env; pure (.ret_check_stmts v)
def kayo_check_block_step (r : kayo_check_blockIn → Outcome kayo_check_blockOut) (s : kayo_check_blockIn) := (kayo_check_block_body s).run r
theorem kayo_check_block_fuel_mono : FuelMono (runFuel kayo_check_block_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_block_body)
theorem kayo_check_block_step_eq (__r : kayo_check_blockIn → Outcome kayo_check_blockOut) (b : KBlock) (env : CheckEnv) :
    kayo_check_block_step __r (.call_check_block b env) =
      KayoProg.run (do let v ← __kayo_body_check_block b env; pure (.ret_check_block v)) __r := rfl
abbrev kayo_check_exprIn := kayo_check_blockIn
abbrev kayo_check_exprOut := kayo_check_blockOut
abbrev kayo_check_expr_step := kayo_check_block_step
theorem kayo_check_expr_fuel_mono : FuelMono (runFuel kayo_check_expr_step) := kayo_check_block_fuel_mono
theorem kayo_check_expr_step_eq (__r : kayo_check_blockIn → Outcome kayo_check_blockOut) (e : KExpr) (env : CheckEnv) :
    kayo_check_expr_step __r (.call_check_expr e env) =
      KayoProg.run (do let v ← __kayo_body_check_expr e env; pure (.ret_check_expr v)) __r := rfl
abbrev kayo_check_exprsIn := kayo_check_blockIn
abbrev kayo_check_exprsOut := kayo_check_blockOut
abbrev kayo_check_exprs_step := kayo_check_block_step
theorem kayo_check_exprs_fuel_mono : FuelMono (runFuel kayo_check_exprs_step) := kayo_check_block_fuel_mono
theorem kayo_check_exprs_step_eq (__r : kayo_check_blockIn → Outcome kayo_check_blockOut) (es : (List KExpr)) (env : CheckEnv) :
    kayo_check_exprs_step __r (.call_check_exprs es env) =
      KayoProg.run (do let v ← __kayo_body_check_exprs es env; pure (.ret_check_exprs v)) __r := rfl
abbrev kayo_check_initsIn := kayo_check_blockIn
abbrev kayo_check_initsOut := kayo_check_blockOut
abbrev kayo_check_inits_step := kayo_check_block_step
theorem kayo_check_inits_fuel_mono : FuelMono (runFuel kayo_check_inits_step) := kayo_check_block_fuel_mono
theorem kayo_check_inits_step_eq (__r : kayo_check_blockIn → Outcome kayo_check_blockOut) (fs : (List KFieldInit)) (env : CheckEnv) :
    kayo_check_inits_step __r (.call_check_inits fs env) =
      KayoProg.run (do let v ← __kayo_body_check_inits fs env; pure (.ret_check_inits v)) __r := rfl
abbrev kayo_check_stmtsIn := kayo_check_blockIn
abbrev kayo_check_stmtsOut := kayo_check_blockOut
abbrev kayo_check_stmts_step := kayo_check_block_step
theorem kayo_check_stmts_fuel_mono : FuelMono (runFuel kayo_check_stmts_step) := kayo_check_block_fuel_mono
theorem kayo_check_stmts_step_eq (__r : kayo_check_blockIn → Outcome kayo_check_blockOut) (b : KBlock) (env : CheckEnv) :
    kayo_check_stmts_step __r (.call_check_stmts b env) =
      KayoProg.run (do let v ← __kayo_body_check_stmts b env; pure (.ret_check_stmts v)) __r := rfl
def __kayo_fn_check_block_fuel (fuel : Nat) (b : KBlock) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_step fuel (.call_check_block b env) with
  | .ret_check_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_block := @__kayo_fn_check_block_fuel
def __kayo_fn_check_block (b : KBlock) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_check_block_fuel defaultFuel b env
def __kayo_fn_check_expr_fuel (fuel : Nat) (e : KExpr) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_step fuel (.call_check_expr e env) with
  | .ret_check_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_expr := @__kayo_fn_check_expr_fuel
def __kayo_fn_check_expr (e : KExpr) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_check_expr_fuel defaultFuel e env
def __kayo_fn_check_exprs_fuel (fuel : Nat) (es : (List KExpr)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_step fuel (.call_check_exprs es env) with
  | .ret_check_exprs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_exprs := @__kayo_fn_check_exprs_fuel
def __kayo_fn_check_exprs (es : (List KExpr)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_check_exprs_fuel defaultFuel es env
def __kayo_fn_check_inits_fuel (fuel : Nat) (fs : (List KFieldInit)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_block_step fuel (.call_check_inits fs env) with
  | .ret_check_inits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_inits := @__kayo_fn_check_inits_fuel
def __kayo_fn_check_inits (fs : (List KFieldInit)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_check_inits_fuel defaultFuel fs env
def __kayo_fn_check_stmts_fuel (fuel : Nat) (b : KBlock) (env : CheckEnv) : Outcome (Except String CheckEnv) := do
  match ← runFuel kayo_check_block_step fuel (.call_check_stmts b env) with
  | .ret_check_stmts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_stmts := @__kayo_fn_check_stmts_fuel
def __kayo_fn_check_stmts (b : KBlock) (env : CheckEnv) : Outcome (Except String CheckEnv) := __kayo_fn_check_stmts_fuel defaultFuel b env
end
def __kayo_fn_check_attrs (attrs : (List KAttr)) (env : CheckEnv) : Outcome (Except String Unit) :=
  ((do let __k_arg_4 ← (do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_scrut_3 ← (match a with | (KAttr.Decreases e) => (pure (Option.some e)) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); KayoBody.lift (__kayo_fn_check_exprs __k_arg_4 env)) : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_attrs_parity (attrs : (List KAttr)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match attrs with | [] => (pure (Except.ok ())) | ((KAttr.Decreases e) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_expr_parity e)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_attrs_parity rest))) | (_ :: rest) => (KayoBody.lift (__kayo_fn_check_attrs_parity rest))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_kind_of_opt (t : (Option KType)) (env : CheckEnv) : Outcome String :=
  ((match t with | (Option.some x) => (KayoBody.lift (__kayo_fn_type_resource_kind x (env).typing)) | Option.none => (pure "copy")) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] section
inductive kayo_check_field_borrowIn where
  | call_check_field_borrow (e : KExpr) (env : CheckEnv)
inductive kayo_check_field_borrowOut where
  | ret_check_field_borrow : (Except String Unit) → kayo_check_field_borrowOut
abbrev __kayo_req_check_field_borrow {ε : Type} (e : KExpr) (env : CheckEnv) : KayoBody kayo_check_field_borrowIn kayo_check_field_borrowOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_field_borrow e env)) fun
    | .ret_check_field_borrow v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_field_borrow (e : KExpr) (env : CheckEnv) : KayoBody kayo_check_field_borrowIn kayo_check_field_borrowOut Empty (Except String Unit) :=
  KayoBody.finish ((match e with | (KExpr.Field (KExpr.Var x) f) => (let __k_scrut_0 := (KayoMap.get ((env).typing).vars x); (match __k_scrut_0 with | (Option.some t) => (do let __k_if_3 ← (if (KayoMap.contains (env).struct_fields ((__kayo_fn_ty_head t)).fst) then (do let __k_cmp_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_field_type (env).typing t f)); KayoBody.lift (__kayo_fn_kind_of_opt __k_arg_1 env)); pure (__k_cmp_2 != "copy")) else pure false); if __k_if_3 then (pure (Except.error "linear-field-borrow")) else (pure (Except.ok ()))) | Option.none => (pure (Except.ok ())))) | (KExpr.Field inner _) | (KExpr.Try inner) | (KExpr.Neg inner) | (KExpr.Not inner) | (KExpr.Inst _ inner) => ((__kayo_req_check_field_borrow inner env)) | (KExpr.Call _ _) | (KExpr.QualCall _ _ _) | (KExpr.MethodCall _ _ _) | (KExpr.Tuple _ _) | (KExpr.StructLit _ _) | (KExpr.QualStruct _ _ _) | (KExpr.Add _ _) | (KExpr.Sub _ _) | (KExpr.Mul _ _) | (KExpr.Div _ _) | (KExpr.Eq _ _) | (KExpr.Lt _ _) => (do let __k_fl_4 ← (KayoBody.lift (__kayo_fn_parts e)); let __k_fi_5 ← (pure (Except.ok ())); __k_fl_4.foldlM (fun prev x => (do let __k_lv_7 ← (do let __k_tr_6 ← (pure prev); KayoBody.err __k_tr_6); ((__kayo_req_check_field_borrow x env)))) __k_fi_5) | _ => (pure (Except.ok ()))) : KayoBody kayo_check_field_borrowIn kayo_check_field_borrowOut String (Except String Unit)) Except.error
def kayo_check_field_borrow_body : kayo_check_field_borrowIn → KayoBody kayo_check_field_borrowIn kayo_check_field_borrowOut Empty kayo_check_field_borrowOut
  | .call_check_field_borrow e env => do let v ← __kayo_body_check_field_borrow e env; pure (.ret_check_field_borrow v)
def kayo_check_field_borrow_step (r : kayo_check_field_borrowIn → Outcome kayo_check_field_borrowOut) (s : kayo_check_field_borrowIn) := (kayo_check_field_borrow_body s).run r
theorem kayo_check_field_borrow_fuel_mono : FuelMono (runFuel kayo_check_field_borrow_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_field_borrow_body)
def __kayo_fn_check_field_borrow_fuel (fuel : Nat) (e : KExpr) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_field_borrow_step fuel (.call_check_field_borrow e env) with
  | .ret_check_field_borrow v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_field_borrow := @__kayo_fn_check_field_borrow_fuel
def __kayo_fn_check_field_borrow (e : KExpr) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_check_field_borrow_fuel defaultFuel e env
end
def __kayo_fn_merge_branch_resources (orig : (List (String × (String × Bool)))) (r_a : (KayoMap String (String × Bool))) (r_b : (KayoMap String (String × Bool))) : KayoRes (Except String (KayoMap String (String × Bool))) :=
  (match orig with | [] => (pure (Except.ok r_a)) | ((k, (kind, _)) :: rest) => (do let __k_lv_1 ← (let __k_scrut_0 := (KayoMap.get r_a k); (match __k_scrut_0 with | (Option.some (_, c)) => (pure c) | Option.none => (pure false))); (let ca := __k_lv_1; (do let __k_lv_3 ← (let __k_scrut_2 := (KayoMap.get r_b k); (match __k_scrut_2 with | (Option.some (_, c)) => (pure c) | Option.none => (pure false))); (let cb := __k_lv_3; (if (ca != cb) then (if (kind == "linear") then (pure (Except.error "linear-unconsumed")) else (pure (Except.error "affine-unconsumed"))) else (KayoLift.kLift (__kayo_fn_merge_branch_resources rest r_a r_b))))))))
def __kayo_fn_verify_scope_consumed (entries : (List (String × (String × Bool)))) (outer : (KayoMap String (String × Bool))) : KayoRes (Except String Unit) :=
  (match entries with | [] => (pure (Except.ok ())) | ((k, (kind, consumed)) :: rest) => (let is_outer := (KayoMap.contains outer k); (do let __k_if_1 ← (if (!is_outer) then (pure (!consumed)) else pure false); if __k_if_1 then (if (kind == "linear") then (pure (Except.error "linear-unconsumed")) else (pure (Except.error "affine-unconsumed"))) else (KayoLift.kLift (__kayo_fn_verify_scope_consumed rest outer)))))
@[expose] section
inductive kayo_expr_moves_varIn where
  | call_expr_moves_var (e : KExpr) (x : String)
inductive kayo_expr_moves_varOut where
  | ret_expr_moves_var : Bool → kayo_expr_moves_varOut
abbrev __kayo_req_expr_moves_var {ε : Type} (e : KExpr) (x : String) : KayoBody kayo_expr_moves_varIn kayo_expr_moves_varOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_expr_moves_var e x)) fun
    | .ret_expr_moves_var v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_expr_moves_var (e : KExpr) (x : String) : KayoBody kayo_expr_moves_varIn kayo_expr_moves_varOut Empty Bool :=
  (do let __k_lv_0 ← (match e with | (KExpr.Call _ args) | (KExpr.QualCall _ _ args) => (KayoLift.kLift (__kayo_fn_args_have_var args x)) | _ => (pure false)); (let here := __k_lv_0; (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_parts e)); let __k_fi_2 ← (pure here); __k_fl_1.foldlM (fun moved a => (if moved then pure true else ((__kayo_req_expr_moves_var a x)))) __k_fi_2)))
def kayo_expr_moves_var_body : kayo_expr_moves_varIn → KayoBody kayo_expr_moves_varIn kayo_expr_moves_varOut Empty kayo_expr_moves_varOut
  | .call_expr_moves_var e x => do let v ← __kayo_body_expr_moves_var e x; pure (.ret_expr_moves_var v)
def kayo_expr_moves_var_step (r : kayo_expr_moves_varIn → Outcome kayo_expr_moves_varOut) (s : kayo_expr_moves_varIn) := (kayo_expr_moves_var_body s).run r
theorem kayo_expr_moves_var_fuel_mono : FuelMono (runFuel kayo_expr_moves_var_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_expr_moves_var_body)
def __kayo_fn_expr_moves_var_fuel (fuel : Nat) (e : KExpr) (x : String) : Outcome Bool := do
  match ← runFuel kayo_expr_moves_var_step fuel (.call_expr_moves_var e x) with
  | .ret_expr_moves_var v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_expr_moves_var := @__kayo_fn_expr_moves_var_fuel
def __kayo_fn_expr_moves_var (e : KExpr) (x : String) : Outcome Bool := __kayo_fn_expr_moves_var_fuel defaultFuel e x
end
def __kayo_fn_lent_binding_moved (ps : (List (KPat × KType))) (body : KExpr) (env : CheckEnv) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun moved p => (if moved then pure true else (let __k_scrut_2 := (p).fst; (match __k_scrut_2 with | (KPat.Var x) => (do let __k_sc_4 ← (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_type_resource_kind (p).snd (env).typing)); pure (__k_cmp_3 != "copy")); if __k_sc_4 then (KayoBody.lift (__kayo_fn_expr_moves_var body x)) else pure false) | _ => (pure false))))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_moved_out (res : (KayoMap String (String × Bool))) (hidden : (List String)) : KayoRes (KayoMap String (String × Bool)) :=
  (do let __k_fl_0 ← (pure (res).entries); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String (String × Bool))); __k_fl_0.foldlM (fun acc r => (do let __k_if_2 ← (KayoLift.kLift (__kayo_fn_list_contains_str hidden (r).fst)); if __k_if_2 then (pure acc) else (pure (KayoMap.insert acc (r).fst (((r).snd).fst, true))))) __k_fi_1)
def __kayo_fn_mark_var_consumed (x : String) (res : (KayoMap String (String × Bool))) : (Except String (KayoMap String (String × Bool))) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get res x); (match __k_scrut_0 with | (Option.some (k, already)) => (if already then (pure (Except.error "linear-already-consumed")) else (pure (Except.ok (KayoMap.insert res x (k, true))))) | Option.none => (pure (Except.ok res)))) : Id (Except String (KayoMap String (String × Bool))))
def __kayo_fn_move_kind (before : (KayoMap String (String × Bool))) (after : (KayoMap String (String × Bool))) : String :=
  Id.run ((do let __k_fl_0 ← (pure (before).entries); let __k_fi_1 ← (pure "copy"); __k_fl_0.foldlM (fun acc entry => (match entry with | (n, (k, false)) => (if ((KayoMap.get after n) == (Option.some (k, true))) then (pure (__kayo_fn_combine_resource_kind acc k)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id String)
@[expose] section
inductive kayo_consume_armsIn where
  | call_consume_arms (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool))))
  | call_consume_block (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv)
  | call_consume_call (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv)
  | call_consume_call_args (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv)
  | call_consume_callback (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv)
  | call_consume_expr (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv)
  | call_consume_exprs (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv)
  | call_consume_stmts (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv)
inductive kayo_consume_armsOut where
  | ret_consume_arms : (Except String (KayoMap String (String × Bool))) → kayo_consume_armsOut
  | ret_consume_block : (Except String (KayoMap String (String × Bool))) → kayo_consume_armsOut
  | ret_consume_call : (Except String (KayoMap String (String × Bool))) → kayo_consume_armsOut
  | ret_consume_call_args : (Except String (KayoMap String (String × Bool))) → kayo_consume_armsOut
  | ret_consume_callback : (Except String (KayoMap String (String × Bool))) → kayo_consume_armsOut
  | ret_consume_expr : (Except String (KayoMap String (String × Bool))) → kayo_consume_armsOut
  | ret_consume_exprs : (Except String (KayoMap String (String × Bool))) → kayo_consume_armsOut
  | ret_consume_stmts : (Except String (KayoMap String (String × Bool))) → kayo_consume_armsOut
abbrev __kayo_req_consume_arms {ε : Type} (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) : KayoBody kayo_consume_armsIn kayo_consume_armsOut ε (Except String (KayoMap String (String × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_consume_arms arms x t moved res env done)) fun
    | .ret_consume_arms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_consume_block {ε : Type} (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut ε (Except String (KayoMap String (String × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_consume_block b res env)) fun
    | .ret_consume_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_consume_call {ε : Type} (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut ε (Except String (KayoMap String (String × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_consume_call n op args res env)) fun
    | .ret_consume_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_consume_call_args {ε : Type} (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut ε (Except String (KayoMap String (String × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_consume_call_args n op args res env)) fun
    | .ret_consume_call_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_consume_callback {ε : Type} (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut ε (Except String (KayoMap String (String × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_consume_callback ps ts body res env)) fun
    | .ret_consume_callback v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_consume_expr {ε : Type} (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut ε (Except String (KayoMap String (String × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_consume_expr e res env)) fun
    | .ret_consume_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_consume_exprs {ε : Type} (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut ε (Except String (KayoMap String (String × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_consume_exprs es res env)) fun
    | .ret_consume_exprs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_consume_stmts {ε : Type} (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut ε (Except String (KayoMap String (String × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_consume_stmts b res env)) fun
    | .ret_consume_stmts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_consume_arms (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) : KayoBody kayo_consume_armsIn kayo_consume_armsOut Empty (Except String (KayoMap String (String × Bool))) :=
  KayoBody.finish ((match arms with | [] => (do let __k_arg_0 ← (match done with | (Option.some r) => (pure r) | Option.none => (pure res)); pure (Except.ok __k_arg_0)) | ((KMatchArm.Arm p wh rhs) :: rest) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_matched_type (env).typing p t)); (let u := __k_lv_1; (do let __k_lv_5 ← (do let __k_tr_2 ← (do let __k_arg_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_subject_env (env).typing x u)); pure (__kayo_fn_typed_in __k_arg_3 env)); KayoBody.lift (__kayo_fn_bind_resources p u __k_arg_4 res moved)); KayoBody.err __k_tr_2); (let __k_p1_16 := (__k_lv_5).1; let __k_p2_17 := (__k_lv_5).2; (let bound := __k_p1_16; (let scope := __k_p2_17; (do let __k_lv_8 ← (match wh with | (Option.some b) => (do let __k_arg_7 ← (do let __k_tr_6 ← (KayoLift.kLift (__kayo_fn_verify_where (scope).typing b Option.none)); KayoBody.err __k_tr_6); pure (__kayo_fn_typed_in __k_arg_7 env)) | Option.none => (pure scope)); (let inner := __k_lv_8; (do let __k_lv_10 ← (do let __k_tr_9 ← ((__kayo_req_consume_expr rhs bound inner)); KayoBody.err __k_tr_9); (let after := __k_lv_10; (do let __k_lv_12 ← (do let __k_tr_11 ← (KayoLift.kLift (__kayo_fn_verify_scope_consumed (after).entries res)); KayoBody.err __k_tr_11); (do let __k_lv_14 ← (match done with | (Option.some prev) => (do let __k_tr_13 ← (KayoLift.kLift (__kayo_fn_merge_branch_resources (res).entries prev after)); KayoBody.err __k_tr_13) | Option.none => (pure after)); (let merged := __k_lv_14; (do let __k_arg_15 ← (KayoLift.kLift (__kayo_fn_after_arm (env).typing p (wh != Option.none) t)); (__kayo_req_consume_arms rest x __k_arg_15 moved res env (Option.some merged))))))))))))))))) : KayoBody kayo_consume_armsIn kayo_consume_armsOut String (Except String (KayoMap String (String × Bool)))) Except.error
def __kayo_body_consume_block (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut Empty (Except String (KayoMap String (String × Bool))) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_consume_stmts b res env)); KayoBody.err __k_tr_0); (let «end» := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoLift.kLift (__kayo_fn_verify_scope_consumed («end»).entries res)); KayoBody.err __k_tr_2); (pure (Except.ok «end»))))) : KayoBody kayo_consume_armsIn kayo_consume_armsOut String (Except String (KayoMap String (String × Bool)))) Except.error
def __kayo_body_consume_call (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut Empty (Except String (KayoMap String (String × Bool))) :=
  KayoBody.finish ((do let __k_if_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_builtin_drops_linear n op args env)); KayoBody.err __k_tr_0); if __k_if_1 then (pure (Except.error "linear-cannot-discard")) else (let __k_scrut_2 := ((__kayo_fn_builtin_borrows_receiver n op), args); (match __k_scrut_2 with | (true, ((KExpr.Var x) :: rest)) => (let __k_scrut_3 := (KayoMap.get res x); (match __k_scrut_3 with | (Option.some (_, true)) => (pure (Except.error "linear-already-consumed")) | _ => ((__kayo_req_consume_call_args n op rest res env)))) | _ => ((__kayo_req_consume_call_args n op args res env))))) : KayoBody kayo_consume_armsIn kayo_consume_armsOut String (Except String (KayoMap String (String × Bool)))) Except.error
def __kayo_body_consume_call_args (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut Empty (Except String (KayoMap String (String × Bool))) :=
  KayoBody.finish ((do let __k_fl_0 ← (pure args); let __k_fi_1 ← (pure (Except.ok res)); __k_fl_0.foldlM (fun prev arg => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (let after := __k_lv_3; (match arg with | (KExpr.Inst ts (KExpr.Lambda ps body)) => (do let __k_if_5 ← (if (__kayo_fn_builtin_lends_elements n op) then (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_zip_types (__kayo_fn_pat_list_vec ps) ts)); KayoBody.lift (__kayo_fn_lent_binding_moved __k_arg_4 body env)) else pure false); if __k_if_5 then (pure (Except.error "linear-already-consumed")) else ((__kayo_req_consume_expr arg after env))) | _ => ((__kayo_req_consume_expr arg after env)))))) __k_fi_1) : KayoBody kayo_consume_armsIn kayo_consume_armsOut String (Except String (KayoMap String (String × Bool)))) Except.error
def __kayo_body_consume_callback (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut Empty (Except String (KayoMap String (String × Bool))) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_last_type ts)); (match __k_scrut_0 with | (Option.some split) => (pure split) | Option.none => (pure (([] : List KType), KType.Unit)))); (let __k_p1_20 := (__k_lv_1).1; let __k_p2_21 := (__k_lv_1).2; (let params := __k_p1_20; (let ret := __k_p2_21; (do let __k_lv_4 ← (do let __k_arg_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_check_patterns ps env)); KayoBody.err __k_tr_2); KayoLift.kLift (__kayo_fn_moved_out res __k_arg_3)); (let outer := __k_lv_4; (let start := (outer, (__kayo_fn_typed_in (__kayo_fn_callback_env (env).typing ret) env)); (do let __k_lv_13 ← (do let __k_tr_6 ← (do let __k_fl_7 ← (KayoLift.kLift (__kayo_fn_zip_types ps params)); let __k_fi_8 ← (pure (Except.ok start)); __k_fl_7.foldlM (fun prev p => (do let __k_lv_10 ← (do let __k_tr_9 ← (pure prev); KayoBody.err __k_tr_9); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let r := __k_p1_11; (let inner := __k_p2_12; (KayoBody.lift (__kayo_fn_bind_resources (p).fst (p).snd inner r "copy"))))))) __k_fi_8); KayoBody.err __k_tr_6); (let __k_p1_18 := (__k_lv_13).1; let __k_p2_19 := (__k_lv_13).2; (let resources := __k_p1_18; (let scope := __k_p2_19; (do let __k_lv_15 ← (do let __k_tr_14 ← ((__kayo_req_consume_expr body resources scope)); KayoBody.err __k_tr_14); (let «end» := __k_lv_15; (do let __k_lv_17 ← (do let __k_tr_16 ← (KayoLift.kLift (__kayo_fn_verify_scope_consumed («end»).entries outer)); KayoBody.err __k_tr_16); (pure (Except.ok res)))))))))))))))) : KayoBody kayo_consume_armsIn kayo_consume_armsOut String (Except String (KayoMap String (String × Bool)))) Except.error
def __kayo_body_consume_expr (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut Empty (Except String (KayoMap String (String × Bool))) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_field_borrow e env)); KayoBody.err __k_tr_0); (match e with | (KExpr.Var x) => (pure (__kayo_fn_mark_var_consumed x res)) | (KExpr.Inst ts (KExpr.Lambda ps body)) => ((__kayo_req_consume_callback (__kayo_fn_pat_list_vec ps) ts body res env)) | (KExpr.Inst _ x) => ((__kayo_req_consume_expr x res env)) | (KExpr.Field (KExpr.Var x) _) => (let __k_scrut_2 := (KayoMap.get res x); (match __k_scrut_2 with | (Option.some (_, true)) => (pure (Except.error "linear-already-consumed")) | _ => (pure (Except.ok res)))) | (KExpr.Block b) => ((__kayo_req_consume_block b res env)) | (KExpr.Let p ann val body) => ((__kayo_req_consume_block (KBlock.StmtSeq (KStmt.Let p ann val) (KBlock.Tail body)) res env)) | (KExpr.QualCall n op args) => ((__kayo_req_consume_call n op args res env)) | (KExpr.Call f args) => (do let __k_scrut_6 ← (do let __k_fl_3 ← (pure ["List", "Option", "Result"]); let __k_fi_4 ← (pure ([] : List String)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let n := __fold_el_1; (if (kayoStrStartsWith f (KayoConcat.kConcat n "::")) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_4); (match __k_scrut_6 with | (n :: _) => (do let __k_arg_8 ← (do let __k_a_7 ← (KayoLift.kLift (KayoInt.kAdd (UInt64.ofNat (n).utf8ByteSize) (2 : UInt64))); pure (kayoStrSlice f __k_a_7 (UInt64.ofNat (f).utf8ByteSize))); (__kayo_req_consume_call n __k_arg_8 args res env)) | [] => ((__kayo_req_consume_exprs args res env)))) | (KExpr.Forall x xs body) | (KExpr.Exists x xs body) => (do let __k_arg_11 ← (do let __k_el_10 ← (do let __k_tr_9 ← (KayoLift.kLift (__kayo_fn_domain_type (env).typing xs)); KayoBody.err __k_tr_9); pure [__k_el_10, KType.Bool]); (__kayo_req_consume_callback [(KPat.Var x)] __k_arg_11 body res env)) | (KExpr.Handle a arms) => (do let __k_lv_15 ← (do let __k_tr_12 ← (do let __k_arg_14 ← (do let __k_tr_13 ← (KayoLift.kLift (__kayo_fn_checked_type a env)); KayoBody.err __k_tr_13); pure (__kayo_fn_handled_machine __k_arg_14)); KayoBody.err __k_tr_12); (let m := __k_lv_15; (do let __k_lv_17 ← (do let __k_tr_16 ← ((__kayo_req_consume_expr a res env)); KayoBody.err __k_tr_16); (let after := __k_lv_17; (do let __k_fl_18 ← (pure arms); let __k_fi_19 ← (pure (Except.ok after)); __k_fl_18.foldlM (fun prev arm => (do let __k_lv_20 ← (pure arm); (match __k_lv_20 with | KHandleArm.Arm __k_cv_26 __k_cv_27 => (let p := __k_cv_26; (let rhs := __k_cv_27; (do let __k_lv_23 ← (do let __k_arg_22 ← (do let __k_tr_21 ← (KayoLift.kLift (__kayo_fn_state_pat_binds (env).typing p m (KayoMap.empty : KayoMap String KType))); KayoBody.err __k_tr_21); KayoLift.kLift (__kayo_fn_bind_vars (env).typing __k_arg_22)); (let scope := __k_lv_23; (do let __k_arg_25 ← (do let __k_tr_24 ← (pure prev); KayoBody.err __k_tr_24); (__kayo_req_consume_callback ([] : List KPat) ([] : List KType) rhs __k_arg_25 (__kayo_fn_typed_in scope env)))))))))) __k_fi_19))))) | (KExpr.HandleEffect a bindings) => (do let __k_arg_32 ← (do let __k_b_31 ← (do let __k_fl_28 ← (KayoLift.kLift (__kayo_fn_effect_binds_vec bindings)); let __k_fi_29 ← (pure ([] : List KExpr)); __k_fl_28.foldlM (fun __fold_acc_2 __fold_el_3 => (let b := __fold_el_3; (pure (__fold_acc_2 ++ [(KExpr.Var (b).snd)])))) __k_fi_29); pure (KayoConcat.kConcat [a] __k_b_31)); (__kayo_req_consume_exprs __k_arg_32 res env)) | (KExpr.MachineInit _ fs) | (KExpr.MachineRun _ fs) | (KExpr.StructLit _ fs) | (KExpr.QualStruct _ _ fs) => (do let __k_arg_37 ← (do let __k_fl_33 ← (pure fs); let __k_fi_34 ← (pure ([] : List KExpr)); __k_fl_33.foldlM (fun __fold_acc_4 __fold_el_5 => (let f := __fold_el_5; (do let __k_e_36 ← (match f with | (KFieldInit.Shorthand n) => (pure (KExpr.Var n)) | (KFieldInit.Init _ x) | (KFieldInit.Spread x) => (pure x)); pure (__fold_acc_4 ++ [__k_e_36])))) __k_fi_34); (__kayo_req_consume_exprs __k_arg_37 res env)) | (KExpr.If (KCondExpr.Wrap c) t el) => (do let __k_lv_39 ← (do let __k_tr_38 ← ((__kayo_req_consume_expr c res env)); KayoBody.err __k_tr_38); (let r := __k_lv_39; (do let __k_lv_43 ← (do let __k_tr_40 ← (do let __k_arg_42 ← (do let __k_arg_41 ← (KayoLift.kLift (__kayo_fn_where_true (env).typing c)); pure (__kayo_fn_typed_in __k_arg_41 env)); (__kayo_req_consume_block t r __k_arg_42)); KayoBody.err __k_tr_40); (let yes := __k_lv_43; (do let __k_lv_47 ← (match el with | (Option.some x) => (do let __k_tr_44 ← (do let __k_arg_46 ← (do let __k_arg_45 ← (KayoLift.kLift (__kayo_fn_where_false (env).typing c)); pure (__kayo_fn_typed_in __k_arg_45 env)); (__kayo_req_consume_expr x r __k_arg_46)); KayoBody.err __k_tr_44) | Option.none => (pure r)); (let no := __k_lv_47; (KayoLift.kLift (__kayo_fn_merge_branch_resources (r).entries yes no)))))))) | (KExpr.Match (KCondExpr.Wrap x) arms) => (do let __k_lv_49 ← (do let __k_tr_48 ← (KayoLift.kLift (__kayo_fn_checked_type x env)); KayoBody.err __k_tr_48); (let t := __k_lv_49; (do let __k_lv_51 ← (do let __k_tr_50 ← ((__kayo_req_consume_expr x res env)); KayoBody.err __k_tr_50); (let r := __k_lv_51; ((__kayo_req_consume_arms arms (__kayo_fn_subject_name x) t (__kayo_fn_move_kind res r) r env Option.none)))))) | (KExpr.And a b) => (do let __k_arg_53 ← (do let __k_tr_52 ← ((__kayo_req_consume_expr a res env)); KayoBody.err __k_tr_52); let __k_arg_55 ← (do let __k_arg_54 ← (KayoLift.kLift (__kayo_fn_where_true (env).typing a)); pure (__kayo_fn_typed_in __k_arg_54 env)); (__kayo_req_consume_expr b __k_arg_53 __k_arg_55)) | (KExpr.Or a b) => (do let __k_arg_57 ← (do let __k_tr_56 ← ((__kayo_req_consume_expr a res env)); KayoBody.err __k_tr_56); let __k_arg_59 ← (do let __k_arg_58 ← (KayoLift.kLift (__kayo_fn_where_false (env).typing a)); pure (__kayo_fn_typed_in __k_arg_58 env)); (__kayo_req_consume_expr b __k_arg_57 __k_arg_59)) | _ => (do let __k_arg_60 ← (KayoBody.lift (__kayo_fn_parts e)); (__kayo_req_consume_exprs __k_arg_60 res env)))) : KayoBody kayo_consume_armsIn kayo_consume_armsOut String (Except String (KayoMap String (String × Bool)))) Except.error
def __kayo_body_consume_exprs (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut Empty (Except String (KayoMap String (String × Bool))) :=
  KayoBody.finish ((do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure (Except.ok res)); __k_fl_0.foldlM (fun prev e => (do let __k_arg_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (__kayo_req_consume_expr e __k_arg_3 env))) __k_fi_1) : KayoBody kayo_consume_armsIn kayo_consume_armsOut String (Except String (KayoMap String (String × Bool)))) Except.error
def __kayo_body_consume_stmts (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : KayoBody kayo_consume_armsIn kayo_consume_armsOut Empty (Except String (KayoMap String (String × Bool))) :=
  KayoBody.finish ((match b with | (KBlock.Empty ) => (pure (Except.ok res)) | (KBlock.Tail e) => ((__kayo_req_consume_expr e res env)) | (KBlock.StmtSeq (KStmt.Let p ann val) rest) => (do let __k_lv_2 ← (do let __k_arg_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_verify_expr (env).typing val ann)); KayoBody.err __k_tr_0); pure (__kayo_fn_annotated ann __k_arg_1)); (let t := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_consume_expr val res env)); KayoBody.err __k_tr_3); (let r := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_bind_resources p t env r (__kayo_fn_move_kind res r))); KayoBody.err __k_tr_5); (let __k_p1_11 := (__k_lv_6).1; let __k_p2_12 := (__k_lv_6).2; (let bound := __k_p1_11; (let scope := __k_p2_12; (do let __k_if_10 ← (do let __k_fl_7 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_check_pattern p env)); KayoBody.err __k_tr_9); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun found n => (if found then pure true else (pure (KayoMap.contains res n)))) __k_fi_8); if __k_if_10 then (pure (Except.error "linear-shadowing")) else ((__kayo_req_consume_stmts rest bound scope))))))))))) | (KBlock.StmtSeq (KStmt.Discard (KExpr.Var x)) rest) => (let __k_scrut_13 := (KayoMap.get res x); (match __k_scrut_13 with | (Option.some ("linear", _)) => (pure (Except.error "linear-cannot-discard")) | _ => (do let __k_arg_15 ← (do let __k_tr_14 ← (pure (__kayo_fn_mark_var_consumed x res)); KayoBody.err __k_tr_14); (__kayo_req_consume_stmts rest __k_arg_15 env)))) | (KBlock.StmtSeq (KStmt.Requires e) rest) => (do let __k_arg_17 ← (do let __k_tr_16 ← ((__kayo_req_consume_expr e res env)); KayoBody.err __k_tr_16); let __k_arg_19 ← (do let __k_arg_18 ← (KayoLift.kLift (__kayo_fn_where_true (env).typing e)); pure (__kayo_fn_typed_in __k_arg_18 env)); (__kayo_req_consume_stmts rest __k_arg_17 __k_arg_19)) | (KBlock.ExprSeq e rest) | (KBlock.StmtSeq (KStmt.Discard e) rest) | (KBlock.StmtSeq (KStmt.Emit e) rest) | (KBlock.StmtSeq (KStmt.Expr e) rest) => (do let __k_arg_21 ← (do let __k_tr_20 ← ((__kayo_req_consume_expr e res env)); KayoBody.err __k_tr_20); (__kayo_req_consume_stmts rest __k_arg_21 env))) : KayoBody kayo_consume_armsIn kayo_consume_armsOut String (Except String (KayoMap String (String × Bool)))) Except.error
def kayo_consume_arms_body : kayo_consume_armsIn → KayoBody kayo_consume_armsIn kayo_consume_armsOut Empty kayo_consume_armsOut
  | .call_consume_arms arms x t moved res env done => do let v ← __kayo_body_consume_arms arms x t moved res env done; pure (.ret_consume_arms v)
  | .call_consume_block b res env => do let v ← __kayo_body_consume_block b res env; pure (.ret_consume_block v)
  | .call_consume_call n op args res env => do let v ← __kayo_body_consume_call n op args res env; pure (.ret_consume_call v)
  | .call_consume_call_args n op args res env => do let v ← __kayo_body_consume_call_args n op args res env; pure (.ret_consume_call_args v)
  | .call_consume_callback ps ts body res env => do let v ← __kayo_body_consume_callback ps ts body res env; pure (.ret_consume_callback v)
  | .call_consume_expr e res env => do let v ← __kayo_body_consume_expr e res env; pure (.ret_consume_expr v)
  | .call_consume_exprs es res env => do let v ← __kayo_body_consume_exprs es res env; pure (.ret_consume_exprs v)
  | .call_consume_stmts b res env => do let v ← __kayo_body_consume_stmts b res env; pure (.ret_consume_stmts v)
def kayo_consume_arms_step (r : kayo_consume_armsIn → Outcome kayo_consume_armsOut) (s : kayo_consume_armsIn) := (kayo_consume_arms_body s).run r
theorem kayo_consume_arms_fuel_mono : FuelMono (runFuel kayo_consume_arms_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_consume_arms_body)
theorem kayo_consume_arms_step_eq (__r : kayo_consume_armsIn → Outcome kayo_consume_armsOut) (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) :
    kayo_consume_arms_step __r (.call_consume_arms arms x t moved res env done) =
      KayoProg.run (do let v ← __kayo_body_consume_arms arms x t moved res env done; pure (.ret_consume_arms v)) __r := rfl
abbrev kayo_consume_blockIn := kayo_consume_armsIn
abbrev kayo_consume_blockOut := kayo_consume_armsOut
abbrev kayo_consume_block_step := kayo_consume_arms_step
theorem kayo_consume_block_fuel_mono : FuelMono (runFuel kayo_consume_block_step) := kayo_consume_arms_fuel_mono
theorem kayo_consume_block_step_eq (__r : kayo_consume_armsIn → Outcome kayo_consume_armsOut) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    kayo_consume_block_step __r (.call_consume_block b res env) =
      KayoProg.run (do let v ← __kayo_body_consume_block b res env; pure (.ret_consume_block v)) __r := rfl
abbrev kayo_consume_callIn := kayo_consume_armsIn
abbrev kayo_consume_callOut := kayo_consume_armsOut
abbrev kayo_consume_call_step := kayo_consume_arms_step
theorem kayo_consume_call_fuel_mono : FuelMono (runFuel kayo_consume_call_step) := kayo_consume_arms_fuel_mono
theorem kayo_consume_call_step_eq (__r : kayo_consume_armsIn → Outcome kayo_consume_armsOut) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    kayo_consume_call_step __r (.call_consume_call n op args res env) =
      KayoProg.run (do let v ← __kayo_body_consume_call n op args res env; pure (.ret_consume_call v)) __r := rfl
abbrev kayo_consume_call_argsIn := kayo_consume_armsIn
abbrev kayo_consume_call_argsOut := kayo_consume_armsOut
abbrev kayo_consume_call_args_step := kayo_consume_arms_step
theorem kayo_consume_call_args_fuel_mono : FuelMono (runFuel kayo_consume_call_args_step) := kayo_consume_arms_fuel_mono
theorem kayo_consume_call_args_step_eq (__r : kayo_consume_armsIn → Outcome kayo_consume_armsOut) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    kayo_consume_call_args_step __r (.call_consume_call_args n op args res env) =
      KayoProg.run (do let v ← __kayo_body_consume_call_args n op args res env; pure (.ret_consume_call_args v)) __r := rfl
abbrev kayo_consume_callbackIn := kayo_consume_armsIn
abbrev kayo_consume_callbackOut := kayo_consume_armsOut
abbrev kayo_consume_callback_step := kayo_consume_arms_step
theorem kayo_consume_callback_fuel_mono : FuelMono (runFuel kayo_consume_callback_step) := kayo_consume_arms_fuel_mono
theorem kayo_consume_callback_step_eq (__r : kayo_consume_armsIn → Outcome kayo_consume_armsOut) (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    kayo_consume_callback_step __r (.call_consume_callback ps ts body res env) =
      KayoProg.run (do let v ← __kayo_body_consume_callback ps ts body res env; pure (.ret_consume_callback v)) __r := rfl
abbrev kayo_consume_exprIn := kayo_consume_armsIn
abbrev kayo_consume_exprOut := kayo_consume_armsOut
abbrev kayo_consume_expr_step := kayo_consume_arms_step
theorem kayo_consume_expr_fuel_mono : FuelMono (runFuel kayo_consume_expr_step) := kayo_consume_arms_fuel_mono
theorem kayo_consume_expr_step_eq (__r : kayo_consume_armsIn → Outcome kayo_consume_armsOut) (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    kayo_consume_expr_step __r (.call_consume_expr e res env) =
      KayoProg.run (do let v ← __kayo_body_consume_expr e res env; pure (.ret_consume_expr v)) __r := rfl
abbrev kayo_consume_exprsIn := kayo_consume_armsIn
abbrev kayo_consume_exprsOut := kayo_consume_armsOut
abbrev kayo_consume_exprs_step := kayo_consume_arms_step
theorem kayo_consume_exprs_fuel_mono : FuelMono (runFuel kayo_consume_exprs_step) := kayo_consume_arms_fuel_mono
theorem kayo_consume_exprs_step_eq (__r : kayo_consume_armsIn → Outcome kayo_consume_armsOut) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    kayo_consume_exprs_step __r (.call_consume_exprs es res env) =
      KayoProg.run (do let v ← __kayo_body_consume_exprs es res env; pure (.ret_consume_exprs v)) __r := rfl
abbrev kayo_consume_stmtsIn := kayo_consume_armsIn
abbrev kayo_consume_stmtsOut := kayo_consume_armsOut
abbrev kayo_consume_stmts_step := kayo_consume_arms_step
theorem kayo_consume_stmts_fuel_mono : FuelMono (runFuel kayo_consume_stmts_step) := kayo_consume_arms_fuel_mono
theorem kayo_consume_stmts_step_eq (__r : kayo_consume_armsIn → Outcome kayo_consume_armsOut) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    kayo_consume_stmts_step __r (.call_consume_stmts b res env) =
      KayoProg.run (do let v ← __kayo_body_consume_stmts b res env; pure (.ret_consume_stmts v)) __r := rfl
def __kayo_fn_consume_arms_fuel (fuel : Nat) (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) : Outcome (Except String (KayoMap String (String × Bool))) := do
  match ← runFuel kayo_consume_arms_step fuel (.call_consume_arms arms x t moved res env done) with
  | .ret_consume_arms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_consume_arms := @__kayo_fn_consume_arms_fuel
def __kayo_fn_consume_arms (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) : Outcome (Except String (KayoMap String (String × Bool))) := __kayo_fn_consume_arms_fuel defaultFuel arms x t moved res env done
def __kayo_fn_consume_block_fuel (fuel : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := do
  match ← runFuel kayo_consume_arms_step fuel (.call_consume_block b res env) with
  | .ret_consume_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_consume_block := @__kayo_fn_consume_block_fuel
def __kayo_fn_consume_block (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := __kayo_fn_consume_block_fuel defaultFuel b res env
def __kayo_fn_consume_call_fuel (fuel : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := do
  match ← runFuel kayo_consume_arms_step fuel (.call_consume_call n op args res env) with
  | .ret_consume_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_consume_call := @__kayo_fn_consume_call_fuel
def __kayo_fn_consume_call (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := __kayo_fn_consume_call_fuel defaultFuel n op args res env
def __kayo_fn_consume_call_args_fuel (fuel : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := do
  match ← runFuel kayo_consume_arms_step fuel (.call_consume_call_args n op args res env) with
  | .ret_consume_call_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_consume_call_args := @__kayo_fn_consume_call_args_fuel
def __kayo_fn_consume_call_args (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := __kayo_fn_consume_call_args_fuel defaultFuel n op args res env
def __kayo_fn_consume_callback_fuel (fuel : Nat) (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := do
  match ← runFuel kayo_consume_arms_step fuel (.call_consume_callback ps ts body res env) with
  | .ret_consume_callback v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_consume_callback := @__kayo_fn_consume_callback_fuel
def __kayo_fn_consume_callback (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := __kayo_fn_consume_callback_fuel defaultFuel ps ts body res env
def __kayo_fn_consume_expr_fuel (fuel : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := do
  match ← runFuel kayo_consume_arms_step fuel (.call_consume_expr e res env) with
  | .ret_consume_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_consume_expr := @__kayo_fn_consume_expr_fuel
def __kayo_fn_consume_expr (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := __kayo_fn_consume_expr_fuel defaultFuel e res env
def __kayo_fn_consume_exprs_fuel (fuel : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := do
  match ← runFuel kayo_consume_arms_step fuel (.call_consume_exprs es res env) with
  | .ret_consume_exprs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_consume_exprs := @__kayo_fn_consume_exprs_fuel
def __kayo_fn_consume_exprs (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := __kayo_fn_consume_exprs_fuel defaultFuel es res env
def __kayo_fn_consume_stmts_fuel (fuel : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := do
  match ← runFuel kayo_consume_arms_step fuel (.call_consume_stmts b res env) with
  | .ret_consume_stmts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_consume_stmts := @__kayo_fn_consume_stmts_fuel
def __kayo_fn_consume_stmts (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) : Outcome (Except String (KayoMap String (String × Bool))) := __kayo_fn_consume_stmts_fuel defaultFuel b res env
end
def __kayo_fn_param_resources (ps : (List KParam)) (env : CheckEnv) : Outcome (KayoMap String (String × Bool)) :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String (String × Bool))); __k_fl_0.foldlM (fun acc p => (do let __k_lv_2 ← (pure p); (match __k_lv_2 with | KParam.Param __k_cv_4 __k_cv_5 => (let n := __k_cv_4; (let t := __k_cv_5; (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_type_resource_kind t (env).typing)); (match __k_scrut_3 with | "copy" => (pure acc) | kind => (pure (KayoMap.insert acc n (kind, false)))))))))) __k_fi_1) : KayoBody Unit Unit Empty (KayoMap String (String × Bool))).run (fun _ => .timeout)
def __kayo_fn_check_body_resources (ps : (List KParam)) (body : KBlock) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_4 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_param_resources ps env)); let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_bind_vars (env).typing (__kayo_fn_param_binds ps))); pure (__kayo_fn_typed_in __k_arg_2 env)); KayoBody.lift (__kayo_fn_consume_block body __k_arg_1 __k_arg_3)); KayoBody.err __k_tr_0); (let «end» := __k_lv_4; (KayoLift.kLift (__kayo_fn_verify_scope_consumed («end»).entries (KayoMap.empty : KayoMap String (String × Bool)))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_has_dup_str (xs : (List String)) (seen : (KayoSet String)) : KayoRes Bool :=
  (match xs with | [] => (pure false) | (x :: rest) => (if (KayoSet.contains seen x) then (pure true) else (KayoLift.kLift (__kayo_fn_has_dup_str rest (KayoSet.insert seen x)))))
def __kayo_fn_v2_machine_parts (md : KMachineDecl) : KayoRes ((Option KType) × (List KMachineItem)) :=
  (match md with | (KMachineDecl.Machine _ _ _ e mitems) | (KMachineDecl.Typed _ _ _ _ e mitems) => (pure (e, mitems)))
def __kayo_fn_item_param_lists (item : KTopItem) : KayoRes (List (List KParam)) :=
  (match item with | (KTopItem.Fn (KFnDecl.Fn _ _ _ ps _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentFn _ _ _ ps _ _ _)) | (KTopItem.Fn (KFnDecl.PartialFn _ _ _ ps _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ _ _ ps _ _ _)) => (pure [ps]) | (KTopItem.Query _ ps _ _) | (KTopItem.Relation _ _ ps) => (pure [ps]) | (KTopItem.Machine md) => (do let __k_fl_0 ← (do let __k_fb_2 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); pure (__k_fb_2).snd); let __k_fi_1 ← (pure ([] : List (List KParam))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let mi := __fold_el_1; (do let __k_scrut_5 ← (match mi with | (KMachineItem.Rule (KRuleDecl.Rule _ ps _ _ _)) | (KMachineItem.Rule (KRuleDecl.Pure _ ps _ _)) => (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_rule_params_vec ps)); pure (Option.some __k_arg_4)) | _ => (pure Option.none)); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) | (KTopItem.Effect _ _ hs) => (do let __k_fl_6 ← (pure hs); let __k_fi_7 ← (pure ([] : List (List KParam))); __k_fl_6.foldlM (fun __fold_acc_3 __fold_el_4 => (let h := __fold_el_4; (do let __k_scrut_9 ← (match h with | (KHookItem.FnSig _ _ ps _) => (pure (Option.some ps)) | _ => (pure Option.none)); (match __k_scrut_9 with | (Option.some __fm_val_5) => (pure (__fold_acc_3 ++ [__fm_val_5])) | Option.none => (pure __fold_acc_3))))) __k_fi_7) | (KTopItem.Abi _ _ xs) => (do let __k_fl_10 ← (pure xs); let __k_fi_11 ← (pure ([] : List (List KParam))); __k_fl_10.foldlM (fun __fold_acc_6 __fold_el_7 => (let x := __fold_el_7; (do let __k_scrut_13 ← (match x with | (KAbiItem.FnSig _ ps _) | (KAbiItem.RuleSig _ ps _) => (pure (Option.some ps)) | _ => (pure Option.none)); (match __k_scrut_13 with | (Option.some __fm_val_8) => (pure (__fold_acc_6 ++ [__fm_val_8])) | Option.none => (pure __fold_acc_6))))) __k_fi_11) | (KTopItem.Grammar _ _ _ ds) => (do let __k_fl_14 ← (pure ds); let __k_fi_15 ← (pure ([] : List (List KParam))); __k_fl_14.foldlM (fun __fold_acc_9 __fold_el_10 => (let d := __fold_el_10; (do let __k_scrut_17 ← (match d with | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.ParamNonTermBlock ps _ _)) => (pure (Option.some ps)) | _ => (pure Option.none)); (match __k_scrut_17 with | (Option.some __fm_val_11) => (pure (__fold_acc_9 ++ [__fm_val_11])) | Option.none => (pure __fold_acc_9))))) __k_fi_15) | _ => (pure ([] : List (List KParam))))
def __kayo_fn_rule_param_rebound (r : KRuleDecl) : Outcome Bool :=
  ((match r with | (KRuleDecl.Pure _ _ _ _) => (pure false) | (KRuleDecl.Rule _ ops _ body _) => (do let __k_lv_1 ← (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_rule_body_trans body)); (match __k_scrut_0 with | (Option.some («from», _)) => (KayoBody.lift (__kayo_fn_bind_state_pat_names_set «from» (KayoSet.empty : KayoSet String))) | Option.none => (pure (KayoSet.empty : KayoSet String)))); (let state := __k_lv_1; (do let __k_lv_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_rule_body_diffs body)); KayoBody.lift (__kayo_fn_bind_diffs_names_set __k_arg_2 state)); (let binders := __k_lv_3; (do let __k_fl_4 ← (KayoLift.kLift (__kayo_fn_rule_params_vec ops)); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun found p => (if found then pure true else (match p with | (KParam.Param n _) => (pure (KayoSet.contains binders n))))) __k_fi_5)))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_item_rule_param_rebound (item : KTopItem) : Outcome Bool :=
  ((match item with | (KTopItem.Machine md) => (do let __k_fl_0 ← (do let __k_fb_2 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); pure (__k_fb_2).snd); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found mi => (if found then pure true else (match mi with | (KMachineItem.Rule r) => (KayoBody.lift (__kayo_fn_rule_param_rebound r)) | _ => (pure false)))) __k_fi_1) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_law_binders (l : KLawDecl) : KayoRes (List String) :=
  (match l with | (KLawDecl.Law _ body) | (KLawDecl.LawUsing _ body _) | (KLawDecl.Premise _ body _) => (match body with | (KLawBody.Expr _) => (pure ([] : List String)) | (KLawBody.ForallVals ps _) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_3 ← (match p with | (KParam.Param n _) => (pure n)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) | (KLawBody.ForallSlice es _ _ _) | (KLawBody.ForallSliceInst es _ _ _ _) => (do let __k_fl_4 ← (pure (__kayo_fn_list_pat_elem_list_vec es)); let __k_fi_5 ← (pure ([] : List String)); __k_fl_4.foldlM (fun __fold_acc_2 __fold_el_3 => (let e := __fold_el_3; (do let __k_scrut_7 ← (match e with | (KListPatElem.Elem (KPat.Var n)) | (KListPatElem.RestBind n) => (pure (Option.some n)) | _ => (pure Option.none)); (match __k_scrut_7 with | (Option.some __fm_val_4) => (pure (__fold_acc_2 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_2))))) __k_fi_5)))
def __kayo_fn_param_names_dup (ps : (List KParam)) : KayoRes Bool :=
  (do let __k_arg_4 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_3 ← (match p with | (KParam.Param n _) => (pure n)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); KayoLift.kLift (__kayo_fn_has_dup_str __k_arg_4 (KayoSet.empty : KayoSet String)))
def __kayo_fn_v2_all_laws (items : (List KTopItem)) : (List KLawDecl) :=
  Id.run ((do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ([] : List KLawDecl)); __k_fl_0.foldlM (fun acc it => (match it with | (KTopItem.Law l) => (pure (acc ++ [l])) | (KTopItem.LawGroup _ _ ls) => (pure (acc ++ ls)) | (KTopItem.Abi _ _ its) => (do let __k_b_6 ← (do let __k_fl_2 ← (pure its); let __k_fi_3 ← (pure ([] : List KLawDecl)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let ai := __fold_el_1; (do let __k_scrut_5 ← (match ai with | (KAbiItem.Law l) => (pure (Option.some l)) | _ => (pure Option.none)); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_3); pure (acc ++ __k_b_6)) | (KTopItem.Effect _ _ hs) => (do let __k_b_11 ← (do let __k_fl_7 ← (pure hs); let __k_fi_8 ← (pure ([] : List KLawDecl)); __k_fl_7.foldlM (fun __fold_acc_3 __fold_el_4 => (let h := __fold_el_4; (do let __k_scrut_10 ← (match h with | (KHookItem.Law l) => (pure (Option.some l)) | _ => (pure Option.none)); (match __k_scrut_10 with | (Option.some __fm_val_5) => (pure (__fold_acc_3 ++ [__fm_val_5])) | Option.none => (pure __fold_acc_3))))) __k_fi_8); pure (acc ++ __k_b_11)) | _ => (pure acc))) __k_fi_1) : Id (List KLawDecl))
def __kayo_fn_check_param_names (items : (List KTopItem)) : Outcome (Except String Unit) :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ([] : List (List KParam))); __k_fl_0.foldlM (fun acc it => (do let __k_b_2 ← (KayoLift.kLift (__kayo_fn_item_param_lists it)); pure (acc ++ __k_b_2))) __k_fi_1); (let lists := __k_lv_3; (do let __k_lv_6 ← (do let __k_fl_4 ← (pure lists); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun dup ps => (if dup then pure true else (KayoLift.kLift (__kayo_fn_param_names_dup ps)))) __k_fi_5); (let params_dup := __k_lv_6; (do let __k_lv_10 ← (do let __k_fl_7 ← (pure (__kayo_fn_v2_all_laws items)); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun dup l => (if dup then pure true else (do let __k_arg_9 ← (KayoLift.kLift (__kayo_fn_law_binders l)); KayoLift.kLift (__kayo_fn_has_dup_str __k_arg_9 (KayoSet.empty : KayoSet String))))) __k_fi_8); (let laws_dup := __k_lv_10; (do let __k_lv_13 ← (do let __k_fl_11 ← (pure items); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun found it => (if found then pure true else (KayoBody.lift (__kayo_fn_item_rule_param_rebound it)))) __k_fi_12); (let rebound := __k_lv_13; (do let __k_if_15 ← (do let __k_sc_14 ← (if params_dup then pure true else (pure laws_dup)); if __k_sc_14 then pure true else (pure rebound)); if __k_if_15 then (pure (Except.error "duplicate-declaration")) else (pure (Except.ok ()))))))))))) : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_prefixed_names (keys : (List String)) (a : String) (b : String) (c : String) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure keys); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let key := __fold_el_1; (do let __k_scrut_4 ← (let __k_scrut_3 := ((kayoStrStripPrefix key a), ((kayoStrStripPrefix key b), (kayoStrStripPrefix key c))); (match __k_scrut_3 with | ((Option.some n), (_, _)) | (_, ((Option.some n), _)) | (_, (_, (Option.some n))) => (pure (Option.some n)) | _ => (pure Option.none))); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List String))
def __kayo_fn_private_keys (it : KTopItem) : KayoRes (List String) :=
  (match it with | (KTopItem.Const n _ _) => (pure [(KayoConcat.kConcat "const:" n)]) | (KTopItem.Struct n _ _) | (KTopItem.LinearStruct n _ _) | (KTopItem.AffineStruct n _ _) | (KTopItem.Enum n _ _) => (pure [(KayoConcat.kConcat "type:" n)]) | (KTopItem.Fn (KFnDecl.Fn _ n _ _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentFn _ n _ _ _ _ _)) | (KTopItem.Fn (KFnDecl.PartialFn _ n _ _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ n _ _ _ _ _)) => (pure [(KayoConcat.kConcat "fn:" n)]) | (KTopItem.Machine (KMachineDecl.Machine _ n _ _ _)) | (KTopItem.Machine (KMachineDecl.Typed _ n _ _ _ _)) => (pure [(KayoConcat.kConcat "machine:" n)]) | (KTopItem.Mapping n _ _ _) => (pure [(KayoConcat.kConcat "mapping:" n), (KayoConcat.kConcat (KayoConcat.kConcat "fn:" n) "_encode"), (KayoConcat.kConcat (KayoConcat.kConcat "fn:" n) "_decode")]) | (KTopItem.Grammar n _ _ _) => (pure [(KayoConcat.kConcat "grammar:" n), (KayoConcat.kConcat (KayoConcat.kConcat "fn:" n) "_parse"), (KayoConcat.kConcat (KayoConcat.kConcat "fn:" n) "_parse_str"), (KayoConcat.kConcat (KayoConcat.kConcat "fn:" n) "_parse_bytes"), (KayoConcat.kConcat (KayoConcat.kConcat "fn:" n) "_parse_cst"), (KayoConcat.kConcat (KayoConcat.kConcat "fn:" n) "_unparse"), (KayoConcat.kConcat (KayoConcat.kConcat "fn:" n) "_unparse_bytes"), (KayoConcat.kConcat (KayoConcat.kConcat "fn:" n) "_unparse_cst"), (KayoConcat.kConcat (KayoConcat.kConcat "fn:" n) "_lex"), (KayoConcat.kConcat (KayoConcat.kConcat "fn:" n) "_highlight")]) | (KTopItem.Query n _ _ _) => (pure [(KayoConcat.kConcat "query:" n)]) | (KTopItem.Law (KLawDecl.Law n _)) | (KTopItem.Law (KLawDecl.LawUsing n _ _)) | (KTopItem.Law (KLawDecl.Premise n _ _)) => (pure [(KayoConcat.kConcat "law:" n)]) | (KTopItem.TapesGroup n _) => (pure [(KayoConcat.kConcat "tapes:" n)]) | (KTopItem.TokensGroup n _) => (pure [(KayoConcat.kConcat "tokens:" n)]) | (KTopItem.Effect n _ _) => (pure [(KayoConcat.kConcat "hook:" n)]) | (KTopItem.Abi n _ _) => (pure [(KayoConcat.kConcat "abi:" n)]) | (KTopItem.Refinement n _ _ _ _ _) => (pure [(KayoConcat.kConcat "refinement:" n)]) | (KTopItem.LawGroup n _ _) => (pure [(KayoConcat.kConcat "law_group:" n)]) | (KTopItem.Relation _ n _) => (pure [(KayoConcat.kConcat "relation:" n)]) | (KTopItem.Pub _) | (KTopItem.Import _ _) | (KTopItem.ImportPkg _ _ _) | (KTopItem.UseLawGroup _ _) => (pure ([] : List String)))
def __kayo_fn_top_item_name (it : KTopItem) : KayoRes (Option String) :=
  (match it with | (KTopItem.Const n _ _) => (pure (Option.some n)) | (KTopItem.Struct n _ _) | (KTopItem.LinearStruct n _ _) | (KTopItem.AffineStruct n _ _) => (pure (Option.some n)) | (KTopItem.Enum n _ _) => (pure (Option.some n)) | (KTopItem.Fn (KFnDecl.Fn _ n _ _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentFn _ n _ _ _ _ _)) | (KTopItem.Fn (KFnDecl.PartialFn _ n _ _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ n _ _ _ _ _)) => (pure (Option.some n)) | (KTopItem.Machine (KMachineDecl.Machine _ n _ _ _)) | (KTopItem.Machine (KMachineDecl.Typed _ n _ _ _ _)) => (pure (Option.some n)) | (KTopItem.Mapping n _ _ _) => (pure (Option.some n)) | (KTopItem.Grammar n _ _ _) => (pure (Option.some n)) | (KTopItem.Query n _ _ _) | (KTopItem.Law (KLawDecl.Law n _)) | (KTopItem.Law (KLawDecl.LawUsing n _ _)) | (KTopItem.Law (KLawDecl.Premise n _ _)) => (pure (Option.some n)) | (KTopItem.TapesGroup n _) | (KTopItem.TokensGroup n _) | (KTopItem.Effect n _ _) => (pure (Option.some n)) | (KTopItem.Abi n _ _) | (KTopItem.Refinement n _ _ _ _ _) | (KTopItem.LawGroup n _ _) | (KTopItem.Relation _ n _) => (pure (Option.some n)) | (KTopItem.Pub _) | (KTopItem.Import _ _) | (KTopItem.ImportPkg _ _ _) | (KTopItem.UseLawGroup _ _) => (pure Option.none))
@[expose] def __kayo_fn_check_callable_names (items : (List KTopItem)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_param_names items)); KayoBody.err __k_tr_0); (do let __k_lv_5 ← (do let __k_fl_2 ← (pure items); let __k_fi_3 ← (pure ([] : List String)); __k_fl_2.foldlM (fun acc item => (do let __k_b_4 ← (KayoLift.kLift (__kayo_fn_private_keys item)); pure (acc ++ __k_b_4))) __k_fi_3); (let keys := __k_lv_5; (let callables := ((__kayo_fn_prefixed_names keys "fn:" "query:" "law:") ++ (__kayo_fn_prefixed_names keys "relation:" "relation:" "relation:")); (let type_like := ((__kayo_fn_prefixed_names keys "type:" "machine:" "hook:") ++ (__kayo_fn_prefixed_names keys "abi:" "abi:" "abi:")); (do let __k_if_18 ← (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (KayoLift.kLift (__kayo_fn_has_dup_str callables (KayoSet.insert (KayoSet.insert (KayoSet.empty : KayoSet String) "span_of") "undef"))); if __k_sc_8 then pure true else (KayoLift.kLift (__kayo_fn_has_dup_str type_like (KayoSet.empty : KayoSet String)))); if __k_sc_9 then pure true else (KayoLift.kLift (__kayo_fn_list_contains_str type_like "Nat"))); if __k_sc_10 then pure true else (do let __k_fl_11 ← (do let __k_fl_13 ← (pure items); let __k_fi_14 ← (pure ([] : List String)); __k_fl_13.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_16 ← (KayoLift.kLift (__kayo_fn_top_item_name it)); (match __k_scrut_16 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_14); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun acc n => (do let __k_sc_17 ← (if acc then pure true else (pure (n == "span_of"))); if __k_sc_17 then pure true else (pure (n == "undef")))) __k_fi_12)); if __k_if_18 then (pure (Except.error "duplicate-declaration")) else (pure (Except.ok ())))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_const_param_shadow (names : (KayoSet String)) (env : CheckEnv) : (Except String Unit) :=
  Id.run ((do let __k_if_2 ← (do let __k_fl_0 ← (pure ((env).nat_bounds).entries); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun hidden e => (if hidden then pure true else (pure (KayoSet.contains names (e).fst)))) __k_fi_1); if __k_if_2 then (pure (Except.error "duplicate-declaration")) else (pure (Except.ok ()))) : Id (Except String Unit))
def __kayo_fn_refuse_private_ref (cs : NatScope) : (Except String Unit) :=
  Id.run ((let __k_scrut_0 := (cs).private_ref; (match __k_scrut_0 with | (Option.some code) => (pure (Except.error code)) | Option.none => (pure (Except.ok ())))) : Id (Except String Unit))
def __kayo_fn_check_const_visible (c : NamedConst) (cs : NatScope) : (Except String Unit) :=
  Id.run ((if (c).foreign then (pure (Except.error "private-import")) else (if (c).«private» then (pure (__kayo_fn_refuse_private_ref cs)) else (pure (Except.ok ())))) : Id (Except String Unit))
def __kayo_fn_check_fn_resources (fd : KFnDecl) (env : CheckEnv) : Outcome (Except String Unit) :=
  ((let f := (__kayo_fn_fn_parts fd); (do let __k_lv_2 ← (let __k_scrut_1 := (f).guard; (match __k_scrut_1 with | (Option.some r) => (pure (KBlock.StmtSeq (KStmt.Requires r) (f).body)) | Option.none => (pure (f).body))); (let guarded := __k_lv_2; (do let __k_lv_5 ← (do let __k_fl_3 ← (pure (f).attrs); let __k_fi_4 ← (pure guarded); __k_fl_3.foldlM (fun b attr => (match attr with | (KAttr.Decreases e) => (pure (KBlock.ExprSeq e b)) | _ => (pure b))) __k_fi_4); (let measured := __k_lv_5; (KayoBody.lift (__kayo_fn_check_body_resources (f).params measured (__kayo_fn_typed_in ({ (env).typing with fn_ret := (Option.some (f).ret) } : VerifyEnv) env)))))))) : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_law_resources (l : KLawDecl) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_law_parts l)); (let __k_p1_7 := (__k_lv_0).1; let __k_p2_8 := (__k_lv_0).2; (let body := __k_p2_8; (do let __k_arg_1 ← (match body with | (KLawBody.ForallVals ps _) => (pure ps) | _ => (pure ([] : List KParam))); let __k_arg_3 ← (do let __k_ca_2 ← (KayoLift.kLift (__kayo_fn_law_pred body)); pure (KBlock.Tail __k_ca_2)); let __k_arg_6 ← (do let __k_arg_5 ← (do let __k_tr_4 ← (KayoLift.kLift (__kayo_fn_law_scope (env).typing body)); KayoBody.err __k_tr_4); pure (__kayo_fn_typed_in __k_arg_5 env)); KayoBody.lift (__kayo_fn_check_body_resources __k_arg_1 __k_arg_3 __k_arg_6))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_laws_resources (it : KTopItem) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure (__kayo_fn_v2_all_laws [it])); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev l => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (KayoBody.lift (__kayo_fn_check_law_resources l env)))) __k_fi_1) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_type_children (t : KType) : (List KType) :=
  Id.run ((match t with | (KType.Generic _ ts) => (pure (__kayo_fn_type_list_vec ts)) | (KType.Tuple a ts) => (pure (KayoConcat.kConcat [a] (__kayo_fn_type_list_vec ts))) | (KType.MachineStep a) | (KType.MachineTapes a) | (KType.MachineStates a _) => (pure [a]) | (KType.NatAdd a b) | (KType.NatSub a b) | (KType.NatMul a b) => (pure [a, b]) | _ => (pure ([] : List KType))) : Id (List KType))
@[expose] section
inductive kayo_pools_resourceIn where
  | call_pools_resource (t : KType) (env : CheckEnv)
inductive kayo_pools_resourceOut where
  | ret_pools_resource : Bool → kayo_pools_resourceOut
abbrev __kayo_req_pools_resource {ε : Type} (t : KType) (env : CheckEnv) : KayoBody kayo_pools_resourceIn kayo_pools_resourceOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_pools_resource t env)) fun
    | .ret_pools_resource v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_pools_resource (t : KType) (env : CheckEnv) : KayoBody kayo_pools_resourceIn kayo_pools_resourceOut Empty Bool :=
  (do let __k_lv_1 ← (match t with | (KType.Generic "Pool" (KTypeList.Single m)) => (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_type_resource_kind m (env).typing)); pure (__k_cmp_0 != "copy")) | _ => (pure false)); (let own := __k_lv_1; (if own then pure true else (do let __k_fl_2 ← (pure (__kayo_fn_type_children t)); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun found x => (if found then pure true else ((__kayo_req_pools_resource x env)))) __k_fi_3))))
def kayo_pools_resource_body : kayo_pools_resourceIn → KayoBody kayo_pools_resourceIn kayo_pools_resourceOut Empty kayo_pools_resourceOut
  | .call_pools_resource t env => do let v ← __kayo_body_pools_resource t env; pure (.ret_pools_resource v)
def kayo_pools_resource_step (r : kayo_pools_resourceIn → Outcome kayo_pools_resourceOut) (s : kayo_pools_resourceIn) := (kayo_pools_resource_body s).run r
theorem kayo_pools_resource_fuel_mono : FuelMono (runFuel kayo_pools_resource_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pools_resource_body)
def __kayo_fn_pools_resource_fuel (fuel : Nat) (t : KType) (env : CheckEnv) : Outcome Bool := do
  match ← runFuel kayo_pools_resource_step fuel (.call_pools_resource t env) with
  | .ret_pools_resource v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pools_resource := @__kayo_fn_pools_resource_fuel
def __kayo_fn_pools_resource (t : KType) (env : CheckEnv) : Outcome Bool := __kayo_fn_pools_resource_fuel defaultFuel t env
end
def __kayo_fn_check_pool_members (ts : (List KType)) (env : CheckEnv) : Outcome (Except String Unit) :=
  ((do let __k_if_2 ← (do let __k_fl_0 ← (pure ts); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found t => (if found then pure true else (KayoBody.lift (__kayo_fn_pools_resource t env)))) __k_fi_1); if __k_if_2 then (pure (Except.error "pool-member-not-copyable")) else (pure (Except.ok ()))) : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_rule_outputs (b : KBlock) (outputs : KBlock) : KBlock :=
  (match b with | (KBlock.Empty ) => outputs | (KBlock.Tail e) => (KBlock.ExprSeq e outputs) | (KBlock.StmtSeq stmt rest) => (KBlock.StmtSeq stmt (__kayo_fn_rule_outputs rest outputs)) | (KBlock.ExprSeq e rest) => (__kayo_fn_rule_outputs rest (KBlock.ExprSeq e outputs)))
termination_by structural b
@[expose] section
mutual
def __kayo_fn_state_match_arms_value (arms : (List KStateMatchArm)) : KayoRes (List KMatchArm) :=
  match arms with
  | [] => (pure ([] : List KMatchArm))
  | ((KStateMatchArm.Arm p st) :: rest) => (do let __k_a_2 ← (do let __k_el_1 ← (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_state_value st)); pure (KMatchArm.Arm p Option.none __k_ca_0)); pure [__k_el_1]); let __k_b_3 ← (KayoLift.kLift (__kayo_fn_state_match_arms_value rest)); pure (__k_a_2 ++ __k_b_3))
termination_by structural arms
def __kayo_fn_state_value (s : KStateExpr) : KayoRes KExpr :=
  match s with
  | (KStateExpr.Unit _) => (pure KExpr.Unit)
  | (KStateExpr.Tuple _ es) => (pure (KExpr.Call "#state" es))
  | (KStateExpr.Struct _ fs) => (pure (KExpr.StructLit "#state" fs))
  | (KStateExpr.If c t f) => (do let __k_ca_1 ← (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_state_value t)); pure (KBlock.Tail __k_ca_0)); let __k_ca_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_state_value f)); pure (Option.some __k_arg_2)); pure (KExpr.If c __k_ca_1 __k_ca_3))
  | (KStateExpr.Match scr arms) => (do let __k_ca_4 ← (KayoLift.kLift (__kayo_fn_state_match_arms_value arms)); pure (KExpr.Match scr __k_ca_4))
termination_by structural s
end
abbrev kayo_state_match_arms_value_mutual_induct := @__kayo_fn_state_match_arms_value.mutual_induct
abbrev kayo_state_value_mutual_induct := @__kayo_fn_state_match_arms_value.mutual_induct
example : True := by have := @__kayo_fn_state_match_arms_value.eq_def; trivial
example : True := by have := @__kayo_fn_state_value.eq_def; trivial
example : True := by have := @__kayo_fn_state_match_arms_value.mutual_induct; trivial
end
def __kayo_fn_check_rule_resources (m : KType) (rd : KRuleDecl) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (match rd with | (KRuleDecl.Rule _ ops _ action wh) => (pure (ops, (action, wh))) | (KRuleDecl.Pure _ ops _ e) => (pure (ops, ((KRuleBody.Plain ([] : List KTapeDiff)), (Option.some (KBlock.Tail e)))))); (let __k_p1_50 := (__k_lv_0).1; let __k_p2_51 := (__k_lv_0).2; (let ops := __k_p1_50; (let __k_p1_52 := (__k_p2_51).1; let __k_p2_53 := (__k_p2_51).2; (let action := __k_p1_52; (let wh := __k_p2_53; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_rule_params_vec ops)); (let ps := __k_lv_1; (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_rule_body_diffs action)); (let diffs := __k_lv_2; (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_param_resources ps env)); (let inputs := __k_lv_3; (do let __k_if_5 ← (do let __k_sc_4 ← (KayoLift.kLift (__kayo_fn_rule_guarded action wh)); if __k_sc_4 then (pure (inputs != (KayoMap.empty : KayoMap String (String × Bool)))) else pure false); if __k_if_5 then (pure (Except.error "guarded-rule-owned-input")) else (let n := ((__kayo_fn_ty_head m)).fst; (do let __k_lv_14 ← (do let __k_scrut_7 ← (KayoLift.kLift (__kayo_fn_rule_body_trans action)); (match __k_scrut_7 with | Option.none => (pure (inputs, KExpr.Unit)) | (Option.some (p, «to»)) => (do let __k_lv_10 ← (do let __k_tr_8 ← (do let __k_arg_9 ← (match p with | (KStatePat.Unit tag) => (pure (KPat.CtorUnit n tag)) | (KStatePat.Tuple tag args) => (pure (KPat.CtorTuple n tag args)) | (KStatePat.Struct tag fs) => (pure (KPat.CtorStruct n tag fs))); KayoBody.lift (__kayo_fn_bind_resources __k_arg_9 m env inputs "copy")); KayoBody.err __k_tr_8); (let __k_p1_12 := (__k_lv_10).1; let __k_p2_13 := (__k_lv_10).2; (let bound := __k_p1_12; (do let __k_t2_11 ← (KayoLift.kLift (__kayo_fn_state_value «to»)); pure (bound, __k_t2_11))))))); (let __k_p1_48 := (__k_lv_14).1; let __k_p2_49 := (__k_lv_14).2; (let initial := __k_p1_48; (let target := __k_p2_49; (do let __k_lv_38 ← (do let __k_tr_15 ← (do let __k_fl_16 ← (do let __k_m_19 ← (do let __k_arg_18 ← (KayoLift.kLift (__kayo_fn_rule_source rd)); pure (__kayo_fn_entry_tapes (env).typing m __k_arg_18)); pure (__k_m_19).entries); let __k_fi_17 ← (pure (Except.ok initial)); __k_fl_16.foldlM (fun prev tape => (do let __k_lv_21 ← (do let __k_tr_20 ← (pure prev); KayoBody.err __k_tr_20); (let acc := __k_lv_21; (do let __k_lv_24 ← (do let __k_fl_22 ← (pure diffs); let __k_fi_23 ← (pure (KPat.Wild, false)); __k_fl_22.foldlM (fun found d => (match d with | (KTapeDiff.Read key q) => (if (key == (tape).fst) then (pure (q, false)) else (pure found)) | (KTapeDiff.Write key q _) => (if (key == (tape).fst) then (pure (q, true)) else (pure found)))) __k_fi_23); (let __k_p1_36 := (__k_lv_24).1; let __k_p2_37 := (__k_lv_24).2; (let p := __k_p1_36; (let written := __k_p2_37; (do let __k_lv_25 ← (if (p == KPat.Wild) then (pure (KPat.Var (tape).fst)) else (pure p)); (let binding := __k_lv_25; (do let __k_lv_28 ← (do let __k_tr_26 ← (do let __k_arg_27 ← (KayoLift.kLift (__kayo_fn_matched_type (env).typing binding (tape).snd)); KayoBody.lift (__kayo_fn_bind_resources binding __k_arg_27 env acc "copy")); KayoBody.err __k_tr_26); (let __k_p1_34 := (__k_lv_28).1; let __k_p2_35 := (__k_lv_28).2; (let bound := __k_p1_34; (do let __k_arg_33 ← (if written then (pure bound) else (do let __k_fl_29 ← (do let __k_tr_31 ← (KayoBody.lift (__kayo_fn_check_pattern binding env)); KayoBody.err __k_tr_31); let __k_fi_30 ← (pure bound); __k_fl_29.foldlM (fun kept id => (let __k_scrut_32 := (KayoMap.get kept id); (match __k_scrut_32 with | (Option.some (k, _)) => (pure (KayoMap.insert kept id (k, true))) | Option.none => (pure kept)))) __k_fi_30)); pure (Except.ok __k_arg_33)))))))))))))) __k_fi_17); KayoBody.err __k_tr_15); (let res := __k_lv_38; (do let __k_lv_41 ← (do let __k_fl_39 ← (pure diffs); let __k_fi_40 ← (pure (KBlock.Tail target)); __k_fl_39.foldlM (fun b d => (match d with | (KTapeDiff.Read _ _) => (pure b) | (KTapeDiff.Write _ _ rhs) => (pure (KBlock.ExprSeq rhs b)))) __k_fi_40); (let writes := __k_lv_41; (do let __k_lv_42 ← (match wh with | (Option.some b) => (pure (__kayo_fn_rule_outputs b writes)) | Option.none => (pure writes)); (let body := __k_lv_42; (do let __k_lv_47 ← (do let __k_tr_43 ← (do let __k_arg_46 ← (do let __k_arg_45 ← (do let __k_tr_44 ← (KayoLift.kLift (__kayo_fn_rule_scope (env).typing m rd)); KayoBody.err __k_tr_44); pure (__kayo_fn_typed_in __k_arg_45 env)); KayoBody.lift (__kayo_fn_consume_block body res __k_arg_46)); KayoBody.err __k_tr_43); (let «end» := __k_lv_47; (KayoLift.kLift (__kayo_fn_verify_scope_consumed («end»).entries (KayoMap.empty : KayoMap String (String × Bool)))))))))))))))))))))))))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_field_types (fs : (List KFieldDecl)) : (List KType) :=
  Id.run ((do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_3 ← (match f with | (KFieldDecl.Field _ t) => (pure t)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) : Id (List KType))
def __kayo_fn_v2_nat_bounds (ps : (List KGenericParam)) : KayoRes (KayoMap String Int) :=
  (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String Int)); __k_fl_0.foldlM (fun bounds p => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_v2_param_min p)); (match __k_scrut_2 with | (Option.some min) => (do let __k_k_3 ← (KayoLift.kLift (__kayo_fn_v2_param_name p)); pure (KayoMap.insert bounds __k_k_3 min)) | Option.none => (pure bounds)))) __k_fi_1)
@[expose] def __kayo_fn_with_generics (ps : (List KGenericParam)) (env : CheckEnv) : KayoRes CheckEnv :=
  (do let __k_sf_3 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (env).active_type_params); __k_fl_0.foldlM (fun s p => (do let __k_e_2 ← (KayoLift.kLift (__kayo_fn_v2_param_name p)); pure (KayoSet.insert s __k_e_2))) __k_fi_1); let __k_sf_4 ← (KayoLift.kLift (__kayo_fn_v2_nat_bounds ps)); let __k_sf_5 ← (KayoLift.kLift (__kayo_fn_with_params (env).typing ps)); pure ({ env with active_type_params := __k_sf_3, nat_bounds := __k_sf_4, typing := __k_sf_5 } : CheckEnv))
def __kayo_fn_check_item_resources (it : KTopItem) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match it with | (KTopItem.Const _ _ e) => (KayoBody.lift (__kayo_fn_check_body_resources ([] : List KParam) (KBlock.Tail e) env)) | (KTopItem.Fn fd) => (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params ((__kayo_fn_fn_parts fd)).generics) env)); KayoBody.lift (__kayo_fn_check_fn_resources fd __k_arg_0)) | (KTopItem.Query _ ps ret b) => (KayoBody.lift (__kayo_fn_check_body_resources ps b (__kayo_fn_typed_in ({ (env).typing with fn_ret := (Option.some ret) } : VerifyEnv) env))) | (KTopItem.Machine md) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_machine_scope (env).typing md)); (let __k_p1_13 := (__k_lv_1).1; let __k_p2_14 := (__k_lv_1).2; (let typing := __k_p1_13; (let m := __k_p2_14; (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_machine_parts md)); (let __k_p1_9 := (__k_lv_2).1; let __k_p2_10 := (__k_lv_2).2; (let n := __k_p1_9; (let __k_p1_11 := (__k_p2_10).1; let __k_p2_12 := (__k_p2_10).2; (let items := __k_p2_12; (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_check_pool_members (__kayo_fn_field_types (KayoMap.getOr (typing).machines n ([] : List KFieldDecl))) env)); KayoBody.err __k_tr_3); (do let __k_fl_5 ← (pure items); let __k_fi_6 ← (pure (Except.ok ())); __k_fl_5.foldlM (fun prev i => (do let __k_lv_8 ← (do let __k_tr_7 ← (pure prev); KayoBody.err __k_tr_7); (match i with | (KMachineItem.Rule rd) => (KayoBody.lift (__kayo_fn_check_rule_resources m rd (__kayo_fn_typed_in typing env))) | _ => (pure (Except.ok ()))))) __k_fi_6))))))))))) | (KTopItem.Effect n g _) => (do let __k_lv_15 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params g) env)); (let scope := __k_lv_15; (KayoBody.lift (__kayo_fn_check_laws_resources it (__kayo_fn_typed_in ({ (scope).typing with effect_scope := n } : VerifyEnv) scope))))) | (KTopItem.Law _) | (KTopItem.LawGroup _ _ _) | (KTopItem.Abi _ _ _) => (KayoBody.lift (__kayo_fn_check_laws_resources it env)) | _ => (pure (Except.ok ()))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_has_resources (env : CheckEnv) : Bool :=
  Id.run ((pure (((env).typing).kinds != (KayoMap.empty : KayoMap String String))) : Id Bool)
@[expose] def __kayo_fn_strip_pub (items : (List KTopItem)) : KayoRes (List KTopItem) :=
  (match items with | [] => (pure ([] : List KTopItem)) | ((KTopItem.Pub d) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_strip_pub rest)); pure ([d] ++ __k_b_0)) | (it :: rest) => (do let __k_b_1 ← (KayoLift.kLift (__kayo_fn_strip_pub rest)); pure ([it] ++ __k_b_1)))
def __kayo_fn_check_uses (p : KProgram) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((if (__kayo_fn_has_resources env) then (do let __k_lv_0 ← (pure p); (match __k_lv_0 with | KProgram.Program __k_cv_15 __k_cv_16 => (let pub_items := __k_cv_15; (let tests := __k_cv_16; (do let __k_lv_6 ← (do let __k_tr_1 ← (do let __k_fl_2 ← (KayoLift.kLift (__kayo_fn_strip_pub pub_items)); let __k_fi_3 ← (pure (Except.ok ())); __k_fl_2.foldlM (fun prev it => (do let __k_lv_5 ← (do let __k_tr_4 ← (pure prev); KayoBody.err __k_tr_4); (KayoBody.lift (__kayo_fn_check_item_resources it env)))) __k_fi_3); KayoBody.err __k_tr_1); (do let __k_fl_7 ← (pure tests); let __k_fi_8 ← (pure (Except.ok ())); __k_fl_7.foldlM (fun prev t => (do let __k_lv_10 ← (do let __k_tr_9 ← (pure prev); KayoBody.err __k_tr_9); (do let __k_lv_11 ← (pure t); (match __k_lv_11 with | KTestDecl.Test __k_cv_12 __k_cv_13 __k_cv_14 => (let body := __k_cv_14; (KayoBody.lift (__kayo_fn_check_body_resources ([] : List KParam) body env))))))) __k_fi_8)))))) else (pure (Except.ok ()))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] section
inductive kayo_expr_callsIn where
  | call_expr_calls (e : KExpr)
  | call_exprs_calls (es : (List KExpr))
inductive kayo_expr_callsOut where
  | ret_expr_calls : (List String) → kayo_expr_callsOut
  | ret_exprs_calls : (List String) → kayo_expr_callsOut
abbrev __kayo_req_expr_calls {ε : Type} (e : KExpr) : KayoBody kayo_expr_callsIn kayo_expr_callsOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_expr_calls e)) fun
    | .ret_expr_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_exprs_calls {ε : Type} (es : (List KExpr)) : KayoBody kayo_expr_callsIn kayo_expr_callsOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_exprs_calls es)) fun
    | .ret_exprs_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_expr_calls (e : KExpr) : KayoBody kayo_expr_callsIn kayo_expr_callsOut Empty (List String) :=
  (do let __k_lv_0 ← (match e with | (KExpr.Call f _) => (pure [f]) | _ => (pure ([] : List String))); (let own := __k_lv_0; (do let __k_b_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_expr_children e)); (__kayo_req_exprs_calls __k_arg_1)); pure (own ++ __k_b_2))))
def __kayo_body_exprs_calls (es : (List KExpr)) : KayoBody kayo_expr_callsIn kayo_expr_callsOut Empty (List String) :=
  (match es with | [] => (pure ([] : List String)) | (e :: rest) => (do let __k_a_0 ← ((__kayo_req_expr_calls e)); let __k_b_1 ← ((__kayo_req_exprs_calls rest)); pure (__k_a_0 ++ __k_b_1)))
def kayo_expr_calls_body : kayo_expr_callsIn → KayoBody kayo_expr_callsIn kayo_expr_callsOut Empty kayo_expr_callsOut
  | .call_expr_calls e => do let v ← __kayo_body_expr_calls e; pure (.ret_expr_calls v)
  | .call_exprs_calls es => do let v ← __kayo_body_exprs_calls es; pure (.ret_exprs_calls v)
def kayo_expr_calls_step (r : kayo_expr_callsIn → Outcome kayo_expr_callsOut) (s : kayo_expr_callsIn) := (kayo_expr_calls_body s).run r
theorem kayo_expr_calls_fuel_mono : FuelMono (runFuel kayo_expr_calls_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_expr_calls_body)
theorem kayo_expr_calls_step_eq (__r : kayo_expr_callsIn → Outcome kayo_expr_callsOut) (e : KExpr) :
    kayo_expr_calls_step __r (.call_expr_calls e) =
      KayoProg.run (do let v ← __kayo_body_expr_calls e; pure (.ret_expr_calls v)) __r := rfl
abbrev kayo_exprs_callsIn := kayo_expr_callsIn
abbrev kayo_exprs_callsOut := kayo_expr_callsOut
abbrev kayo_exprs_calls_step := kayo_expr_calls_step
theorem kayo_exprs_calls_fuel_mono : FuelMono (runFuel kayo_exprs_calls_step) := kayo_expr_calls_fuel_mono
theorem kayo_exprs_calls_step_eq (__r : kayo_expr_callsIn → Outcome kayo_expr_callsOut) (es : (List KExpr)) :
    kayo_exprs_calls_step __r (.call_exprs_calls es) =
      KayoProg.run (do let v ← __kayo_body_exprs_calls es; pure (.ret_exprs_calls v)) __r := rfl
def __kayo_fn_expr_calls_fuel (fuel : Nat) (e : KExpr) : Outcome (List String) := do
  match ← runFuel kayo_expr_calls_step fuel (.call_expr_calls e) with
  | .ret_expr_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_expr_calls := @__kayo_fn_expr_calls_fuel
def __kayo_fn_expr_calls (e : KExpr) : Outcome (List String) := __kayo_fn_expr_calls_fuel defaultFuel e
def __kayo_fn_exprs_calls_fuel (fuel : Nat) (es : (List KExpr)) : Outcome (List String) := do
  match ← runFuel kayo_expr_calls_step fuel (.call_exprs_calls es) with
  | .ret_exprs_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_exprs_calls := @__kayo_fn_exprs_calls_fuel
def __kayo_fn_exprs_calls (es : (List KExpr)) : Outcome (List String) := __kayo_fn_exprs_calls_fuel defaultFuel es
end
@[expose] def __kayo_fn_fn_call_graph (items : (List KTopItem)) : Outcome (KayoMap String (List String)) :=
  ((do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String (List String))); __k_fl_0.foldlM (fun g it => (match it with | (KTopItem.Fn (KFnDecl.Fn attrs n _ _ _ req body)) | (KTopItem.Fn (KFnDecl.TransparentFn attrs n _ _ _ req body)) | (KTopItem.Fn (KFnDecl.PartialFn attrs n _ _ _ req body)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn attrs n _ _ _ req body)) => (do let __k_lv_6 ← (do let __k_fl_2 ← (pure attrs); let __k_fi_3 ← (pure ([] : List KExpr)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_scrut_5 ← (match a with | (KAttr.Decreases e) => (pure (Option.some e)) | _ => (pure Option.none)); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_3); (let measures := __k_lv_6; (do let __k_lv_7 ← (match req with | (Option.some r) => (pure [r]) | Option.none => (pure ([] : List KExpr))); (let reqs := __k_lv_7; (do let __k_v_10 ← (do let __k_arg_9 ← (do let __k_b_8 ← (KayoLift.kLift (__kayo_fn_block_exprs body)); pure ((measures ++ reqs) ++ __k_b_8)); KayoBody.lift (__kayo_fn_exprs_calls __k_arg_9)); pure (KayoMap.insert g n __k_v_10)))))) | _ => (pure g))) __k_fi_1) : KayoBody Unit Unit Empty (KayoMap String (List String))).run (fun _ => .timeout)
def __kayo_fn_program_items (prog : KProgram) : (List KTopItem) :=
  (match prog with | (KProgram.Program items _) => items)
def __kayo_fn_check_elaborated (typing : VerifyEnv) (env : CheckEnv) (prog : KProgram) : Outcome (Except String KChecked) :=
  (KayoBody.finish ((do let __k_lv_3 ← (do let __k_tr_0 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_strip_pub (__kayo_fn_program_items prog))); KayoBody.lift (__kayo_fn_fn_call_graph __k_arg_1)); KayoBody.lift (__kayo_fn_elaborate_program typing __k_arg_2 prog)); KayoBody.err __k_tr_0); (let «elab» := __k_lv_3; (let checked := ({ prog := («elab»).prog, env := (__kayo_fn_typed_in ({ typing with entries := («elab»).entries } : VerifyEnv) env) } : KChecked); (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_check_uses (checked).prog (checked).env)); KayoBody.err __k_tr_5); (pure (Except.ok checked)))))) : KayoBody Unit Unit String (Except String KChecked)) Except.error : KayoBody Unit Unit Empty (Except String KChecked)).run (fun _ => .timeout)
def __kayo_fn_check_fields_arity (fs : (List KFieldDecl)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match fs with | [] => (pure (Except.ok ())) | ((KFieldDecl.Field _ t) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_builtin_type_arities [t])); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_fields_arity rest)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_param_bounds (ps : (List KGenericParam)) (abi_bounds : Bool) : (Except String Unit) :=
  Id.run ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun bad p => (if bad then pure true else (match p with | (KGenericParam.Bound _ _) => (pure (!abi_bounds)) | (KGenericParam.RefBound _ _ _) => (pure true) | _ => (pure false)))) __k_fi_1); (let refused := __k_lv_2; (if refused then (pure (Except.error "type-mismatch")) else (pure (Except.ok ()))))) : Id (Except String Unit))
def __kayo_fn_param_scope (ps : (List KParam)) (env : CheckEnv) : Outcome (Except String CheckEnv) :=
  (KayoBody.finish ((match ps with | [] => (pure (Except.ok env)) | ((KParam.Param n t) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_visible_types [t] env)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_param_scope rest (__kayo_fn_bind_names [n] env))))) : KayoBody Unit Unit String (Except String CheckEnv)) Except.error : KayoBody Unit Unit Empty (Except String CheckEnv)).run (fun _ => .timeout)
def __kayo_fn_placed (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) : CheckEnv :=
  Id.run ((pure ({ env with place := ({ in_world1 := in_world1, in_rule := in_rule, has_emits := has_emits, hooks := (KayoSet.empty : KayoSet String) } : Place) } : CheckEnv)) : Id CheckEnv)
def __kayo_fn_const_param_names (ps : (List KGenericParam)) : KayoRes (List String) :=
  (do let __k_fl_0 ← (do let __k_m_2 ← (KayoLift.kLift (__kayo_fn_v2_nat_bounds ps)); pure (__k_m_2).entries); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (pure (__fold_acc_0 ++ [(e).fst])))) __k_fi_1)
def __kayo_fn_with_const_params (ps : (List KGenericParam)) (env : CheckEnv) : KayoRes CheckEnv :=
  (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_const_param_names ps)); let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_with_generics ps env)); pure (__kayo_fn_bind_names __k_arg_0 __k_arg_1))
def __kayo_fn_check_fn_decl (fd : KFnDecl) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((let f := (__kayo_fn_fn_parts fd); (let gps := (__kayo_fn_v2_generic_params (f).generics); (do let __k_lv_3 ← (do let __k_tr_2 ← (pure (__kayo_fn_check_param_bounds gps true)); KayoBody.err __k_tr_2); (do let __k_lv_4 ← (KayoLift.kLift (__kayo_fn_with_const_params gps (__kayo_fn_placed env true false false))); (let scope := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_visible_types [(f).ret] scope)); KayoBody.err __k_tr_5); (do let __k_lv_8 ← (do let __k_tr_7 ← (KayoBody.lift (__kayo_fn_param_scope (f).params scope)); KayoBody.err __k_tr_7); (let inner := __k_lv_8; (do let __k_lv_11 ← (do let __k_tr_9 ← (let __k_scrut_10 := (f).guard; (match __k_scrut_10 with | (Option.some r) => (KayoBody.lift (__kayo_fn_check_expr r inner)) | Option.none => (pure (Except.ok ())))); KayoBody.err __k_tr_9); (do let __k_lv_13 ← (do let __k_tr_12 ← (KayoBody.lift (__kayo_fn_check_attrs (f).attrs inner)); KayoBody.err __k_tr_12); (do let __k_lv_15 ← (do let __k_tr_14 ← (KayoBody.lift (__kayo_fn_check_block (f).body inner)); KayoBody.err __k_tr_14); (KayoBody.lift (__kayo_fn_check_pool_members (KayoConcat.kConcat [(f).ret] (__kayo_fn_all_params (f).params)) env))))))))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_header_names (names : (List String)) (seen : (KayoSet String)) : KayoRes (Except String Unit) :=
  (match names with | [] => (pure (Except.ok ())) | (n :: rest) => (if (n == "Nat") then (pure (Except.error "duplicate-declaration")) else (if (KayoSet.contains seen n) then (pure (Except.error "duplicate-type-param")) else (KayoLift.kLift (__kayo_fn_check_header_names rest (KayoSet.insert seen n))))))
@[expose] def __kayo_fn_v2_machine_sig (md : KMachineDecl) : KayoRes ((List KGenericParam) × (List KType)) :=
  (match md with | (KMachineDecl.Typed _ _ (KMachineSig.Generic ps) _ _ _) => (pure ((__kayo_fn_v2_param_list ps), ([] : List KType))) | (KMachineDecl.Typed _ _ (KMachineSig.GenericAbi ps abis) _ _ _) => (pure ((__kayo_fn_v2_param_list ps), abis)) | (KMachineDecl.Typed _ _ (KMachineSig.Abi abis) _ _ _) => (pure (([] : List KGenericParam), abis)) | (KMachineDecl.Machine _ _ _ _ _) => (pure (([] : List KGenericParam), ([] : List KType))))
def __kayo_fn_top_item_generics (item : KTopItem) : KayoRes (List KGenericParam) :=
  (match item with | (KTopItem.Pub inner) => (KayoLift.kLift (__kayo_fn_top_item_generics inner)) | (KTopItem.Struct _ g _) | (KTopItem.LinearStruct _ g _) | (KTopItem.AffineStruct _ g _) | (KTopItem.Enum _ g _) => (pure (__kayo_fn_v2_generic_params g)) | (KTopItem.Fn (KFnDecl.Fn _ _ g _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentFn _ _ g _ _ _ _)) | (KTopItem.Fn (KFnDecl.PartialFn _ _ g _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ _ g _ _ _ _)) => (pure (__kayo_fn_v2_generic_params g)) | (KTopItem.Machine md) => (do let __k_fb_0 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); pure (__k_fb_0).fst) | (KTopItem.Abi _ g _) | (KTopItem.Effect _ g _) | (KTopItem.Refinement _ g _ _ _ _) => (pure (__kayo_fn_v2_generic_params g)) | _ => (pure ([] : List KGenericParam)))
termination_by structural item
def __kayo_fn_v2_param_names (ps : (List KGenericParam)) : KayoRes (List String) :=
  (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_3 ← (KayoLift.kLift (__kayo_fn_v2_param_name p)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1)
def __kayo_fn_check_generic_names (items : (List KTopItem)) : KayoRes (Except String Unit) :=
  kayoFinishErr ((match items with | [] => (pure (Except.ok ())) | (it :: rest) => (do let __k_lv_3 ← (do let __k_tr_0 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_top_item_generics it)); KayoLift.kLift (__kayo_fn_v2_param_names __k_arg_1)); KayoLift.kLift (__kayo_fn_check_header_names __k_arg_2 (KayoSet.empty : KayoSet String))); kayoUnwrapErr __k_tr_0); (KayoLift.kLift (__kayo_fn_check_generic_names rest)))) : KayoErr String (Except String Unit))
def __kayo_fn_resource_scope (kinds : (List (String × String))) (env : CheckEnv) : CheckEnv :=
  Id.run ((do let __k_arg_3 ← (do let __k_sf_2 ← (do let __k_fl_0 ← (pure kinds); let __k_fi_1 ← (pure ((env).typing).kinds); __k_fl_0.foldlM (fun acc k => (pure (KayoMap.insert acc (k).fst (k).snd))) __k_fi_1); pure ({ (env).typing with kinds := __k_sf_2 } : VerifyEnv)); pure (__kayo_fn_typed_in __k_arg_3 env)) : Id CheckEnv)
def __kayo_fn_instance_calls (name : String) (n : String) (kinds : (List (String × String))) (mods : (KayoMap String ModuleCalls)) : Outcome (Except String (List (String × (ElabCall × (List (String × String)))))) :=
  ((let __k_scrut_0 := (KayoMap.get mods name); (match __k_scrut_0 with | (Option.some m) => (do let __k_lv_2 ← (let __k_scrut_1 := (KayoMap.get (m).items n); (match __k_scrut_1 with | (Option.some it) => (KayoBody.lift (__kayo_fn_check_item_resources it (__kayo_fn_resource_scope kinds (m).env))) | Option.none => (pure (Except.ok ())))); (let checked := __k_lv_2; (match checked with | (Except.error _) => (pure (Except.error "linear-generic-violation")) | (Except.ok _) => (do let __k_arg_8 ← (do let __k_fl_3 ← (pure (m).calls); let __k_fi_4 ← (pure ([] : List (String × (ElabCall × (List (String × String)))))); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_scrut_7 ← (do let __k_if_6 ← (if ((d).decl == n) then pure true else (pure (kayoStrStartsWith (d).decl (KayoConcat.kConcat n "::")))); if __k_if_6 then (pure (Option.some (name, (d, kinds)))) else (pure Option.none)); (match __k_scrut_7 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_4); pure (Except.ok __k_arg_8))))) | Option.none => (pure (Except.ok ([] : List (String × (ElabCall × (List (String × String))))))))) : KayoBody Unit Unit Empty (Except String (List (String × (ElabCall × (List (String × String))))))).run (fun _ => .timeout)
def __kayo_fn_instance_params (n : String) (env : CheckEnv) : (List KGenericParam) :=
  Id.run ((pure (KayoMap.getOr (env).fn_generics n (KayoMap.getOr (env).generics n ([] : List KGenericParam)))) : Id (List KGenericParam))
@[expose] section
inductive kayo_resource_argsIn where
  | call_resource_args (names : (List String)) (ts : (List KType)) (env : CheckEnv)
inductive kayo_resource_argsOut where
  | ret_resource_args : (List (String × String)) → kayo_resource_argsOut
abbrev __kayo_req_resource_args {ε : Type} (names : (List String)) (ts : (List KType)) (env : CheckEnv) : KayoBody kayo_resource_argsIn kayo_resource_argsOut ε (List (String × String)) :=
  KayoBody.bind (KayoBody.request (.call_resource_args names ts env)) fun
    | .ret_resource_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resource_args (names : (List String)) (ts : (List KType)) (env : CheckEnv) : KayoBody kayo_resource_argsIn kayo_resource_argsOut Empty (List (String × String)) :=
  (let __k_scrut_0 := (names, ts); (match __k_scrut_0 with | ((n :: nr), (t :: tr)) => (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_type_resource_kind t (env).typing)); (let kind := __k_lv_1; (do let __k_a_2 ← (if (kind == "copy") then (pure ([] : List (String × String))) else (pure [(n, kind)])); let __k_b_3 ← ((__kayo_req_resource_args nr tr env)); pure (KayoConcat.kConcat __k_a_2 __k_b_3)))) | _ => (pure ([] : List (String × String)))))
def kayo_resource_args_body : kayo_resource_argsIn → KayoBody kayo_resource_argsIn kayo_resource_argsOut Empty kayo_resource_argsOut
  | .call_resource_args names ts env => do let v ← __kayo_body_resource_args names ts env; pure (.ret_resource_args v)
def kayo_resource_args_step (r : kayo_resource_argsIn → Outcome kayo_resource_argsOut) (s : kayo_resource_argsIn) := (kayo_resource_args_body s).run r
theorem kayo_resource_args_fuel_mono : FuelMono (runFuel kayo_resource_args_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resource_args_body)
def __kayo_fn_resource_args_fuel (fuel : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) : Outcome (List (String × String)) := do
  match ← runFuel kayo_resource_args_step fuel (.call_resource_args names ts env) with
  | .ret_resource_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resource_args := @__kayo_fn_resource_args_fuel
def __kayo_fn_resource_args (names : (List String)) (ts : (List KType)) (env : CheckEnv) : Outcome (List (String × String)) := __kayo_fn_resource_args_fuel defaultFuel names ts env
end
@[expose] section
inductive kayo_check_resource_callsIn where
  | call_check_resource_calls (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String))))))
inductive kayo_check_resource_callsOut where
  | ret_check_resource_calls : (Except String Unit) → kayo_check_resource_callsOut
abbrev __kayo_req_check_resource_calls {ε : Type} (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String)))))) : KayoBody kayo_check_resource_callsIn kayo_check_resource_callsOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_resource_calls todo mods seen)) fun
    | .ret_check_resource_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_resource_calls (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String)))))) : KayoBody kayo_check_resource_callsIn kayo_check_resource_callsOut Empty (Except String Unit) :=
  KayoBody.finish ((match todo with | [] => (pure (Except.ok ())) | ((name, (c, outer)) :: rest) => (let __k_scrut_0 := (KayoMap.get mods name); (match __k_scrut_0 with | (Option.some «from») => (do let __k_lv_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_instance_params (c).callee («from»).env))); KayoBody.lift (__kayo_fn_resource_args __k_arg_1 (c).args (__kayo_fn_resource_scope outer («from»).env))); (let kinds := __k_lv_2; (do let __k_lv_3 ← (if (KayoMap.contains («from»).items (c).callee) then (pure name) else (pure (KayoMap.getOr («from»).imports (c).callee name))); (let home := __k_lv_3; (let key := (home, ((c).callee, kinds)); (do let __k_lv_7 ← (do let __k_if_5 ← (if (kinds == ([] : List (String × String))) then pure true else (pure (KayoSet.contains seen key))); if __k_if_5 then (pure ([] : List (String × (ElabCall × (List (String × String)))))) else (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_instance_calls home (c).callee kinds mods)); KayoBody.err __k_tr_6)); (let next := __k_lv_7; ((__kayo_req_check_resource_calls (KayoConcat.kConcat rest next) mods (KayoSet.insert seen key)))))))))) | Option.none => ((__kayo_req_check_resource_calls rest mods seen))))) : KayoBody kayo_check_resource_callsIn kayo_check_resource_callsOut String (Except String Unit)) Except.error
def kayo_check_resource_calls_body : kayo_check_resource_callsIn → KayoBody kayo_check_resource_callsIn kayo_check_resource_callsOut Empty kayo_check_resource_callsOut
  | .call_check_resource_calls todo mods seen => do let v ← __kayo_body_check_resource_calls todo mods seen; pure (.ret_check_resource_calls v)
def kayo_check_resource_calls_step (r : kayo_check_resource_callsIn → Outcome kayo_check_resource_callsOut) (s : kayo_check_resource_callsIn) := (kayo_check_resource_calls_body s).run r
theorem kayo_check_resource_calls_fuel_mono : FuelMono (runFuel kayo_check_resource_calls_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_resource_calls_body)
def __kayo_fn_check_resource_calls_fuel (fuel : Nat) (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String)))))) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_resource_calls_step fuel (.call_check_resource_calls todo mods seen) with
  | .ret_check_resource_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_resource_calls := @__kayo_fn_check_resource_calls_fuel
def __kayo_fn_check_resource_calls (todo : (List (String × (ElabCall × (List (String × String)))))) (mods : (KayoMap String ModuleCalls)) (seen : (KayoSet (String × (String × (List (String × String)))))) : Outcome (Except String Unit) := __kayo_fn_check_resource_calls_fuel defaultFuel todo mods seen
end
def __kayo_fn_check_generic_resources (mods : (KayoMap String ModuleCalls)) : Outcome (Except String Unit) :=
  ((let modules := (mods).entries; (do let __k_if_3 ← (do let __k_fl_1 ← (pure modules); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun found m => (if found then pure true else (pure (__kayo_fn_has_resources ((m).snd).env)))) __k_fi_2); if __k_if_3 then (do let __k_arg_10 ← (do let __k_fl_4 ← (pure modules); let __k_fi_5 ← (pure ([] : List (String × (ElabCall × (List (String × String)))))); __k_fl_4.foldlM (fun acc m => (do let __k_b_9 ← (do let __k_fl_6 ← (pure ((m).snd).calls); let __k_fi_7 ← (pure ([] : List (String × (ElabCall × (List (String × String)))))); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let c := __fold_el_1; (pure (__fold_acc_0 ++ [((m).fst, (c, ([] : List (String × String))))])))) __k_fi_7); pure (KayoConcat.kConcat acc __k_b_9))) __k_fi_5); KayoBody.lift (__kayo_fn_check_resource_calls __k_arg_10 mods (KayoSet.empty : KayoSet (String × (String × (List (String × String))))))) else (pure (Except.ok ())))) : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_grammar_inline_token_regexes (ds : (List KGrammarItemDecl)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match ds with | [] => (pure (Except.ok ())) | (d :: rest) => (do let __k_lv_2 ← (do let __k_tr_0 ← (match d with | (KGrammarItemDecl.InlineToken _ _ _ pat) => (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_re_is_valid_token_regex (kayoStrUnescapeLit pat))); if __k_if_1 then (pure (Except.ok ())) else (pure (Except.error "parse-error"))) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlock _ sub)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlockSelf sub)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.ParamNonTermBlock _ _ sub)) => (KayoBody.lift (__kayo_fn_check_grammar_inline_token_regexes sub)) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_grammar_inline_token_regexes rest)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_grammar_rhs_parity (rhs : KGrammarRhs) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match rhs with | (KGrammarRhs.Guarded inner stmts) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_stmts_parity stmts)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_grammar_rhs_parity inner))) | _ => (pure (Except.ok ()))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
termination_by structural rhs
def __kayo_fn_check_grammar_syms_parity (syms : (List KGrammarSym)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match syms with | [] => (pure (Except.ok ())) | (s :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (match s with | (KGrammarSym.TypedCall _ _ args) => (KayoBody.lift (__kayo_fn_check_expr_list_parity args)) | (KGrammarSym.ByteRead _ _ _ (KOptCallArgs.Some args)) => (KayoBody.lift (__kayo_fn_check_expr_list_parity args)) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_grammar_syms_parity rest)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] section
inductive kayo_check_grammar_items_parityIn where
  | call_check_grammar_items_parity (ds : (List KGrammarItemDecl)) (in_nt : Bool)
inductive kayo_check_grammar_items_parityOut where
  | ret_check_grammar_items_parity : (Except String Unit) → kayo_check_grammar_items_parityOut
abbrev __kayo_req_check_grammar_items_parity {ε : Type} (ds : (List KGrammarItemDecl)) (in_nt : Bool) : KayoBody kayo_check_grammar_items_parityIn kayo_check_grammar_items_parityOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_grammar_items_parity ds in_nt)) fun
    | .ret_check_grammar_items_parity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_grammar_items_parity (ds : (List KGrammarItemDecl)) (in_nt : Bool) : KayoBody kayo_check_grammar_items_parityIn kayo_check_grammar_items_parityOut Empty (Except String Unit) :=
  KayoBody.finish ((match ds with | [] => (pure (Except.ok ())) | (d :: rest) => (do let __k_lv_15 ← (do let __k_tr_0 ← (match d with | (KGrammarItemDecl.InlineToken _ _ opt_ty _) => (KayoBody.lift (__kayo_fn_check_opt_type_arity opt_ty)) | (KGrammarItemDecl.RuleEmpty rhs) => (KayoBody.lift (__kayo_fn_check_grammar_rhs_parity rhs)) | (KGrammarItemDecl.RuleLead s syms rhs) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_grammar_syms_parity ([s] ++ syms))); KayoBody.err __k_tr_1); (KayoBody.lift (__kayo_fn_check_grammar_rhs_parity rhs))) | (KGrammarItemDecl.IdentRule _ tail) => (match tail with | (KGrammarIdentTail.NonTermBlock _ sub) | (KGrammarIdentTail.NonTermBlockSelf sub) => (if in_nt then (pure (Except.error "parse-error")) else ((__kayo_req_check_grammar_items_parity sub true))) | (KGrammarIdentTail.ParamNonTermBlock ps _ sub) => (if in_nt then (pure (Except.error "parse-error")) else (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_check_params_arity ps)); KayoBody.err __k_tr_3); ((__kayo_req_check_grammar_items_parity sub true)))) | (KGrammarIdentTail.TypedCallRule _ args syms rhs) => (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_check_expr_list_parity args)); KayoBody.err __k_tr_5); (do let __k_lv_8 ← (do let __k_tr_7 ← (KayoBody.lift (__kayo_fn_check_grammar_syms_parity syms)); KayoBody.err __k_tr_7); (KayoBody.lift (__kayo_fn_check_grammar_rhs_parity rhs)))) | (KGrammarIdentTail.ByteReadRule _ _ opt_args syms rhs) => (do let __k_lv_10 ← (do let __k_tr_9 ← (match opt_args with | (KOptCallArgs.Some args) => (KayoBody.lift (__kayo_fn_check_expr_list_parity args)) | (KOptCallArgs.None ) => (pure (Except.ok ()))); KayoBody.err __k_tr_9); (do let __k_lv_12 ← (do let __k_tr_11 ← (KayoBody.lift (__kayo_fn_check_grammar_syms_parity syms)); KayoBody.err __k_tr_11); (KayoBody.lift (__kayo_fn_check_grammar_rhs_parity rhs)))) | (KGrammarIdentTail.TokCapRule _ syms rhs) | (KGrammarIdentTail.TokVariantRule _ _ syms rhs) | (KGrammarIdentTail.TypedOneRule _ syms rhs) | (KGrammarIdentTail.TypedOptRule _ syms rhs) | (KGrammarIdentTail.TypedMany0Rule _ syms rhs) | (KGrammarIdentTail.TypedMany1Rule _ syms rhs) | (KGrammarIdentTail.TypedSep0Rule _ _ syms rhs) | (KGrammarIdentTail.TypedSep1Rule _ _ syms rhs) | (KGrammarIdentTail.TypedSep0TrailingRule _ _ syms rhs) | (KGrammarIdentTail.TypedSep1TrailingRule _ _ syms rhs) | (KGrammarIdentTail.NonTermRule syms rhs) => (do let __k_lv_14 ← (do let __k_tr_13 ← (KayoBody.lift (__kayo_fn_check_grammar_syms_parity syms)); KayoBody.err __k_tr_13); (KayoBody.lift (__kayo_fn_check_grammar_rhs_parity rhs)))) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_0); ((__kayo_req_check_grammar_items_parity rest in_nt)))) : KayoBody kayo_check_grammar_items_parityIn kayo_check_grammar_items_parityOut String (Except String Unit)) Except.error
def kayo_check_grammar_items_parity_body : kayo_check_grammar_items_parityIn → KayoBody kayo_check_grammar_items_parityIn kayo_check_grammar_items_parityOut Empty kayo_check_grammar_items_parityOut
  | .call_check_grammar_items_parity ds in_nt => do let v ← __kayo_body_check_grammar_items_parity ds in_nt; pure (.ret_check_grammar_items_parity v)
def kayo_check_grammar_items_parity_step (r : kayo_check_grammar_items_parityIn → Outcome kayo_check_grammar_items_parityOut) (s : kayo_check_grammar_items_parityIn) := (kayo_check_grammar_items_parity_body s).run r
theorem kayo_check_grammar_items_parity_fuel_mono : FuelMono (runFuel kayo_check_grammar_items_parity_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_grammar_items_parity_body)
def __kayo_fn_check_grammar_items_parity_fuel (fuel : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_grammar_items_parity_step fuel (.call_check_grammar_items_parity ds in_nt) with
  | .ret_check_grammar_items_parity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_grammar_items_parity := @__kayo_fn_check_grammar_items_parity_fuel
def __kayo_fn_check_grammar_items_parity (ds : (List KGrammarItemDecl)) (in_nt : Bool) : Outcome (Except String Unit) := __kayo_fn_check_grammar_items_parity_fuel defaultFuel ds in_nt
end
def __kayo_fn_check_grammar_nt_headers (ds : (List KGrammarItemDecl)) (g_ast_ty : String) (first : Bool) (seen_nts : (KayoSet String)) : KayoRes (Except String (KayoSet String)) :=
  (match ds with | [] => (pure (Except.ok seen_nts)) | (d :: rest) => (do let __k_lv_0 ← (match d with | (KGrammarItemDecl.IdentRule nt_name (KGrammarIdentTail.NonTermBlock ast_ty _)) | (KGrammarItemDecl.IdentRule nt_name (KGrammarIdentTail.ParamNonTermBlock _ ast_ty _)) => (pure (Option.some (nt_name, ast_ty))) | (KGrammarItemDecl.IdentRule nt_name (KGrammarIdentTail.NonTermBlockSelf _)) => (pure (Option.some (nt_name, nt_name))) | _ => (pure Option.none)); (let opt_hdr := __k_lv_0; (match opt_hdr with | (Option.some (nt_name, ast_ty)) => (if (KayoSet.contains seen_nts nt_name) then (pure (Except.error "duplicate-nonterminal")) else (do let __k_if_1 ← (if first then (pure (ast_ty != g_ast_ty)) else pure false); if __k_if_1 then (pure (Except.error "grammar-start-type-mismatch")) else (KayoLift.kLift (__kayo_fn_check_grammar_nt_headers rest g_ast_ty false (KayoSet.insert seen_nts nt_name))))) | Option.none => (KayoLift.kLift (__kayo_fn_check_grammar_nt_headers rest g_ast_ty first seen_nts))))))
def __kayo_fn_check_qual_ctors_exist (cs : (List KQualCtor)) (declared : (KayoSet String)) : KayoRes (Except String Unit) :=
  (match cs with | [] => (pure (Except.ok ())) | ((KQualCtor.Ctor en vn) :: rest) => (if (!(KayoSet.contains declared (KayoConcat.kConcat (KayoConcat.kConcat en "::") vn))) then (pure (Except.error "unknown-precedence-ctor")) else (KayoLift.kLift (__kayo_fn_check_qual_ctors_exist rest declared))))
def __kayo_fn_check_prec_levels (lvls : (List KPrecLevel)) (declared : (KayoSet String)) : KayoRes (Except String Unit) :=
  kayoFinishErr ((match lvls with | [] => (pure (Except.ok ())) | (lvl :: rest) => (do let __k_lv_0 ← (match lvl with | (KPrecLevel.Left l) | (KPrecLevel.Right l) | (KPrecLevel.NonAssoc l) | (KPrecLevel.Default l) => (pure l)); (let cs := __k_lv_0; (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoLift.kLift (__kayo_fn_check_qual_ctors_exist cs declared)); kayoUnwrapErr __k_tr_1); (KayoLift.kLift (__kayo_fn_check_prec_levels rest declared)))))) : KayoErr String (Except String Unit))
def __kayo_fn_collect_grammar_ctors_rhs (rhs : KGrammarRhs) (acc : (KayoSet String)) : KayoRes (KayoSet String) :=
  (match rhs with | (KGrammarRhs.Ctor en vn _) | (KGrammarRhs.UnitCtor en vn) => (pure (KayoSet.insert acc (KayoConcat.kConcat (KayoConcat.kConcat en "::") vn))) | (KGrammarRhs.BracketVar _) => (pure acc) | (KGrammarRhs.Guarded inner _) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs inner acc)))
termination_by structural rhs
@[expose] section
inductive kayo_collect_grammar_ctorsIn where
  | call_collect_grammar_ctors (ds : (List KGrammarItemDecl)) (acc : (KayoSet String))
inductive kayo_collect_grammar_ctorsOut where
  | ret_collect_grammar_ctors : (KayoSet String) → kayo_collect_grammar_ctorsOut
abbrev __kayo_req_collect_grammar_ctors {ε : Type} (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) : KayoBody kayo_collect_grammar_ctorsIn kayo_collect_grammar_ctorsOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_collect_grammar_ctors ds acc)) fun
    | .ret_collect_grammar_ctors v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_collect_grammar_ctors (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) : KayoBody kayo_collect_grammar_ctorsIn kayo_collect_grammar_ctorsOut Empty (KayoSet String) :=
  (match ds with | [] => (pure acc) | (d :: rest) => (do let __k_lv_0 ← (match d with | (KGrammarItemDecl.RuleEmpty rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarItemDecl.RuleLead _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarItemDecl.IdentRule _ tail) => (match tail with | (KGrammarIdentTail.NonTermBlock _ sub) | (KGrammarIdentTail.NonTermBlockSelf sub) | (KGrammarIdentTail.ParamNonTermBlock _ _ sub) => ((__kayo_req_collect_grammar_ctors sub acc)) | (KGrammarIdentTail.TokCapRule _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarIdentTail.TokVariantRule _ _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarIdentTail.TypedOneRule _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarIdentTail.TypedOptRule _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarIdentTail.TypedMany0Rule _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarIdentTail.TypedMany1Rule _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarIdentTail.TypedSep0Rule _ _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarIdentTail.TypedSep1Rule _ _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarIdentTail.TypedSep0TrailingRule _ _ _ rhs) | (KGrammarIdentTail.TypedSep1TrailingRule _ _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarIdentTail.TypedCallRule _ _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarIdentTail.ByteReadRule _ _ _ _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc)) | (KGrammarIdentTail.NonTermRule _ rhs) => (KayoLift.kLift (__kayo_fn_collect_grammar_ctors_rhs rhs acc))) | _ => (pure acc)); (let acc2 := __k_lv_0; ((__kayo_req_collect_grammar_ctors rest acc2)))))
def kayo_collect_grammar_ctors_body : kayo_collect_grammar_ctorsIn → KayoBody kayo_collect_grammar_ctorsIn kayo_collect_grammar_ctorsOut Empty kayo_collect_grammar_ctorsOut
  | .call_collect_grammar_ctors ds acc => do let v ← __kayo_body_collect_grammar_ctors ds acc; pure (.ret_collect_grammar_ctors v)
def kayo_collect_grammar_ctors_step (r : kayo_collect_grammar_ctorsIn → Outcome kayo_collect_grammar_ctorsOut) (s : kayo_collect_grammar_ctorsIn) := (kayo_collect_grammar_ctors_body s).run r
theorem kayo_collect_grammar_ctors_fuel_mono : FuelMono (runFuel kayo_collect_grammar_ctors_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_collect_grammar_ctors_body)
def __kayo_fn_collect_grammar_ctors_fuel (fuel : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_collect_grammar_ctors_step fuel (.call_collect_grammar_ctors ds acc) with
  | .ret_collect_grammar_ctors v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_collect_grammar_ctors := @__kayo_fn_collect_grammar_ctors_fuel
def __kayo_fn_collect_grammar_ctors (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_collect_grammar_ctors_fuel defaultFuel ds acc
end
def __kayo_fn_check_grammar_prec_items (ds : (List KGrammarItemDecl)) (declared : (KayoSet String)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match ds with | [] => (pure (Except.ok ())) | (d :: rest) => (do let __k_lv_2 ← (do let __k_tr_0 ← (match d with | (KGrammarItemDecl.Precedence lvls) => (KayoLift.kLift (__kayo_fn_check_prec_levels lvls declared)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlock _ sub)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlockSelf sub)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.ParamNonTermBlock _ _ sub)) => (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_collect_grammar_ctors sub (KayoSet.empty : KayoSet String))); (let sub_ctors := __k_lv_1; (KayoBody.lift (__kayo_fn_check_grammar_prec_items sub sub_ctors)))) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_grammar_prec_items rest declared)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_guard (r : KGrammarRhs) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match r with | (KGrammarRhs.Guarded inner ss) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_stmts_block ss)); KayoBody.lift (__kayo_fn_check_block __k_arg_1 env)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_guard inner env))) | _ => (pure (Except.ok ()))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
termination_by structural r
def __kayo_fn_check_hook_items_parity (hs : (List KHookItem)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match hs with | [] => (pure (Except.ok ())) | (h :: rest) => (do let __k_lv_3 ← (do let __k_tr_0 ← (match h with | (KHookItem.FnSig _ _ ps rt) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_params_arity ps)); KayoBody.err __k_tr_1); (KayoBody.lift (__kayo_fn_check_builtin_type_arities [rt]))) | (KHookItem.Law ld) => (KayoBody.lift (__kayo_fn_check_law_parity ld))); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_hook_items_parity rest)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_pub_names (items : (List KTopItem)) : KayoRes (List String) :=
  (match items with | [] => (pure ([] : List String)) | ((KTopItem.Pub d) :: rest) => (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_top_item_name d)); (match __k_scrut_0 with | (Option.some n) => (do let __k_b_1 ← (KayoLift.kLift (__kayo_fn_pub_names rest)); pure ([n] ++ __k_b_1)) | Option.none => (KayoLift.kLift (__kayo_fn_pub_names rest)))) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_pub_names rest)))
def __kayo_fn_reexported_names (items : (List KTopItem)) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc it => (match it with | (KTopItem.Pub (KTopItem.Import _ ids)) => (pure (acc ++ (__kayo_fn_id_list_vec ids))) | _ => (pure acc))) __k_fi_1) : Id (List String))
def __kayo_fn_module_pub_names (name : String) (mods : (List (String × KProgram))) : KayoRes (Option (List String)) :=
  (match mods with | [] => (pure Option.none) | ((m, prog) :: rest) => (if (m == name) then (do let __k_arg_1 ← (do let __k_a_0 ← (KayoLift.kLift (__kayo_fn_pub_names (__kayo_fn_program_items prog))); pure (__k_a_0 ++ (__kayo_fn_reexported_names (__kayo_fn_program_items prog)))); pure (Option.some __k_arg_1)) else (KayoLift.kLift (__kayo_fn_module_pub_names name rest))))
@[expose] def __kayo_fn_check_imports_visible (items : (List KTopItem)) (mods : (List (String × KProgram))) : KayoRes (Except String Unit) :=
  kayoFinishErr ((do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev it => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); kayoUnwrapErr __k_tr_2); (do let __k_lv_5 ← (do let __k_tr_4 ← (match it with | (KTopItem.Pub (KTopItem.Import _ ids)) | (KTopItem.Pub (KTopItem.ImportPkg _ _ ids)) => (if ((UInt64.ofNat ((__kayo_fn_id_list_vec ids)).length) == (0 : UInt64)) then (pure (Except.error "empty-pub-import")) else (pure (Except.ok ()))) | _ => (pure (Except.ok ()))); kayoUnwrapErr __k_tr_4); (match it with | (KTopItem.Import m ids) | (KTopItem.Pub (KTopItem.Import m ids)) => (do let __k_scrut_6 ← (KayoLift.kLift (__kayo_fn_module_pub_names m mods)); (match __k_scrut_6 with | (Option.some pubs) => (do let __k_if_8 ← (do let __k_nb_7 ← (KayoLift.kLift (__kayo_fn_all_listed (__kayo_fn_id_list_vec ids) pubs)); pure (!__k_nb_7)); if __k_if_8 then (pure (Except.error "private-import")) else (pure (Except.ok ()))) | Option.none => (pure (Except.ok ())))) | _ => (pure (Except.ok ())))))) __k_fi_1) : KayoErr String (Except String Unit))
def __kayo_fn_check_law_domain (m : String) (dom : String) (env : CheckEnv) : KayoRes (Except String Unit) :=
  kayoFinishErr ((do let __k_lv_1 ← (do let __k_tr_0 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "machine:" m) env)); kayoUnwrapErr __k_tr_0); (if (!(KayoSet.contains (env).declared_machines m)) then (pure (Except.error "unknown-law-machine")) else (do let __k_if_3 ← (do let __k_sc_2 ← (if (dom != "steps") then (pure (dom != "runs")) else pure false); if __k_sc_2 then (pure (dom != "traces")) else pure false); if __k_if_3 then (pure (Except.error "invalid-law-domain")) else (pure (Except.ok ()))))) : KayoErr String (Except String Unit))
def __kayo_fn_machine_law_scope (mname : String) (env : CheckEnv) : KayoRes CheckEnv :=
  (do let __k_arg_5 ← (do let __k_fl_0 ← (pure (KayoMap.getOr (env).generics mname ([] : List KGenericParam))); let __k_fi_1 ← (pure ([] : List KGenericParam)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_if_4 ← (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_fn_v2_param_min p)); pure (__k_cmp_3 != Option.none)); if __k_if_4 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); KayoLift.kLift (__kayo_fn_with_const_params __k_arg_5 env))
def __kayo_fn_check_law_decl (ld : KLawDecl) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_law_parts ld)); (let __k_p1_12 := (__k_lv_0).1; let __k_p2_13 := (__k_lv_0).2; (let body := __k_p2_13; (let «at» := (__kayo_fn_placed env false false true); (do let __k_lv_10 ← (do let __k_tr_2 ← (match body with | (KLawBody.Expr _) => (pure (Except.ok «at»)) | (KLawBody.ForallVals ps _) => (KayoBody.lift (__kayo_fn_param_scope ps «at»)) | (KLawBody.ForallSlice es m dom _) => (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoLift.kLift (__kayo_fn_check_law_domain m dom env)); KayoBody.err __k_tr_3); (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_machine_law_scope m «at»)); KayoBody.lift (__kayo_fn_pattern_scope (KPat.List es) __k_arg_5))) | (KLawBody.ForallSliceInst _ m ts dom _) => (do let __k_lv_7 ← (do let __k_tr_6 ← (KayoLift.kLift (__kayo_fn_check_law_domain m dom env)); KayoBody.err __k_tr_6); (do let __k_lv_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_visible_args (KayoMap.getOr (env).generics m ([] : List KGenericParam)) (__kayo_fn_type_list_vec ts) env)); KayoBody.err __k_tr_8); (pure (Except.error "type-mismatch"))))); KayoBody.err __k_tr_2); (let scope := __k_lv_10; (do let __k_arg_11 ← (KayoLift.kLift (__kayo_fn_law_pred body)); KayoBody.lift (__kayo_fn_check_expr __k_arg_11 scope)))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_member_laws (items : (List KTopItem)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_5 ← (do let __k_arg_4 ← (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ([] : List KTopItem)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_if_3 ← (match it with | (KTopItem.LawGroup _ _ _) | (KTopItem.Abi _ _ _) => (pure true) | _ => (pure false)); if __k_if_3 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); pure (__kayo_fn_v2_all_laws __k_arg_4)); (let laws := __k_lv_5; (do let __k_fl_6 ← (pure laws); let __k_fi_7 ← (pure (Except.ok ())); __k_fl_6.foldlM (fun prev l => (do let __k_lv_9 ← (do let __k_tr_8 ← (pure prev); KayoBody.err __k_tr_8); (KayoBody.lift (__kayo_fn_check_law_decl l env)))) __k_fi_7))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_tests_static (tests : (List KTestDecl)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure tests); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev t => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (do let __k_lv_4 ← (pure t); (match __k_lv_4 with | KTestDecl.Test __k_cv_5 __k_cv_6 __k_cv_7 => (let body := __k_cv_7; (KayoBody.lift (__kayo_fn_check_block body (__kayo_fn_placed env false false true)))))))) __k_fi_1) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_variant_is_terminal (v : KVariantDecl) : Bool :=
  Id.run ((match v with | (KVariantDecl.TermUnit _) | (KVariantDecl.TermTuple _ _) | (KVariantDecl.TermStruct _ _) => (pure true) | _ => (pure false)) : Id Bool)
@[expose] def __kayo_fn_variant_name (v : KVariantDecl) : String :=
  (match v with | (KVariantDecl.Unit n) => n | (KVariantDecl.Tuple n _) => n | (KVariantDecl.Struct n _) => n | (KVariantDecl.TermUnit n) => n | (KVariantDecl.TermTuple n _) => n | (KVariantDecl.TermStruct n _) => n)
def __kayo_fn_collect_terminal_states (vs : (List KVariantDecl)) (acc : (KayoSet String)) : KayoRes (KayoSet String) :=
  (match vs with | [] => (pure acc) | (v :: rest) => (do let __k_lv_0 ← (if (__kayo_fn_variant_is_terminal v) then (pure (KayoSet.insert acc (__kayo_fn_variant_name v))) else (pure acc)); (let acc2 := __k_lv_0; (KayoLift.kLift (__kayo_fn_collect_terminal_states rest acc2)))))
def __kayo_fn_check_pool_type (ty : KType) (env : CheckEnv) (enabled : Bool) : (Except String Unit) :=
  Id.run ((if (!enabled) then (pure (Except.ok ())) else (match ty with | (KType.Generic "Pool" ts) => (let __k_scrut_0 := (__kayo_fn_type_list_vec ts); (match __k_scrut_0 with | [(KType.Named mn)] => (if (KayoSet.contains (env).declared_machines mn) then (pure (Except.ok ())) else (pure (Except.error "unknown-pool-machine"))) | _ => (pure (Except.error "unknown-pool-machine")))) | _ => (pure (Except.ok ())))) : Id (Except String Unit))
@[expose] section
inductive kayo_expand_tapes_guardedIn where
  | call_expand_tapes_guarded (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String))
inductive kayo_expand_tapes_guardedOut where
  | ret_expand_tapes_guarded : (Except String (KayoMap String (Bool × KType))) → kayo_expand_tapes_guardedOut
abbrev __kayo_req_expand_tapes_guarded {ε : Type} (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) : KayoBody kayo_expand_tapes_guardedIn kayo_expand_tapes_guardedOut ε (Except String (KayoMap String (Bool × KType))) :=
  KayoBody.bind (KayoBody.request (.call_expand_tapes_guarded ts env acc check_pools visiting)) fun
    | .ret_expand_tapes_guarded v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_expand_tapes_guarded (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) : KayoBody kayo_expand_tapes_guardedIn kayo_expand_tapes_guardedOut Empty (Except String (KayoMap String (Bool × KType))) :=
  KayoBody.finish ((match ts with | [] => (pure (Except.ok acc)) | (t :: rest) => (do let __k_lv_10 ← (do let __k_tr_0 ← (match t with | (KTapeDecl.Rw n ty) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_visible_types [ty] env)); KayoBody.err __k_tr_1); (do let __k_lv_4 ← (do let __k_tr_3 ← (pure (__kayo_fn_check_pool_type ty env check_pools)); KayoBody.err __k_tr_3); (if (KayoMap.contains acc n) then (pure (Except.ok acc)) else (pure (Except.ok (KayoMap.insert acc n (false, ty))))))) | (KTapeDecl.Ro n ty) => (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_visible_types [ty] env)); KayoBody.err __k_tr_5); (do let __k_lv_8 ← (do let __k_tr_7 ← (pure (__kayo_fn_check_pool_type ty env check_pools)); KayoBody.err __k_tr_7); (if (KayoMap.contains acc n) then (pure (Except.ok acc)) else (pure (Except.ok (KayoMap.insert acc n (true, ty))))))) | (KTapeDecl.Spread g) => (if (KayoMap.contains (env).private_items (KayoConcat.kConcat "tapes:" g)) then (pure (Except.error "private-import")) else (do let __k_if_9 ← (if (KayoSet.contains (env).seen_tapes_groups g) then (pure (!(KayoSet.contains visiting g))) else pure false); if __k_if_9 then ((__kayo_req_expand_tapes_guarded (KayoMap.getOr (env).tapes_groups g ([] : List KTapeDecl)) env acc check_pools (KayoSet.insert visiting g))) else (pure (Except.ok acc))))); KayoBody.err __k_tr_0); (let acc2 := __k_lv_10; ((__kayo_req_expand_tapes_guarded rest env acc2 check_pools visiting))))) : KayoBody kayo_expand_tapes_guardedIn kayo_expand_tapes_guardedOut String (Except String (KayoMap String (Bool × KType)))) Except.error
def kayo_expand_tapes_guarded_body : kayo_expand_tapes_guardedIn → KayoBody kayo_expand_tapes_guardedIn kayo_expand_tapes_guardedOut Empty kayo_expand_tapes_guardedOut
  | .call_expand_tapes_guarded ts env acc check_pools visiting => do let v ← __kayo_body_expand_tapes_guarded ts env acc check_pools visiting; pure (.ret_expand_tapes_guarded v)
def kayo_expand_tapes_guarded_step (r : kayo_expand_tapes_guardedIn → Outcome kayo_expand_tapes_guardedOut) (s : kayo_expand_tapes_guardedIn) := (kayo_expand_tapes_guarded_body s).run r
theorem kayo_expand_tapes_guarded_fuel_mono : FuelMono (runFuel kayo_expand_tapes_guarded_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_expand_tapes_guarded_body)
def __kayo_fn_expand_tapes_guarded_fuel (fuel : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) : Outcome (Except String (KayoMap String (Bool × KType))) := do
  match ← runFuel kayo_expand_tapes_guarded_step fuel (.call_expand_tapes_guarded ts env acc check_pools visiting) with
  | .ret_expand_tapes_guarded v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_expand_tapes_guarded := @__kayo_fn_expand_tapes_guarded_fuel
def __kayo_fn_expand_tapes_guarded (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) : Outcome (Except String (KayoMap String (Bool × KType))) := __kayo_fn_expand_tapes_guarded_fuel defaultFuel ts env acc check_pools visiting
end
def __kayo_fn_expand_tapes (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) : Outcome (Except String (KayoMap String (Bool × KType))) :=
  ((KayoBody.lift (__kayo_fn_expand_tapes_guarded ts env acc check_pools (KayoSet.empty : KayoSet String))) : KayoBody Unit Unit Empty (Except String (KayoMap String (Bool × KType)))).run (fun _ => .timeout)
def __kayo_fn_visible_fields (fs : (List KFieldDecl)) (env : CheckEnv) : Outcome (Except String Unit) :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let field := __fold_el_1; (do let __k_e_3 ← (match field with | (KFieldDecl.Field _ t) => (pure t)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); (let ts := __k_lv_4; (KayoBody.lift (__kayo_fn_visible_types ts env)))) : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_visible_variants (vs : (List KVariantDecl)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match vs with | [] => (pure (Except.ok ())) | (v :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (match v with | (KVariantDecl.Struct _ fs) | (KVariantDecl.TermStruct _ fs) => (KayoBody.lift (__kayo_fn_visible_fields fs env)) | (KVariantDecl.Tuple _ ts) | (KVariantDecl.TermTuple _ ts) => (KayoBody.lift (__kayo_fn_visible_types (__kayo_fn_type_list_vec ts) env)) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_visible_variants rest env)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_machine_items_pass1 (items : (List KMachineItem)) (env : CheckEnv) (tps : (KayoMap String (Bool × KType))) (sts : (List String)) (terminals : (KayoSet String)) (saw_states : Bool) : Outcome (Except String ((KayoMap String (Bool × KType)) × ((List String) × (KayoSet String)))) :=
  (KayoBody.finish ((match items with | [] => (pure (Except.ok (tps, (sts, terminals)))) | (it :: rest) => (match it with | (KMachineItem.Tapes ts) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_expand_tapes ts env tps true)); KayoBody.err __k_tr_0); (let t2 := __k_lv_1; (KayoBody.lift (__kayo_fn_check_machine_items_pass1 rest env t2 sts terminals saw_states)))) | (KMachineItem.States vs_l) => (if saw_states then (pure (Except.error "duplicate-states-block")) else (let vs := vs_l; (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_visible_variants vs env)); KayoBody.err __k_tr_3); (do let __k_lv_8 ← (do let __k_fl_5 ← (pure vs); let __k_fi_6 ← (pure ([] : List String)); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (pure (__fold_acc_0 ++ [(__kayo_fn_variant_name v)])))) __k_fi_6); (let st_names := __k_lv_8; (do let __k_lv_9 ← (KayoLift.kLift (__kayo_fn_collect_terminal_states vs terminals)); (let terms := __k_lv_9; (KayoBody.lift (__kayo_fn_check_machine_items_pass1 rest env tps st_names terms true))))))))) | _ => (KayoBody.lift (__kayo_fn_check_machine_items_pass1 rest env tps sts terminals saw_states)))) : KayoBody Unit Unit String (Except String ((KayoMap String (Bool × KType)) × ((List String) × (KayoSet String))))) Except.error : KayoBody Unit Unit Empty (Except String ((KayoMap String (Bool × KType)) × ((List String) × (KayoSet String))))).run (fun _ => .timeout)
def __kayo_fn_check_params_shadow_tapes (ps : (List KParam)) (tps : (KayoMap String (Bool × KType))) : KayoRes (Except String Unit) :=
  (match ps with | [] => (pure (Except.ok ())) | ((KParam.Param n _) :: rest) => (if (KayoMap.contains tps n) then (pure (Except.error "shadowed-tape")) else (KayoLift.kLift (__kayo_fn_check_params_shadow_tapes rest tps))))
def __kayo_fn_check_rule_diffs (ds : (List KTapeDiff)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match ds with | [] => (pure (Except.ok ())) | ((KTapeDiff.Read n _) :: rest) => (if (KayoMap.contains tps n) then (KayoBody.lift (__kayo_fn_check_rule_diffs rest tps env)) else (pure (Except.error "unknown-tape"))) | ((KTapeDiff.Write n _ rhs) :: rest) => (let __k_scrut_0 := (KayoMap.get tps n); (match __k_scrut_0 with | Option.none => (pure (Except.error "unknown-tape")) | (Option.some (true, _)) => (pure (Except.error "readonly-tape-mutation")) | (Option.some (false, _)) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_expr rhs env)); KayoBody.err __k_tr_1); (KayoBody.lift (__kayo_fn_check_rule_diffs rest tps env)))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_target_states (ts : (List String)) (declared : (List String)) : KayoRes (Except String Unit) :=
  (match ts with | [] => (pure (Except.ok ())) | (s :: rest) => (do let __k_if_1 ← (do let __k_nb_0 ← (KayoLift.kLift (__kayo_fn_list_contains_str declared s)); pure (!__k_nb_0)); if __k_if_1 then (pure (Except.error "unknown-machine-state")) else (KayoLift.kLift (__kayo_fn_check_target_states rest declared))))
def __kayo_fn_state_pat_name (sp : KStatePat) : KayoRes String :=
  (match sp with | (KStatePat.Unit n) | (KStatePat.Tuple n _) | (KStatePat.Struct n _) => (pure n))
def __kayo_fn_check_rule_states (trans : (Option (KStatePat × KStateExpr))) (sts : (List String)) (terminals : (KayoSet String)) : KayoRes (Except String Unit) :=
  (let __k_scrut_0 := ((sts == ([] : List String)), trans); (match __k_scrut_0 with | (false, Option.none) => (pure (Except.error "missing-state-transition")) | (true, (Option.some _)) => (pure (Except.error "state-transition-on-stateless-machine")) | (true, Option.none) => (pure (Except.ok ())) | (false, (Option.some («from», «to»))) => (do let __k_if_3 ← (do let __k_nb_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_state_pat_name «from»)); KayoLift.kLift (__kayo_fn_list_contains_str sts __k_arg_1)); pure (!__k_nb_2)); if __k_if_3 then (pure (Except.error "unknown-machine-state")) else (do let __k_if_5 ← (do let __k_e_4 ← (KayoLift.kLift (__kayo_fn_state_pat_name «from»)); pure (KayoSet.contains terminals __k_e_4)); if __k_if_5 then (pure (Except.error "transition-from-terminal-state")) else (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_state_targets «to»)); KayoLift.kLift (__kayo_fn_check_target_states __k_arg_6 sts))))))
def __kayo_fn_has_result (b : KBlock) : KayoRes Bool :=
  (match b with | (KBlock.Empty ) => (pure false) | (KBlock.Tail _) | (KBlock.ExprSeq _ _) => (pure true) | (KBlock.StmtSeq _ rest) => (KayoLift.kLift (__kayo_fn_has_result rest)))
termination_by structural b
def __kayo_fn_check_rule (rd : KRuleDecl) (tps : (KayoMap String (Bool × KType))) (sts : (List String)) (terminals : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (match rd with | (KRuleDecl.Rule _ ops ret body wh) => (pure (ops, (ret, (body, wh)))) | (KRuleDecl.Pure _ ops ret e) => (pure (ops, (ret, ((KRuleBody.Plain ([] : List KTapeDiff)), (Option.some (KBlock.Tail e))))))); (let __k_p1_36 := (__k_lv_0).1; let __k_p2_37 := (__k_lv_0).2; (let ops := __k_p1_36; (let __k_p1_38 := (__k_p2_37).1; let __k_p2_39 := (__k_p2_37).2; (let ret := __k_p1_38; (let __k_p1_40 := (__k_p2_39).1; let __k_p2_41 := (__k_p2_39).2; (let body := __k_p1_40; (let wh := __k_p2_41; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_rule_params_vec ops)); (let ps := __k_lv_1; (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_rule_body_diffs body)); (let diffs := __k_lv_2; (do let __k_lv_5 ← (do let __k_tr_3 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_rule_body_trans body)); KayoLift.kLift (__kayo_fn_check_rule_states __k_arg_4 sts terminals)); KayoBody.err __k_tr_3); (do let __k_lv_7 ← (do let __k_tr_6 ← (KayoLift.kLift (__kayo_fn_check_params_shadow_tapes ps tps)); KayoBody.err __k_tr_6); (do let __k_lv_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_param_scope ps env)); KayoBody.err __k_tr_8); (let args := __k_lv_9; (do let __k_lv_11 ← (do let __k_tr_10 ← (match ret with | (Option.some t) => (KayoBody.lift (__kayo_fn_visible_types [t] env)) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_10); (do let __k_lv_14 ← (do let __k_scrut_12 ← (KayoLift.kLift (__kayo_fn_rule_body_trans body)); (match __k_scrut_12 with | (Option.some (p, _)) => (do let __k_tr_13 ← (KayoBody.lift (__kayo_fn_state_scope_m5check p args)); KayoBody.err __k_tr_13) | Option.none => (pure args))); (let «at» := __k_lv_14; (do let __k_lv_22 ← (do let __k_tr_15 ← (do let __k_if_21 ← (do let __k_arg_20 ← (do let __k_fl_16 ← (pure diffs); let __k_fi_17 ← (pure ([] : List String)); __k_fl_16.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_e_19 ← (match d with | (KTapeDiff.Read n _) | (KTapeDiff.Write n _ _) => (pure n)); pure (__fold_acc_0 ++ [__k_e_19])))) __k_fi_17); KayoLift.kLift (__kayo_fn_has_dup_str __k_arg_20 (KayoSet.empty : KayoSet String))); if __k_if_21 then (pure (Except.error "duplicate-tape-diff")) else (pure (Except.ok ()))); KayoBody.err __k_tr_15); (do let __k_lv_28 ← (do let __k_tr_23 ← (do let __k_fl_24 ← (pure diffs); let __k_fi_25 ← (pure (Except.ok «at»)); __k_fl_24.foldlM (fun prev d => (match d with | (KTapeDiff.Read _ p) | (KTapeDiff.Write _ p _) => (do let __k_arg_27 ← (do let __k_tr_26 ← (pure prev); KayoBody.err __k_tr_26); KayoBody.lift (__kayo_fn_pattern_scope p __k_arg_27)))) __k_fi_25); KayoBody.err __k_tr_23); (let head := __k_lv_28; (do let __k_lv_30 ← (match wh with | (Option.some b) => (do let __k_tr_29 ← (KayoBody.lift (__kayo_fn_check_stmts b head)); KayoBody.err __k_tr_29) | Option.none => (pure head)); (let scope := __k_lv_30; (do let __k_lv_32 ← (do let __k_tr_31 ← (KayoBody.lift (__kayo_fn_check_rule_diffs diffs tps scope)); KayoBody.err __k_tr_31); (match wh with | (Option.some b) => (do let __k_if_33 ← (if (ret == Option.none) then (KayoLift.kLift (__kayo_fn_has_result b)) else pure false); if __k_if_33 then (pure (Except.error "rule-return-without-type")) else (do let __k_if_35 ← (do let __k_cmp_34 ← (KayoLift.kLift (__kayo_checked_block_emits b)); pure (decide (__k_cmp_34 > (1 : Int)))); if __k_if_35 then (pure (Except.error "multiple-emits-per-rule")) else (pure (Except.ok ())))) | Option.none => (pure (Except.ok ())))))))))))))))))))))))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_rule_name (r : KRuleDecl) : KayoRes String :=
  (match r with | (KRuleDecl.Rule n _ _ _ _) | (KRuleDecl.Pure n _ _ _) => (pure n))
def __kayo_fn_check_machine_rules (items : (List KMachineItem)) (tps : (KayoMap String (Bool × KType))) (sts : (List String)) (terminals : (KayoSet String)) (names : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match items with | [] => (pure (Except.ok ())) | ((KMachineItem.Rule rd) :: rest) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_v2_rule_name rd)); (let name := __k_lv_0; (if (KayoSet.contains names name) then (pure (Except.error "shadowed-rule")) else (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_rule rd tps sts terminals env)); KayoBody.err __k_tr_1); (KayoBody.lift (__kayo_fn_check_machine_rules rest tps sts terminals (KayoSet.insert names name) env)))))) | (_ :: rest) => (KayoBody.lift (__kayo_fn_check_machine_rules rest tps sts terminals names env))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_variant_types_m5check (vs : (List KVariantDecl)) : KayoRes (List KType) :=
  (do let __k_fl_0 ← (pure vs); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun acc v => (do let __k_b_2 ← (match v with | (KVariantDecl.Tuple _ ts) | (KVariantDecl.TermTuple _ ts) => (pure (__kayo_fn_type_list_vec ts)) | (KVariantDecl.Struct _ fs) | (KVariantDecl.TermStruct _ fs) => (pure (__kayo_fn_field_types fs)) | (KVariantDecl.Unit _) | (KVariantDecl.TermUnit _) => (pure ([] : List KType))); pure (KayoConcat.kConcat acc __k_b_2))) __k_fi_1)
def __kayo_fn_machine_item_types (items : (List KMachineItem)) : KayoRes (List KType) :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun acc i => (do let __k_b_3 ← (match i with | (KMachineItem.States vs) => (KayoLift.kLift (__kayo_fn_variant_types_m5check vs)) | (KMachineItem.Rule (KRuleDecl.Rule _ ps _ _ _)) | (KMachineItem.Rule (KRuleDecl.Pure _ ps _ _)) => (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_rule_params_vec ps)); pure (__kayo_fn_all_params __k_arg_2)) | (KMachineItem.Tapes _) => (pure ([] : List KType))); pure (KayoConcat.kConcat acc __k_b_3))) __k_fi_1)
def __kayo_fn_v2_opt_type (t : (Option KType)) (acc : (List KType)) : (List KType) :=
  Id.run ((match t with | (Option.some x) => (pure (acc ++ [x])) | Option.none => (pure acc)) : Id (List KType))
def __kayo_fn_check_machine_decl (md : KMachineDecl) (outer : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); (let __k_p1_52 := (__k_lv_0).1; let __k_p2_53 := (__k_lv_0).2; (let gps := __k_p1_52; (let ifaces := __k_p2_53; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_with_const_params gps outer)); (let env := __k_lv_1; (do let __k_lv_7 ← (do let __k_tr_2 ← (do let __k_fl_3 ← (pure ifaces); let __k_fi_4 ← (pure (Except.ok ())); __k_fl_3.foldlM (fun prev a => (do let __k_lv_6 ← (do let __k_tr_5 ← (pure prev); KayoBody.err __k_tr_5); (KayoLift.kLift (__kayo_fn_check_abi_args a env)))) __k_fi_4); KayoBody.err __k_tr_2); (do let __k_lv_8 ← (pure md); (match __k_lv_8 with | KMachineDecl.Machine __k_cv_47 __k_cv_48 __k_cv_49 __k_cv_50 __k_cv_51 => (let sees := __k_cv_49; (let event := __k_cv_50; (let items := __k_cv_51; (do let __k_lv_10 ← (do let __k_tr_9 ← (match event with | (Option.some ty) => (KayoBody.lift (__kayo_fn_visible_types [ty] env)) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_9); (do let __k_lv_11 ← (match sees with | (Option.some hs) => (pure (__kayo_fn_id_list_vec hs)) | Option.none => (pure ([] : List String))); (let hooks := __k_lv_11; (do let __k_lv_17 ← (do let __k_tr_12 ← (do let __k_fl_13 ← (pure hooks); let __k_fi_14 ← (pure (Except.ok ())); __k_fl_13.foldlM (fun prev name => (do let __k_lv_16 ← (do let __k_tr_15 ← (pure prev); KayoBody.err __k_tr_15); (pure (__kayo_fn_visible_item (KayoConcat.kConcat "hook:" name) env)))) __k_fi_14); KayoBody.err __k_tr_12); (do let __k_lv_19 ← (do let __k_tr_18 ← (KayoBody.lift (__kayo_fn_check_machine_items_pass1 items env (KayoMap.empty : KayoMap String (Bool × KType)) ([] : List String) (KayoSet.empty : KayoSet String) false)); KayoBody.err __k_tr_18); (let __k_p1_37 := (__k_lv_19).1; let __k_p2_38 := (__k_lv_19).2; (let tps := __k_p1_37; (let __k_p1_39 := (__k_p2_38).1; let __k_p2_40 := (__k_p2_38).2; (let sts := __k_p1_39; (let terminals := __k_p2_40; (do let __k_lv_28 ← (do let __k_tr_20 ← (do let __k_arg_27 ← (do let __k_a_24 ← (do let __k_fl_21 ← (pure (tps).entries); let __k_fi_22 ← (pure ([] : List KType)); __k_fl_21.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (pure (__fold_acc_0 ++ [((e).snd).snd])))) __k_fi_22); let __k_b_26 ← (do let __k_arg_25 ← (KayoLift.kLift (__kayo_fn_machine_item_types items)); pure (__kayo_fn_v2_opt_type event __k_arg_25)); pure (KayoConcat.kConcat __k_a_24 __k_b_26)); KayoBody.lift (__kayo_fn_check_pool_members __k_arg_27 env)); KayoBody.err __k_tr_20); (do let __k_lv_32 ← (do let __k_sf_31 ← (do let __k_fl_29 ← (pure hooks); let __k_fi_30 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_29.foldlM (fun acc h => (pure (KayoSet.insert acc h))) __k_fi_30); pure ({ in_world1 := true, in_rule := true, has_emits := (event != Option.none), hooks := __k_sf_31 } : Place)); (let place := __k_lv_32; (do let __k_lv_36 ← (do let __k_fl_33 ← (pure (tps).entries); let __k_fi_34 ← (pure ([] : List String)); __k_fl_33.foldlM (fun __fold_acc_2 __fold_el_3 => (let e := __fold_el_3; (pure (__fold_acc_2 ++ [(e).fst])))) __k_fi_34); (let names := __k_lv_36; (KayoBody.lift (__kayo_fn_check_machine_rules items tps sts terminals (KayoSet.empty : KayoSet String) ({ (__kayo_fn_bind_names names env) with place := place } : CheckEnv))))))))))))))))))))) | _ => (match __k_lv_8 with | KMachineDecl.Typed __k_cv_41 __k_cv_42 __k_cv_43 __k_cv_44 __k_cv_45 __k_cv_46 => (let sees := __k_cv_44; (let event := __k_cv_45; (let items := __k_cv_46; (do let __k_lv_10 ← (do let __k_tr_9 ← (match event with | (Option.some ty) => (KayoBody.lift (__kayo_fn_visible_types [ty] env)) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_9); (do let __k_lv_11 ← (match sees with | (Option.some hs) => (pure (__kayo_fn_id_list_vec hs)) | Option.none => (pure ([] : List String))); (let hooks := __k_lv_11; (do let __k_lv_17 ← (do let __k_tr_12 ← (do let __k_fl_13 ← (pure hooks); let __k_fi_14 ← (pure (Except.ok ())); __k_fl_13.foldlM (fun prev name => (do let __k_lv_16 ← (do let __k_tr_15 ← (pure prev); KayoBody.err __k_tr_15); (pure (__kayo_fn_visible_item (KayoConcat.kConcat "hook:" name) env)))) __k_fi_14); KayoBody.err __k_tr_12); (do let __k_lv_19 ← (do let __k_tr_18 ← (KayoBody.lift (__kayo_fn_check_machine_items_pass1 items env (KayoMap.empty : KayoMap String (Bool × KType)) ([] : List String) (KayoSet.empty : KayoSet String) false)); KayoBody.err __k_tr_18); (let __k_p1_37 := (__k_lv_19).1; let __k_p2_38 := (__k_lv_19).2; (let tps := __k_p1_37; (let __k_p1_39 := (__k_p2_38).1; let __k_p2_40 := (__k_p2_38).2; (let sts := __k_p1_39; (let terminals := __k_p2_40; (do let __k_lv_28 ← (do let __k_tr_20 ← (do let __k_arg_27 ← (do let __k_a_24 ← (do let __k_fl_21 ← (pure (tps).entries); let __k_fi_22 ← (pure ([] : List KType)); __k_fl_21.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (pure (__fold_acc_0 ++ [((e).snd).snd])))) __k_fi_22); let __k_b_26 ← (do let __k_arg_25 ← (KayoLift.kLift (__kayo_fn_machine_item_types items)); pure (__kayo_fn_v2_opt_type event __k_arg_25)); pure (KayoConcat.kConcat __k_a_24 __k_b_26)); KayoBody.lift (__kayo_fn_check_pool_members __k_arg_27 env)); KayoBody.err __k_tr_20); (do let __k_lv_32 ← (do let __k_sf_31 ← (do let __k_fl_29 ← (pure hooks); let __k_fi_30 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_29.foldlM (fun acc h => (pure (KayoSet.insert acc h))) __k_fi_30); pure ({ in_world1 := true, in_rule := true, has_emits := (event != Option.none), hooks := __k_sf_31 } : Place)); (let place := __k_lv_32; (do let __k_lv_36 ← (do let __k_fl_33 ← (pure (tps).entries); let __k_fi_34 ← (pure ([] : List String)); __k_fl_33.foldlM (fun __fold_acc_2 __fold_el_3 => (let e := __fold_el_3; (pure (__fold_acc_2 ++ [(e).fst])))) __k_fi_34); (let names := __k_lv_36; (KayoBody.lift (__kayo_fn_check_machine_rules items tps sts terminals (KayoSet.empty : KayoSet String) ({ (__kayo_fn_bind_names names env) with place := place } : CheckEnv))))))))))))))))))))) | _ => (KayoLift.kRefuse "let-pattern-mismatch"))))))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_grammar_sym_binders (sym : KGrammarSym) (acc : (List String)) : KayoRes (List String) :=
  (match sym with | (KGrammarSym.NonTerm v) | (KGrammarSym.TokCap _ v) | (KGrammarSym.TypedOne v _) | (KGrammarSym.TypedOpt v _) | (KGrammarSym.TypedMany0 v _) | (KGrammarSym.TypedMany1 v _) | (KGrammarSym.TypedSep0 v _ _) | (KGrammarSym.TypedSep1 v _ _) | (KGrammarSym.TypedSep0Trailing v _ _) | (KGrammarSym.TypedSep1Trailing v _ _) | (KGrammarSym.TypedCall v _ _) | (KGrammarSym.ByteRead v _ _ _) => (pure (acc ++ [v])) | (KGrammarSym.TokVariant _ _ vs) => (pure (acc ++ (__kayo_fn_id_list_vec vs))) | (KGrammarSym.Lit _) => (pure acc))
def __kayo_fn_check_production (syms : (List KGrammarSym)) (r : KGrammarRhs) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_9 ← (do let __k_tr_0 ← (do let __k_fl_1 ← (pure syms); let __k_fi_2 ← (pure (Except.ok env)); __k_fl_1.foldlM (fun prev s => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure prev); KayoBody.err __k_tr_3); (let «at» := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← (match s with | (KGrammarSym.TypedCall _ _ es) | (KGrammarSym.ByteRead _ _ _ (KOptCallArgs.Some es)) => (KayoBody.lift (__kayo_fn_check_exprs es «at»)) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_5); (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_grammar_sym_binders s ([] : List String))); pure (__kayo_fn_bind_names __k_arg_7 «at»)); pure (Except.ok __k_arg_8)))))) __k_fi_2); KayoBody.err __k_tr_0); (let scope := __k_lv_9; (KayoBody.lift (__kayo_fn_check_guard r scope)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_supported_token_value_type (ty : KType) : (Except String Unit) :=
  Id.run ((match ty with | (KType.Unit ) | (KType.Bool ) | (KType.Str ) | (KType.U8 ) | (KType.U16 ) | (KType.U32 ) | (KType.U64 ) | (KType.I64 ) | (KType.Int ) | (KType.U256 ) => (pure (Except.ok ())) | _ => (pure (Except.error "type-mismatch"))) : Id (Except String Unit))
@[expose] section
inductive kayo_check_productionsIn where
  | call_check_productions (ds : (List KGrammarItemDecl)) (env : CheckEnv)
inductive kayo_check_productionsOut where
  | ret_check_productions : (Except String Unit) → kayo_check_productionsOut
abbrev __kayo_req_check_productions {ε : Type} (ds : (List KGrammarItemDecl)) (env : CheckEnv) : KayoBody kayo_check_productionsIn kayo_check_productionsOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_productions ds env)) fun
    | .ret_check_productions v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_productions (ds : (List KGrammarItemDecl)) (env : CheckEnv) : KayoBody kayo_check_productionsIn kayo_check_productionsOut Empty (Except String Unit) :=
  KayoBody.finish ((do let __k_fl_0 ← (pure ds); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev d => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (match d with | (KGrammarItemDecl.InlineToken _ _ (Option.some t) _) => (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_visible_types [t] env)); KayoBody.err __k_tr_4); (pure (__kayo_fn_check_supported_token_value_type t))) | (KGrammarItemDecl.RuleEmpty r) => (KayoBody.lift (__kayo_fn_check_production ([] : List KGrammarSym) r env)) | (KGrammarItemDecl.RuleLead s ss r) => (KayoBody.lift (__kayo_fn_check_production (KayoConcat.kConcat [s] ss) r env)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlock _ sub)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlockSelf sub)) => ((__kayo_req_check_productions sub env)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.ParamNonTermBlock ps _ sub)) => (do let __k_arg_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_param_scope ps env)); KayoBody.err __k_tr_6); (__kayo_req_check_productions sub __k_arg_7)) | (KGrammarItemDecl.IdentRule id tail) => (do let __k_scrut_8 ← (KayoLift.kLift (__kayo_fn_ident_rule id tail)); (match __k_scrut_8 with | (Option.some (s, (ss, r))) => (KayoBody.lift (__kayo_fn_check_production (KayoConcat.kConcat [s] ss) r env)) | Option.none => (pure (Except.ok ())))) | _ => (pure (Except.ok ()))))) __k_fi_1) : KayoBody kayo_check_productionsIn kayo_check_productionsOut String (Except String Unit)) Except.error
def kayo_check_productions_body : kayo_check_productionsIn → KayoBody kayo_check_productionsIn kayo_check_productionsOut Empty kayo_check_productionsOut
  | .call_check_productions ds env => do let v ← __kayo_body_check_productions ds env; pure (.ret_check_productions v)
def kayo_check_productions_step (r : kayo_check_productionsIn → Outcome kayo_check_productionsOut) (s : kayo_check_productionsIn) := (kayo_check_productions_body s).run r
theorem kayo_check_productions_fuel_mono : FuelMono (runFuel kayo_check_productions_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_productions_body)
def __kayo_fn_check_productions_fuel (fuel : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_productions_step fuel (.call_check_productions ds env) with
  | .ret_check_productions v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_productions := @__kayo_fn_check_productions_fuel
def __kayo_fn_check_productions (ds : (List KGrammarItemDecl)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_check_productions_fuel defaultFuel ds env
end
def __kayo_fn_check_token_decl_types (ts : (List KTokenDecl)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match ts with | [] => (pure (Except.ok ())) | ((KTokenDecl.Spread g) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "tokens:" g) env)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_token_decl_types rest env))) | ((KTokenDecl.Token _ _ ty _) :: rest) => (do let __k_lv_5 ← (do let __k_tr_2 ← (match ty with | (Option.some t) => (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_visible_types [t] env)); KayoBody.err __k_tr_3); (pure (__kayo_fn_check_supported_token_value_type t))) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_2); (KayoBody.lift (__kayo_fn_check_token_decl_types rest env)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_field_types (fs : (List KFieldDecl)) : (List KType) :=
  Id.run ((do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_3 ← (match f with | (KFieldDecl.Field _ t) => (pure t)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) : Id (List KType))
def __kayo_fn_v2_param_types (ps : (List KParam)) (acc : (List KType)) : (List KType) :=
  (acc ++ (__kayo_fn_all_params ps))
@[expose] section
inductive kayo_v2_tape_typesIn where
  | call_v2_tape_types (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType))
inductive kayo_v2_tape_typesOut where
  | ret_v2_tape_types : (List KType) → kayo_v2_tape_typesOut
abbrev __kayo_req_v2_tape_types {ε : Type} (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) : KayoBody kayo_v2_tape_typesIn kayo_v2_tape_typesOut ε (List KType) :=
  KayoBody.bind (KayoBody.request (.call_v2_tape_types ts groups seen acc)) fun
    | .ret_v2_tape_types v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_tape_types (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) : KayoBody kayo_v2_tape_typesIn kayo_v2_tape_typesOut Empty (List KType) :=
  (match ts with | [] => (pure acc) | ((KTapeDecl.Rw _ ty) :: rest) => ((__kayo_req_v2_tape_types rest groups seen (acc ++ [ty]))) | ((KTapeDecl.Ro _ ty) :: rest) => ((__kayo_req_v2_tape_types rest groups seen (acc ++ [ty]))) | ((KTapeDecl.Spread g) :: rest) => (if (KayoSet.contains seen g) then ((__kayo_req_v2_tape_types rest groups seen acc)) else (do let __k_arg_0 ← ((__kayo_req_v2_tape_types (KayoMap.getOr groups g ([] : List KTapeDecl)) groups (KayoSet.insert seen g) acc)); (__kayo_req_v2_tape_types rest groups (KayoSet.insert seen g) __k_arg_0))))
def kayo_v2_tape_types_body : kayo_v2_tape_typesIn → KayoBody kayo_v2_tape_typesIn kayo_v2_tape_typesOut Empty kayo_v2_tape_typesOut
  | .call_v2_tape_types ts groups seen acc => do let v ← __kayo_body_v2_tape_types ts groups seen acc; pure (.ret_v2_tape_types v)
def kayo_v2_tape_types_step (r : kayo_v2_tape_typesIn → Outcome kayo_v2_tape_typesOut) (s : kayo_v2_tape_typesIn) := (kayo_v2_tape_types_body s).run r
theorem kayo_v2_tape_types_fuel_mono : FuelMono (runFuel kayo_v2_tape_types_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_tape_types_body)
def __kayo_fn_v2_tape_types_fuel (fuel : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) : Outcome (List KType) := do
  match ← runFuel kayo_v2_tape_types_step fuel (.call_v2_tape_types ts groups seen acc) with
  | .ret_v2_tape_types v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_tape_types := @__kayo_fn_v2_tape_types_fuel
def __kayo_fn_v2_tape_types (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) : Outcome (List KType) := __kayo_fn_v2_tape_types_fuel defaultFuel ts groups seen acc
end
def __kayo_fn_v2_variant_types (vs : (List KVariantDecl)) (acc : (List KType)) : KayoRes (List KType) :=
  (do let __k_fl_0 ← (pure vs); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun s v => (match v with | (KVariantDecl.Tuple _ ts) | (KVariantDecl.TermTuple _ ts) => (pure (s ++ (__kayo_fn_type_list_vec ts))) | (KVariantDecl.Struct _ fs) | (KVariantDecl.TermStruct _ fs) => (pure (s ++ (__kayo_fn_v2_field_types fs))) | (KVariantDecl.Unit _) | (KVariantDecl.TermUnit _) => (pure s))) __k_fi_1)
def __kayo_fn_v2_machine_types (md : KMachineDecl) (groups : (KayoMap String (List KTapeDecl))) : Outcome (List KType) :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); (let __k_p1_8 := (__k_lv_0).1; let __k_p2_9 := (__k_lv_0).2; (let event := __k_p1_8; (let mitems := __k_p2_9; (do let __k_lv_3 ← (do let __k_a_2 ← (do let __k_fb_1 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); pure (__k_fb_1).snd); pure (__k_a_2 ++ (__kayo_fn_v2_opt_type event ([] : List KType)))); (let a0 := __k_lv_3; (do let __k_fl_4 ← (pure mitems); let __k_fi_5 ← (pure a0); __k_fl_4.foldlM (fun acc mi => (match mi with | (KMachineItem.Tapes ts) => (KayoBody.lift (__kayo_fn_v2_tape_types ts groups (KayoSet.empty : KayoSet String) acc)) | (KMachineItem.States vs) => (KayoLift.kLift (__kayo_fn_v2_variant_types vs acc)) | (KMachineItem.Rule (KRuleDecl.Rule _ ops oret _ _)) | (KMachineItem.Rule (KRuleDecl.Pure _ ops oret _)) => (do let __k_arg_7 ← (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_rule_params_vec ops)); pure (__kayo_fn_v2_param_types __k_arg_6 acc)); pure (__kayo_fn_v2_opt_type oret __k_arg_7)))) __k_fi_5))))))) : KayoBody Unit Unit Empty (List KType)).run (fun _ => .timeout)
def __kayo_fn_v2_interface (item : KTopItem) (groups : (KayoMap String (List KTapeDecl))) : Outcome ((List KGenericParam) × (List KType)) :=
  ((match item with | (KTopItem.Struct _ tps fs) | (KTopItem.LinearStruct _ tps fs) | (KTopItem.AffineStruct _ tps fs) => (pure ((__kayo_fn_v2_generic_params tps), (__kayo_fn_v2_field_types fs))) | (KTopItem.Enum _ tps vs) => (do let __k_t2_0 ← (KayoLift.kLift (__kayo_fn_v2_variant_types vs ([] : List KType))); pure ((__kayo_fn_v2_generic_params tps), __k_t2_0)) | (KTopItem.Fn (KFnDecl.Fn _ _ tps ps rt _ _)) | (KTopItem.Fn (KFnDecl.TransparentFn _ _ tps ps rt _ _)) | (KTopItem.Fn (KFnDecl.PartialFn _ _ tps ps rt _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ _ tps ps rt _ _)) => (pure ((__kayo_fn_v2_generic_params tps), (__kayo_fn_v2_param_types ps [rt]))) | (KTopItem.Query _ ps rt _) => (pure (([] : List KGenericParam), (__kayo_fn_v2_param_types ps [rt]))) | (KTopItem.Const _ t _) => (pure (([] : List KGenericParam), [t])) | (KTopItem.Relation _ _ ps) => (pure (([] : List KGenericParam), (__kayo_fn_v2_param_types ps ([] : List KType)))) | (KTopItem.Machine md) => (do let __k_t1_2 ← (do let __k_fb_1 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); pure (__k_fb_1).fst); let __k_t2_3 ← (KayoBody.lift (__kayo_fn_v2_machine_types md groups)); pure (__k_t1_2, __k_t2_3)) | (KTopItem.Mapping _ src dst _) => (pure (([] : List KGenericParam), [src, dst])) | (KTopItem.Grammar _ src ty ds) => (do let __k_t2_6 ← (do let __k_fl_4 ← (pure ds); let __k_fi_5 ← (pure [(KType.Named ty), (KType.Named src)]); __k_fl_4.foldlM (fun acc d => (match d with | (KGrammarItemDecl.InlineToken _ _ (Option.some t) _) => (pure (acc ++ [t])) | _ => (pure acc))) __k_fi_5); pure (([] : List KGenericParam), __k_t2_6)) | (KTopItem.Abi _ g its) => (do let __k_t2_9 ← (do let __k_fl_7 ← (pure its); let __k_fi_8 ← (pure ([] : List KType)); __k_fl_7.foldlM (fun acc it => (match it with | (KAbiItem.FnSig _ ps rt) => (pure ((__kayo_fn_v2_param_types ps acc) ++ [rt])) | (KAbiItem.RuleSig _ ps ort) => (pure (__kayo_fn_v2_opt_type ort (__kayo_fn_v2_param_types ps acc))) | (KAbiItem.Law _) => (pure acc))) __k_fi_8); pure ((__kayo_fn_v2_generic_params g), __k_t2_9)) | (KTopItem.Effect _ g hs) => (do let __k_t2_12 ← (do let __k_fl_10 ← (pure hs); let __k_fi_11 ← (pure ([] : List KType)); __k_fl_10.foldlM (fun acc h => (match h with | (KHookItem.FnSig _ _ ps rt) => (pure ((__kayo_fn_v2_param_types ps acc) ++ [rt])) | (KHookItem.Law _) => (pure acc))) __k_fi_11); pure ((__kayo_fn_v2_generic_params g), __k_t2_12)) | _ => (pure (([] : List KGenericParam), ([] : List KType)))) : KayoBody Unit Unit Empty ((List KGenericParam) × (List KType))).run (fun _ => .timeout)
def __kayo_fn_visible_hooks (hs : (List KHookItem)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure hs); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev h => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (match h with | (KHookItem.FnSig _ _ ps rt) => (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_param_scope ps env)); KayoBody.err __k_tr_4); (KayoBody.lift (__kayo_fn_visible_types [rt] env))) | (KHookItem.Law ld) => (KayoBody.lift (__kayo_fn_check_law_decl ld env))))) __k_fi_1) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_type_head (t : KType) : (Option (String × (List KType))) :=
  (match t with | (KType.Named n) => (Option.some (n, (__kayo_fn_type_list_vec (KTypeList.Nil )))) | (KType.Generic n ts) => (Option.some (n, (__kayo_fn_type_list_vec ts))) | _ => Option.none)
def __kayo_fn_visible_subject (t : KType) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((let __k_scrut_0 := (__kayo_fn_v2_type_head t); (match __k_scrut_0 with | (Option.some (n, args)) => (if (KayoSet.contains (env).declared_machines n) then (let gps := (KayoMap.getOr (env).generics n ([] : List KGenericParam)); (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_visible_args gps args env)); KayoBody.err __k_tr_2); (do let __k_if_4 ← (KayoLift.kLift (__kayo_fn_bounds_declared (env).typing n gps args)); if __k_if_4 then (pure (Except.ok ())) else (pure (Except.error "abi-bound-unsatisfied"))))) else (KayoBody.lift (__kayo_fn_visible_types [t] env))) | Option.none => (KayoBody.lift (__kayo_fn_visible_types [t] env)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_visible_tapes (ts : (List KTapeDecl)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match ts with | [] => (pure (Except.ok ())) | (t :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (match t with | (KTapeDecl.Rw _ ty) | (KTapeDecl.Ro _ ty) => (KayoBody.lift (__kayo_fn_visible_types [ty] env)) | (KTapeDecl.Spread n) => (pure (__kayo_fn_visible_item (KayoConcat.kConcat "tapes:" n) env))); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_visible_tapes rest env)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_top_items (items : (List KTopItem)) (env : CheckEnv) : Outcome (Except String CheckEnv) :=
  (KayoBody.finish ((match items with | [] => (pure (Except.ok env)) | (item :: rest) => (match item with | (KTopItem.TapesGroup n ts) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_visible_tapes ts env)); KayoBody.err __k_tr_0); (do let __k_lv_8 ← (do let __k_tr_2 ← (do let __k_arg_7 ← (do let __k_fl_3 ← (pure ts); let __k_fi_4 ← (pure ([] : List KType)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_scrut_6 ← (match t with | (KTapeDecl.Rw _ ty) | (KTapeDecl.Ro _ ty) => (pure (Option.some ty)) | (KTapeDecl.Spread _) => (pure Option.none)); (match __k_scrut_6 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_4); KayoBody.lift (__kayo_fn_check_pool_members __k_arg_7 env)); KayoBody.err __k_tr_2); (KayoBody.lift (__kayo_fn_check_top_items rest ({ env with seen_tapes_groups := (KayoSet.insert (env).seen_tapes_groups n) } : CheckEnv))))) | (KTopItem.TokensGroup _ ts) => (do let __k_lv_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_check_token_decl_types ts env)); KayoBody.err __k_tr_9); (KayoBody.lift (__kayo_fn_check_top_items rest env))) | (KTopItem.Effect _ g hs) => (do let __k_lv_12 ← (do let __k_tr_11 ← (pure (__kayo_fn_check_param_bounds (__kayo_fn_v2_generic_params g) true)); KayoBody.err __k_tr_11); (do let __k_lv_15 ← (do let __k_tr_13 ← (do let __k_arg_14 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params g) env)); KayoBody.lift (__kayo_fn_visible_hooks hs __k_arg_14)); KayoBody.err __k_tr_13); (KayoBody.lift (__kayo_fn_check_top_items rest env)))) | (KTopItem.Struct _ tps fs) | (KTopItem.AffineStruct _ tps fs) | (KTopItem.LinearStruct _ tps fs) => (do let __k_lv_17 ← (do let __k_tr_16 ← (pure (__kayo_fn_check_param_bounds (__kayo_fn_v2_generic_params tps) false)); KayoBody.err __k_tr_16); (do let __k_lv_20 ← (do let __k_tr_18 ← (do let __k_arg_19 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params tps) env)); KayoBody.lift (__kayo_fn_visible_fields fs __k_arg_19)); KayoBody.err __k_tr_18); (do let __k_lv_22 ← (do let __k_tr_21 ← (KayoBody.lift (__kayo_fn_check_pool_members (__kayo_fn_field_types fs) env)); KayoBody.err __k_tr_21); (KayoBody.lift (__kayo_fn_check_top_items rest env))))) | (KTopItem.Enum _ tps vs) => (do let __k_lv_24 ← (do let __k_tr_23 ← (pure (__kayo_fn_check_param_bounds (__kayo_fn_v2_generic_params tps) false)); KayoBody.err __k_tr_23); (do let __k_lv_27 ← (do let __k_tr_25 ← (do let __k_arg_26 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params tps) env)); KayoBody.lift (__kayo_fn_visible_variants vs __k_arg_26)); KayoBody.err __k_tr_25); (do let __k_lv_30 ← (do let __k_tr_28 ← (do let __k_arg_29 ← (KayoLift.kLift (__kayo_fn_variant_types_m5check vs)); KayoBody.lift (__kayo_fn_check_pool_members __k_arg_29 env)); KayoBody.err __k_tr_28); (KayoBody.lift (__kayo_fn_check_top_items rest env))))) | (KTopItem.Grammar _ _ g_ast_ty ds) => (do let __k_lv_32 ← (do let __k_tr_31 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "type:" g_ast_ty) env)); KayoBody.err __k_tr_31); (do let __k_lv_34 ← (do let __k_tr_33 ← (KayoBody.lift (__kayo_fn_check_productions ds (__kayo_fn_placed env false false false))); KayoBody.err __k_tr_33); (KayoBody.lift (__kayo_fn_check_top_items rest env)))) | (KTopItem.Mapping _ a b _) => (do let __k_lv_36 ← (do let __k_tr_35 ← (KayoBody.lift (__kayo_fn_visible_types [a, b] env)); KayoBody.err __k_tr_35); (KayoBody.lift (__kayo_fn_check_top_items rest env))) | (KTopItem.Fn fd) => (do let __k_lv_38 ← (do let __k_tr_37 ← (KayoBody.lift (__kayo_fn_check_fn_decl fd env)); KayoBody.err __k_tr_37); (KayoBody.lift (__kayo_fn_check_top_items rest env))) | (KTopItem.Machine md) => (do let __k_lv_40 ← (do let __k_tr_39 ← (KayoBody.lift (__kayo_fn_check_machine_decl md env)); KayoBody.err __k_tr_39); (KayoBody.lift (__kayo_fn_check_top_items rest env))) | (KTopItem.Const _ ty value) => (do let __k_lv_42 ← (do let __k_tr_41 ← (KayoBody.lift (__kayo_fn_visible_types [ty] env)); KayoBody.err __k_tr_41); (do let __k_lv_44 ← (do let __k_tr_43 ← (KayoBody.lift (__kayo_fn_check_pool_members [ty] env)); KayoBody.err __k_tr_43); (do let __k_lv_46 ← (do let __k_tr_45 ← (KayoBody.lift (__kayo_fn_check_expr value (__kayo_fn_placed env true false false))); KayoBody.err __k_tr_45); (KayoBody.lift (__kayo_fn_check_top_items rest env))))) | (KTopItem.Relation _ _ ps) => (do let __k_lv_48 ← (do let __k_tr_47 ← (KayoBody.lift (__kayo_fn_visible_types (__kayo_fn_all_params ps) env)); KayoBody.err __k_tr_47); (KayoBody.lift (__kayo_fn_check_top_items rest env))) | (KTopItem.Abi _ g _) => (do let __k_lv_53 ← (do let __k_tr_49 ← (do let __k_arg_51 ← (do let __k_fb_50 ← (KayoBody.lift (__kayo_fn_v2_interface item (KayoMap.empty : KayoMap String (List KTapeDecl)))); pure (__k_fb_50).snd); let __k_arg_52 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params g) env)); KayoBody.lift (__kayo_fn_visible_types __k_arg_51 __k_arg_52)); KayoBody.err __k_tr_49); (KayoBody.lift (__kayo_fn_check_top_items rest env))) | (KTopItem.Refinement _ g imp spec _ _) => (do let __k_lv_54 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params g) env)); (let scope := __k_lv_54; (do let __k_lv_56 ← (do let __k_tr_55 ← (KayoBody.lift (__kayo_fn_visible_subject imp scope)); KayoBody.err __k_tr_55); (do let __k_lv_58 ← (do let __k_tr_57 ← (KayoBody.lift (__kayo_fn_visible_subject spec scope)); KayoBody.err __k_tr_57); (KayoBody.lift (__kayo_fn_check_top_items rest env)))))) | _ => (KayoBody.lift (__kayo_fn_check_top_items rest env)))) : KayoBody Unit Unit String (Except String CheckEnv)) Except.error : KayoBody Unit Unit Empty (Except String CheckEnv)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_observer (item : KTopItem) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match item with | (KTopItem.Law ld) => (KayoBody.lift (__kayo_fn_check_law_decl ld env)) | (KTopItem.Query _ ps rt body) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_visible_types [rt] env)); KayoBody.err __k_tr_0); (do let __k_arg_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_param_scope ps (__kayo_fn_placed env false false false))); KayoBody.err __k_tr_2); KayoBody.lift (__kayo_fn_check_block body __k_arg_3))) | _ => (pure (Except.ok ()))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] section
inductive kayo_check_world2In where
  | call_check_world2 (todo : (List (String × KTopItem))) (env : CheckEnv)
inductive kayo_check_world2Out where
  | ret_check_world2 : (Except String Unit) → kayo_check_world2Out
abbrev __kayo_req_check_world2 {ε : Type} (todo : (List (String × KTopItem))) (env : CheckEnv) : KayoBody kayo_check_world2In kayo_check_world2Out ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_world2 todo env)) fun
    | .ret_check_world2 v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_world2 (todo : (List (String × KTopItem))) (env : CheckEnv) : KayoBody kayo_check_world2In kayo_check_world2Out Empty (Except String Unit) :=
  KayoBody.finish ((do let __k_lv_10 ← (do let __k_fl_0 ← (pure todo); let __k_fi_1 ← (pure (Except.ok ((env).pending, ([] : List (String × KTopItem))))); __k_fl_0.foldlM (fun prev entry => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (let __k_p1_8 := (__k_lv_3).1; let __k_p2_9 := (__k_lv_3).2; (let pending := __k_p1_8; (let blocked := __k_p2_9; (do let __k_lv_4 ← (pure entry); (let __k_p1_6 := (__k_lv_4).1; let __k_p2_7 := (__k_lv_4).2; (let name := __k_p1_6; (let item := __k_p2_7; (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_check_observer item ({ env with pending := pending } : CheckEnv))); (match __k_scrut_5 with | (Except.ok _) => (pure (Except.ok ((KayoMap.remove pending name), blocked))) | (Except.error "world2-cycle") => (pure (Except.ok (pending, (blocked ++ [entry])))) | (Except.error code) => (pure (Except.error code))))))))))))) __k_fi_1); (let pass := __k_lv_10; (do let __k_lv_12 ← (do let __k_tr_11 ← (pure pass); KayoBody.err __k_tr_11); (let __k_p1_13 := (__k_lv_12).1; let __k_p2_14 := (__k_lv_12).2; (let remaining := __k_p1_13; (let retry := __k_p2_14; (if ((UInt64.ofNat (retry).length) == (0 : UInt64)) then (pure (Except.ok ())) else (if ((UInt64.ofNat (retry).length) == (UInt64.ofNat (todo).length)) then (pure (Except.error "world2-cycle")) else ((__kayo_req_check_world2 retry ({ env with pending := remaining } : CheckEnv))))))))))) : KayoBody kayo_check_world2In kayo_check_world2Out String (Except String Unit)) Except.error
def kayo_check_world2_body : kayo_check_world2In → KayoBody kayo_check_world2In kayo_check_world2Out Empty kayo_check_world2Out
  | .call_check_world2 todo env => do let v ← __kayo_body_check_world2 todo env; pure (.ret_check_world2 v)
def kayo_check_world2_step (r : kayo_check_world2In → Outcome kayo_check_world2Out) (s : kayo_check_world2In) := (kayo_check_world2_body s).run r
theorem kayo_check_world2_fuel_mono : FuelMono (runFuel kayo_check_world2_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_world2_body)
def __kayo_fn_check_world2_fuel (fuel : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_world2_step fuel (.call_check_world2 todo env) with
  | .ret_check_world2 v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_world2 := @__kayo_fn_check_world2_fuel
def __kayo_fn_check_world2 (todo : (List (String × KTopItem))) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_check_world2_fuel defaultFuel todo env
end
def __kayo_fn_collect_token_decl_names (ts : (List KTokenDecl)) (groups : (KayoMap String (List String))) : KayoRes (List String) :=
  (match ts with | [] => (pure ([] : List String)) | ((KTokenDecl.Spread g) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_collect_token_decl_names rest groups)); pure ((KayoMap.getOr groups g ([] : List String)) ++ __k_b_0)) | ((KTokenDecl.Token _ n _ _) :: rest) => (do let __k_b_1 ← (KayoLift.kLift (__kayo_fn_collect_token_decl_names rest groups)); pure ([n] ++ __k_b_1)))
def __kayo_fn_declare_generics (n : String) (gps : (List KGenericParam)) (env : CheckEnv) : KayoRes CheckEnv :=
  (match gps with | [] => (pure ({ env with type_params := (KayoMap.remove (env).type_params n), generics := (KayoMap.remove (env).generics n) } : CheckEnv)) | _ => (do let __k_sf_1 ← (do let __k_v_0 ← (KayoLift.kLift (__kayo_fn_v2_param_names gps)); pure (KayoMap.insert (env).type_params n __k_v_0)); pure ({ env with type_params := __k_sf_1, generics := (KayoMap.insert (env).generics n gps) } : CheckEnv)))
@[expose] def __kayo_fn_v2_machine_name (md : KMachineDecl) : KayoRes String :=
  (match md with | (KMachineDecl.Machine _ n _ _ _) | (KMachineDecl.Typed _ n _ _ _ _) => (pure n))
@[expose] def __kayo_fn_collect_decls (items : (List KTopItem)) (env : CheckEnv) : KayoRes CheckEnv :=
  (match items with | [] => (pure env) | (item :: rest) => (do let __k_lv_11 ← (match item with | (KTopItem.Struct n _ fs) | (KTopItem.LinearStruct n _ fs) | (KTopItem.AffineStruct n _ fs) => (pure ({ env with struct_fields := (KayoMap.insert (env).struct_fields n fs) } : CheckEnv)) | (KTopItem.Enum n _ vs) => (do let __k_lv_3 ← (do let __k_fl_0 ← (pure vs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (pure (__fold_acc_0 ++ [(__kayo_fn_variant_name v)])))) __k_fi_1); (let vnames := __k_lv_3; (pure ({ env with enums := (KayoMap.insert (env).enums n vnames), variants := (KayoMap.insert (env).variants n vs) } : CheckEnv)))) | (KTopItem.TapesGroup n ts) => (pure ({ env with tapes_groups := (KayoMap.insert (env).tapes_groups n ts) } : CheckEnv)) | (KTopItem.TokensGroup n ts) => (do let __k_sf_5 ← (do let __k_v_4 ← (KayoLift.kLift (__kayo_fn_collect_token_decl_names ts (env).tokens_group_names)); pure (KayoMap.insert (env).tokens_group_names n __k_v_4)); pure ({ env with tokens_groups := (KayoSet.insert (env).tokens_groups n), tokens_group_names := __k_sf_5, tokens_group_decls := (KayoMap.insert (env).tokens_group_decls n ts) } : CheckEnv)) | (KTopItem.Effect n _ _) => (pure ({ env with hooks := (KayoSet.insert (env).hooks n) } : CheckEnv)) | (KTopItem.Const n _ _) => (pure ({ env with bound_vars := (KayoSet.insert (env).bound_vars n) } : CheckEnv)) | (KTopItem.Machine md) => (match md with | (KMachineDecl.Machine _ n _ _ body) | (KMachineDecl.Typed _ n _ _ _ body) => (do let __k_lv_8 ← (do let __k_fl_6 ← (pure body); let __k_fi_7 ← (pure (KayoMap.insert (env).variants n ([] : List KVariantDecl))); __k_fl_6.foldlM (fun acc mi => (match mi with | (KMachineItem.States vs) => (pure (KayoMap.insert acc n vs)) | _ => (pure acc))) __k_fi_7); (let variants := __k_lv_8; (pure ({ env with variants := variants, declared_machines := (KayoSet.insert (env).declared_machines n), machine_items := (KayoMap.insert (env).machine_items n body), machine_decls := (KayoMap.insert (env).machine_decls n md) } : CheckEnv))))) | (KTopItem.Law (KLawDecl.Law n _)) | (KTopItem.Law (KLawDecl.LawUsing n _ _)) | (KTopItem.Law (KLawDecl.Premise n _ _)) | (KTopItem.Query n _ _ _) => (pure ({ env with queries := (KayoSet.insert (env).queries n) } : CheckEnv)) | (KTopItem.Fn (KFnDecl.Fn _ n tps _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentFn _ n tps _ _ _ _)) | (KTopItem.Fn (KFnDecl.PartialFn _ n tps _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ n tps _ _ _ _)) => (do let __k_sf_10 ← (let __k_scrut_9 := (__kayo_fn_v2_generic_params tps); (match __k_scrut_9 with | [] => (pure (KayoMap.remove (env).fn_generics n)) | gps => (pure (KayoMap.insert (env).fn_generics n gps)))); pure ({ env with fn_generics := __k_sf_10 } : CheckEnv)) | _ => (pure env)); (let env2 := __k_lv_11; (do let __k_lv_15 ← (match item with | (KTopItem.Struct n tps _) | (KTopItem.LinearStruct n tps _) | (KTopItem.AffineStruct n tps _) | (KTopItem.Enum n tps _) => (KayoLift.kLift (__kayo_fn_declare_generics n (__kayo_fn_v2_generic_params tps) env2)) | (KTopItem.Machine md) => (do let __k_arg_12 ← (KayoLift.kLift (__kayo_fn_v2_machine_name md)); let __k_arg_14 ← (do let __k_fb_13 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); pure (__k_fb_13).fst); KayoLift.kLift (__kayo_fn_declare_generics __k_arg_12 __k_arg_14 env2)) | _ => (pure env2)); (let scope := __k_lv_15; (KayoLift.kLift (__kayo_fn_collect_decls rest scope)))))))
@[expose] section
inductive kayo_resolve_block_names_envIn where
  | call_resolve_block_names_env (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv)
  | call_resolve_expr_list_names (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv)
  | call_resolve_expr_names (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv)
  | call_resolve_field_inits_names (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv)
  | call_resolve_handle_arms_names (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv)
  | call_resolve_list_elems_names (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv)
  | call_resolve_match_arms_names (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv)
inductive kayo_resolve_block_names_envOut where
  | ret_resolve_block_names_env : (Except String (KayoSet String)) → kayo_resolve_block_names_envOut
  | ret_resolve_expr_list_names : (Except String Unit) → kayo_resolve_block_names_envOut
  | ret_resolve_expr_names : (Except String Unit) → kayo_resolve_block_names_envOut
  | ret_resolve_field_inits_names : (Except String Unit) → kayo_resolve_block_names_envOut
  | ret_resolve_handle_arms_names : (Except String Unit) → kayo_resolve_block_names_envOut
  | ret_resolve_list_elems_names : (Except String Unit) → kayo_resolve_block_names_envOut
  | ret_resolve_match_arms_names : (Except String Unit) → kayo_resolve_block_names_envOut
abbrev __kayo_req_resolve_block_names_env {ε : Type} (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut ε (Except String (KayoSet String)) :=
  KayoBody.bind (KayoBody.request (.call_resolve_block_names_env b bound env)) fun
    | .ret_resolve_block_names_env v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_expr_list_names {ε : Type} (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_resolve_expr_list_names es bound env)) fun
    | .ret_resolve_expr_list_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_expr_names {ε : Type} (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_resolve_expr_names e locals env)) fun
    | .ret_resolve_expr_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_field_inits_names {ε : Type} (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_resolve_field_inits_names fs bound env)) fun
    | .ret_resolve_field_inits_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_handle_arms_names {ε : Type} (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_resolve_handle_arms_names arms bound env)) fun
    | .ret_resolve_handle_arms_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_list_elems_names {ε : Type} (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_resolve_list_elems_names es bound env)) fun
    | .ret_resolve_list_elems_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_match_arms_names {ε : Type} (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_resolve_match_arms_names arms bound env)) fun
    | .ret_resolve_match_arms_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_block_names_env (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut Empty (Except String (KayoSet String)) :=
  KayoBody.finish ((match b with | (KBlock.Empty ) => (pure (Except.ok bound)) | (KBlock.Tail e) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_resolve_expr_names e bound env)); KayoBody.err __k_tr_0); (pure (Except.ok bound))) | (KBlock.ExprSeq e rest) => (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_resolve_expr_names e bound env)); KayoBody.err __k_tr_2); ((__kayo_req_resolve_block_names_env rest bound env))) | (KBlock.StmtSeq s rest) => (match s with | (KStmt.Let p _ val) => (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_resolve_expr_names val bound env)); KayoBody.err __k_tr_4); (do let __k_lv_8 ← (do let __k_tr_6 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p (KayoSet.empty : KayoSet String))); pure (__kayo_fn_check_const_param_shadow __k_arg_7 env)); KayoBody.err __k_tr_6); (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p bound)); (__kayo_req_resolve_block_names_env rest __k_arg_9 env)))) | (KStmt.Requires val) | (KStmt.Emit val) | (KStmt.Discard val) | (KStmt.Expr val) => (do let __k_lv_11 ← (do let __k_tr_10 ← ((__kayo_req_resolve_expr_names val bound env)); KayoBody.err __k_tr_10); ((__kayo_req_resolve_block_names_env rest bound env))))) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut String (Except String (KayoSet String))) Except.error
def __kayo_body_resolve_expr_list_names (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut Empty (Except String Unit) :=
  KayoBody.finish ((match es with | [] => (pure (Except.ok ())) | (e :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_resolve_expr_names e bound env)); KayoBody.err __k_tr_0); ((__kayo_req_resolve_expr_list_names rest bound env)))) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut String (Except String Unit)) Except.error
def __kayo_body_resolve_expr_names (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut Empty (Except String Unit) :=
  KayoBody.finish ((match e with | (KExpr.Var n) => (if (KayoSet.contains locals n) then (pure (Except.ok ())) else (do let __k_lv_1 ← (do let __k_tr_0 ← (pure (__kayo_fn_visible_item (KayoConcat.kConcat "const:" n) env)); KayoBody.err __k_tr_0); (if (KayoSet.contains (env).bound_vars n) then (pure (Except.ok ())) else (pure (Except.error "unresolved-name"))))) | (KExpr.Block b) => (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_resolve_block_names_env b locals env)); KayoBody.err __k_tr_2); (pure (Except.ok ()))) | (KExpr.Inst _ _) | (KExpr.Turbofish _ _ _) => ((__kayo_req_resolve_expr_names (__kayo_fn_strip_inst e) locals env)) | (KExpr.Tuple a rest) => (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_resolve_expr_names a locals env)); KayoBody.err __k_tr_4); ((__kayo_req_resolve_expr_list_names rest locals env))) | (KExpr.List es) => ((__kayo_req_resolve_list_elems_names es locals env)) | (KExpr.StructLit _ fs) | (KExpr.QualStruct _ _ fs) | (KExpr.MachineInit _ fs) | (KExpr.MachineRun _ fs) => ((__kayo_req_resolve_field_inits_names fs locals env)) | (KExpr.Call _ args) | (KExpr.QualCall _ _ args) => ((__kayo_req_resolve_expr_list_names args locals env)) | (KExpr.MethodCall base _ args) => (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_resolve_expr_names base locals env)); KayoBody.err __k_tr_6); ((__kayo_req_resolve_expr_list_names args locals env))) | (KExpr.Field a _) | (KExpr.Index a _) | (KExpr.Try a) | (KExpr.Neg a) | (KExpr.Not a) => ((__kayo_req_resolve_expr_names a locals env)) | (KExpr.IsPat a p) => (do let __k_lv_10 ← (do let __k_tr_8 ← (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p (KayoSet.empty : KayoSet String))); pure (__kayo_fn_check_const_param_shadow __k_arg_9 env)); KayoBody.err __k_tr_8); ((__kayo_req_resolve_expr_names a locals env))) | (KExpr.Handle a arms) => (do let __k_lv_12 ← (do let __k_tr_11 ← ((__kayo_req_resolve_expr_names a locals env)); KayoBody.err __k_tr_11); ((__kayo_req_resolve_handle_arms_names arms locals env))) | (KExpr.HandleEffect a bindings) => (do let __k_lv_14 ← (do let __k_tr_13 ← ((__kayo_req_resolve_expr_names a locals env)); KayoBody.err __k_tr_13); (do let __k_fl_15 ← (KayoLift.kLift (__kayo_fn_effect_binds_vec bindings)); let __k_fi_16 ← (pure (Except.ok ())); __k_fl_15.foldlM (fun prev binding => (do let __k_lv_18 ← (do let __k_tr_17 ← (pure prev); KayoBody.err __k_tr_17); ((__kayo_req_resolve_expr_names (KExpr.Var (binding).snd) locals env)))) __k_fi_16)) | (KExpr.Mul a b) | (KExpr.Div a b) | (KExpr.Rem a b) | (KExpr.Add a b) | (KExpr.Sub a b) | (KExpr.Concat a b) | (KExpr.Shl a b) | (KExpr.Shr a b) | (KExpr.BitAnd a b) | (KExpr.BitXor a b) | (KExpr.BitOr a b) | (KExpr.Eq a b) | (KExpr.Ne a b) | (KExpr.Lt a b) | (KExpr.Le a b) | (KExpr.Gt a b) | (KExpr.Ge a b) | (KExpr.And a b) | (KExpr.Or a b) | (KExpr.Implies a b) | (KExpr.Pipe a b) => (do let __k_lv_20 ← (do let __k_tr_19 ← ((__kayo_req_resolve_expr_names a locals env)); KayoBody.err __k_tr_19); ((__kayo_req_resolve_expr_names b locals env))) | (KExpr.If (KCondExpr.Wrap c) tb el) => (do let __k_lv_22 ← (do let __k_tr_21 ← ((__kayo_req_resolve_expr_names c locals env)); KayoBody.err __k_tr_21); (do let __k_lv_24 ← (do let __k_tr_23 ← ((__kayo_req_resolve_block_names_env tb locals env)); KayoBody.err __k_tr_23); (match el with | (Option.some ee) => ((__kayo_req_resolve_expr_names ee locals env)) | Option.none => (pure (Except.ok ()))))) | (KExpr.Match (KCondExpr.Wrap scr) arms) => (do let __k_lv_26 ← (do let __k_tr_25 ← ((__kayo_req_resolve_expr_names scr locals env)); KayoBody.err __k_tr_25); ((__kayo_req_resolve_match_arms_names arms locals env))) | (KExpr.Lambda ps body) => (do let __k_lv_29 ← (do let __k_tr_27 ← (do let __k_arg_28 ← (KayoBody.lift (__kayo_fn_bind_pats_names_set (__kayo_fn_pat_list_vec ps) (KayoSet.empty : KayoSet String))); pure (__kayo_fn_check_const_param_shadow __k_arg_28 env)); KayoBody.err __k_tr_27); (do let __k_arg_30 ← (KayoBody.lift (__kayo_fn_bind_pats_names_set (__kayo_fn_pat_list_vec ps) locals)); (__kayo_req_resolve_expr_names body __k_arg_30 env))) | (KExpr.Forall x dom body) | (KExpr.Exists x dom body) => (do let __k_lv_32 ← (do let __k_tr_31 ← ((__kayo_req_resolve_expr_names (KExpr.Var dom) locals env)); KayoBody.err __k_tr_31); (do let __k_lv_34 ← (do let __k_tr_33 ← (pure (__kayo_fn_check_const_param_shadow (KayoSet.insert (KayoSet.empty : KayoSet String) x) env)); KayoBody.err __k_tr_33); ((__kayo_req_resolve_expr_names body (KayoSet.insert locals x) env)))) | (KExpr.Let p _ val body) => (do let __k_lv_36 ← (do let __k_tr_35 ← ((__kayo_req_resolve_expr_names val locals env)); KayoBody.err __k_tr_35); (do let __k_lv_39 ← (do let __k_tr_37 ← (do let __k_arg_38 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p (KayoSet.empty : KayoSet String))); pure (__kayo_fn_check_const_param_shadow __k_arg_38 env)); KayoBody.err __k_tr_37); (do let __k_arg_40 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p locals)); (__kayo_req_resolve_expr_names body __k_arg_40 env)))) | _ => (pure (Except.ok ()))) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut String (Except String Unit)) Except.error
def __kayo_body_resolve_field_inits_names (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut Empty (Except String Unit) :=
  KayoBody.finish ((match fs with | [] => (pure (Except.ok ())) | ((KFieldInit.Shorthand n) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_resolve_expr_names (KExpr.Var n) bound env)); KayoBody.err __k_tr_0); ((__kayo_req_resolve_field_inits_names rest bound env))) | ((KFieldInit.Init _ e) :: rest) | ((KFieldInit.Spread e) :: rest) => (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_resolve_expr_names e bound env)); KayoBody.err __k_tr_2); ((__kayo_req_resolve_field_inits_names rest bound env)))) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut String (Except String Unit)) Except.error
def __kayo_body_resolve_handle_arms_names (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut Empty (Except String Unit) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok ())) | ((KHandleArm.Arm sp rhs) :: rest) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_bind_state_pat_names_set sp (KayoSet.empty : KayoSet String))); pure (__kayo_fn_check_const_param_shadow __k_arg_1 env)); KayoBody.err __k_tr_0); (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_bind_state_pat_names_set sp bound)); (let b2 := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_resolve_expr_names rhs b2 env)); KayoBody.err __k_tr_4); ((__kayo_req_resolve_handle_arms_names rest bound env))))))) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut String (Except String Unit)) Except.error
def __kayo_body_resolve_list_elems_names (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut Empty (Except String Unit) :=
  KayoBody.finish ((match es with | [] => (pure (Except.ok ())) | ((KListElem.Expr e) :: rest) | ((KListElem.Spread e) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_resolve_expr_names e bound env)); KayoBody.err __k_tr_0); ((__kayo_req_resolve_list_elems_names rest bound env)))) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut String (Except String Unit)) Except.error
def __kayo_body_resolve_match_arms_names (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut Empty (Except String Unit) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok ())) | ((KMatchArm.Arm p wh rhs) :: rest) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p (KayoSet.empty : KayoSet String))); pure (__kayo_fn_check_const_param_shadow __k_arg_1 env)); KayoBody.err __k_tr_0); (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p bound)); (let b2 := __k_lv_3; (do let __k_lv_5 ← (match wh with | (Option.some wb) => (do let __k_tr_4 ← ((__kayo_req_resolve_block_names_env wb b2 env)); KayoBody.err __k_tr_4) | Option.none => (pure b2)); (let b3 := __k_lv_5; (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_resolve_expr_names rhs b3 env)); KayoBody.err __k_tr_6); ((__kayo_req_resolve_match_arms_names rest bound env))))))))) : KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut String (Except String Unit)) Except.error
def kayo_resolve_block_names_env_body : kayo_resolve_block_names_envIn → KayoBody kayo_resolve_block_names_envIn kayo_resolve_block_names_envOut Empty kayo_resolve_block_names_envOut
  | .call_resolve_block_names_env b bound env => do let v ← __kayo_body_resolve_block_names_env b bound env; pure (.ret_resolve_block_names_env v)
  | .call_resolve_expr_list_names es bound env => do let v ← __kayo_body_resolve_expr_list_names es bound env; pure (.ret_resolve_expr_list_names v)
  | .call_resolve_expr_names e locals env => do let v ← __kayo_body_resolve_expr_names e locals env; pure (.ret_resolve_expr_names v)
  | .call_resolve_field_inits_names fs bound env => do let v ← __kayo_body_resolve_field_inits_names fs bound env; pure (.ret_resolve_field_inits_names v)
  | .call_resolve_handle_arms_names arms bound env => do let v ← __kayo_body_resolve_handle_arms_names arms bound env; pure (.ret_resolve_handle_arms_names v)
  | .call_resolve_list_elems_names es bound env => do let v ← __kayo_body_resolve_list_elems_names es bound env; pure (.ret_resolve_list_elems_names v)
  | .call_resolve_match_arms_names arms bound env => do let v ← __kayo_body_resolve_match_arms_names arms bound env; pure (.ret_resolve_match_arms_names v)
def kayo_resolve_block_names_env_step (r : kayo_resolve_block_names_envIn → Outcome kayo_resolve_block_names_envOut) (s : kayo_resolve_block_names_envIn) := (kayo_resolve_block_names_env_body s).run r
theorem kayo_resolve_block_names_env_fuel_mono : FuelMono (runFuel kayo_resolve_block_names_env_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_block_names_env_body)
theorem kayo_resolve_block_names_env_step_eq (__r : kayo_resolve_block_names_envIn → Outcome kayo_resolve_block_names_envOut) (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) :
    kayo_resolve_block_names_env_step __r (.call_resolve_block_names_env b bound env) =
      KayoProg.run (do let v ← __kayo_body_resolve_block_names_env b bound env; pure (.ret_resolve_block_names_env v)) __r := rfl
abbrev kayo_resolve_expr_list_namesIn := kayo_resolve_block_names_envIn
abbrev kayo_resolve_expr_list_namesOut := kayo_resolve_block_names_envOut
abbrev kayo_resolve_expr_list_names_step := kayo_resolve_block_names_env_step
theorem kayo_resolve_expr_list_names_fuel_mono : FuelMono (runFuel kayo_resolve_expr_list_names_step) := kayo_resolve_block_names_env_fuel_mono
theorem kayo_resolve_expr_list_names_step_eq (__r : kayo_resolve_block_names_envIn → Outcome kayo_resolve_block_names_envOut) (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) :
    kayo_resolve_expr_list_names_step __r (.call_resolve_expr_list_names es bound env) =
      KayoProg.run (do let v ← __kayo_body_resolve_expr_list_names es bound env; pure (.ret_resolve_expr_list_names v)) __r := rfl
abbrev kayo_resolve_expr_namesIn := kayo_resolve_block_names_envIn
abbrev kayo_resolve_expr_namesOut := kayo_resolve_block_names_envOut
abbrev kayo_resolve_expr_names_step := kayo_resolve_block_names_env_step
theorem kayo_resolve_expr_names_fuel_mono : FuelMono (runFuel kayo_resolve_expr_names_step) := kayo_resolve_block_names_env_fuel_mono
theorem kayo_resolve_expr_names_step_eq (__r : kayo_resolve_block_names_envIn → Outcome kayo_resolve_block_names_envOut) (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) :
    kayo_resolve_expr_names_step __r (.call_resolve_expr_names e locals env) =
      KayoProg.run (do let v ← __kayo_body_resolve_expr_names e locals env; pure (.ret_resolve_expr_names v)) __r := rfl
abbrev kayo_resolve_field_inits_namesIn := kayo_resolve_block_names_envIn
abbrev kayo_resolve_field_inits_namesOut := kayo_resolve_block_names_envOut
abbrev kayo_resolve_field_inits_names_step := kayo_resolve_block_names_env_step
theorem kayo_resolve_field_inits_names_fuel_mono : FuelMono (runFuel kayo_resolve_field_inits_names_step) := kayo_resolve_block_names_env_fuel_mono
theorem kayo_resolve_field_inits_names_step_eq (__r : kayo_resolve_block_names_envIn → Outcome kayo_resolve_block_names_envOut) (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) :
    kayo_resolve_field_inits_names_step __r (.call_resolve_field_inits_names fs bound env) =
      KayoProg.run (do let v ← __kayo_body_resolve_field_inits_names fs bound env; pure (.ret_resolve_field_inits_names v)) __r := rfl
abbrev kayo_resolve_handle_arms_namesIn := kayo_resolve_block_names_envIn
abbrev kayo_resolve_handle_arms_namesOut := kayo_resolve_block_names_envOut
abbrev kayo_resolve_handle_arms_names_step := kayo_resolve_block_names_env_step
theorem kayo_resolve_handle_arms_names_fuel_mono : FuelMono (runFuel kayo_resolve_handle_arms_names_step) := kayo_resolve_block_names_env_fuel_mono
theorem kayo_resolve_handle_arms_names_step_eq (__r : kayo_resolve_block_names_envIn → Outcome kayo_resolve_block_names_envOut) (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    kayo_resolve_handle_arms_names_step __r (.call_resolve_handle_arms_names arms bound env) =
      KayoProg.run (do let v ← __kayo_body_resolve_handle_arms_names arms bound env; pure (.ret_resolve_handle_arms_names v)) __r := rfl
abbrev kayo_resolve_list_elems_namesIn := kayo_resolve_block_names_envIn
abbrev kayo_resolve_list_elems_namesOut := kayo_resolve_block_names_envOut
abbrev kayo_resolve_list_elems_names_step := kayo_resolve_block_names_env_step
theorem kayo_resolve_list_elems_names_fuel_mono : FuelMono (runFuel kayo_resolve_list_elems_names_step) := kayo_resolve_block_names_env_fuel_mono
theorem kayo_resolve_list_elems_names_step_eq (__r : kayo_resolve_block_names_envIn → Outcome kayo_resolve_block_names_envOut) (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) :
    kayo_resolve_list_elems_names_step __r (.call_resolve_list_elems_names es bound env) =
      KayoProg.run (do let v ← __kayo_body_resolve_list_elems_names es bound env; pure (.ret_resolve_list_elems_names v)) __r := rfl
abbrev kayo_resolve_match_arms_namesIn := kayo_resolve_block_names_envIn
abbrev kayo_resolve_match_arms_namesOut := kayo_resolve_block_names_envOut
abbrev kayo_resolve_match_arms_names_step := kayo_resolve_block_names_env_step
theorem kayo_resolve_match_arms_names_fuel_mono : FuelMono (runFuel kayo_resolve_match_arms_names_step) := kayo_resolve_block_names_env_fuel_mono
theorem kayo_resolve_match_arms_names_step_eq (__r : kayo_resolve_block_names_envIn → Outcome kayo_resolve_block_names_envOut) (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    kayo_resolve_match_arms_names_step __r (.call_resolve_match_arms_names arms bound env) =
      KayoProg.run (do let v ← __kayo_body_resolve_match_arms_names arms bound env; pure (.ret_resolve_match_arms_names v)) __r := rfl
def __kayo_fn_resolve_block_names_env_fuel (fuel : Nat) (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String (KayoSet String)) := do
  match ← runFuel kayo_resolve_block_names_env_step fuel (.call_resolve_block_names_env b bound env) with
  | .ret_resolve_block_names_env v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_block_names_env := @__kayo_fn_resolve_block_names_env_fuel
def __kayo_fn_resolve_block_names_env (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String (KayoSet String)) := __kayo_fn_resolve_block_names_env_fuel defaultFuel b bound env
def __kayo_fn_resolve_expr_list_names_fuel (fuel : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_resolve_block_names_env_step fuel (.call_resolve_expr_list_names es bound env) with
  | .ret_resolve_expr_list_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_expr_list_names := @__kayo_fn_resolve_expr_list_names_fuel
def __kayo_fn_resolve_expr_list_names (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_resolve_expr_list_names_fuel defaultFuel es bound env
def __kayo_fn_resolve_expr_names_fuel (fuel : Nat) (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_resolve_block_names_env_step fuel (.call_resolve_expr_names e locals env) with
  | .ret_resolve_expr_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_expr_names := @__kayo_fn_resolve_expr_names_fuel
def __kayo_fn_resolve_expr_names (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_resolve_expr_names_fuel defaultFuel e locals env
def __kayo_fn_resolve_field_inits_names_fuel (fuel : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_resolve_block_names_env_step fuel (.call_resolve_field_inits_names fs bound env) with
  | .ret_resolve_field_inits_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_field_inits_names := @__kayo_fn_resolve_field_inits_names_fuel
def __kayo_fn_resolve_field_inits_names (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_resolve_field_inits_names_fuel defaultFuel fs bound env
def __kayo_fn_resolve_handle_arms_names_fuel (fuel : Nat) (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_resolve_block_names_env_step fuel (.call_resolve_handle_arms_names arms bound env) with
  | .ret_resolve_handle_arms_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_handle_arms_names := @__kayo_fn_resolve_handle_arms_names_fuel
def __kayo_fn_resolve_handle_arms_names (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_resolve_handle_arms_names_fuel defaultFuel arms bound env
def __kayo_fn_resolve_list_elems_names_fuel (fuel : Nat) (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_resolve_block_names_env_step fuel (.call_resolve_list_elems_names es bound env) with
  | .ret_resolve_list_elems_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_list_elems_names := @__kayo_fn_resolve_list_elems_names_fuel
def __kayo_fn_resolve_list_elems_names (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_resolve_list_elems_names_fuel defaultFuel es bound env
def __kayo_fn_resolve_match_arms_names_fuel (fuel : Nat) (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_resolve_block_names_env_step fuel (.call_resolve_match_arms_names arms bound env) with
  | .ret_resolve_match_arms_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_match_arms_names := @__kayo_fn_resolve_match_arms_names_fuel
def __kayo_fn_resolve_match_arms_names (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_resolve_match_arms_names_fuel defaultFuel arms bound env
end
@[expose] def __kayo_fn_resolve_tests_names (tests : (List KTestDecl)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match tests with | [] => (pure (Except.ok ())) | ((KTestDecl.Test _ opt_with body) :: rest) => (do let __k_lv_7 ← (do let __k_tr_0 ← (match opt_with with | (Option.some (KOptWith.With hbs)) => (do let __k_fl_1 ← (pure hbs); let __k_fi_2 ← (pure (Except.ok ())); __k_fl_1.foldlM (fun prev hb => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure prev); KayoBody.err __k_tr_3); (match hb with | (KHookBind.Bind _ _ args ret) => (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_resolve_expr_list_names args (KayoSet.empty : KayoSet String) env)); KayoBody.err __k_tr_5); (KayoBody.lift (__kayo_fn_resolve_expr_names ret (KayoSet.empty : KayoSet String) env)))))) __k_fi_2) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_0); (do let __k_lv_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_resolve_block_names_env body (KayoSet.empty : KayoSet String) env)); KayoBody.err __k_tr_8); (KayoBody.lift (__kayo_fn_resolve_tests_names rest env))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_resolve_attrs_names (attrs : (List KAttr)) (locals : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match attrs with | [] => (pure (Except.ok ())) | ((KAttr.Decreases e) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_expr_names e locals env)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_resolve_attrs_names rest locals env))) | (_ :: rest) => (KayoBody.lift (__kayo_fn_resolve_attrs_names rest locals env))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_resolve_grammar_rhs_names (rhs : KGrammarRhs) (locals : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match rhs with | (KGrammarRhs.Guarded inner stmts) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_stmts_block stmts)); KayoBody.lift (__kayo_fn_resolve_block_names_env __k_arg_1 locals env)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_resolve_grammar_rhs_names inner locals env))) | _ => (pure (Except.ok ()))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
termination_by structural rhs
def __kayo_fn_resolve_grammar_sym_names (sym : KGrammarSym) (locals : (KayoSet String)) (env : CheckEnv) : Outcome (Except String (KayoSet String)) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (match sym with | (KGrammarSym.TypedCall _ _ args) => (KayoBody.lift (__kayo_fn_resolve_expr_list_names args locals env)) | (KGrammarSym.ByteRead _ _ _ (KOptCallArgs.Some args)) => (KayoBody.lift (__kayo_fn_resolve_expr_list_names args locals env)) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_0); (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_grammar_sym_binders sym ([] : List String))); pure (__kayo_fn_bind_str_list_set __k_arg_2 locals)); pure (Except.ok __k_arg_3))) : KayoBody Unit Unit String (Except String (KayoSet String))) Except.error : KayoBody Unit Unit Empty (Except String (KayoSet String))).run (fun _ => .timeout)
def __kayo_fn_resolve_grammar_syms_names (syms : (List KGrammarSym)) (locals : (KayoSet String)) (env : CheckEnv) : Outcome (Except String (KayoSet String)) :=
  (KayoBody.finish ((match syms with | [] => (pure (Except.ok locals)) | (s :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_grammar_sym_names s locals env)); KayoBody.err __k_tr_0); (let l2 := __k_lv_1; (KayoBody.lift (__kayo_fn_resolve_grammar_syms_names rest l2 env))))) : KayoBody Unit Unit String (Except String (KayoSet String))) Except.error : KayoBody Unit Unit Empty (Except String (KayoSet String))).run (fun _ => .timeout)
@[expose] section
inductive kayo_resolve_grammar_items_namesIn where
  | call_resolve_grammar_items_names (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv)
inductive kayo_resolve_grammar_items_namesOut where
  | ret_resolve_grammar_items_names : (Except String Unit) → kayo_resolve_grammar_items_namesOut
abbrev __kayo_req_resolve_grammar_items_names {ε : Type} (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_grammar_items_namesIn kayo_resolve_grammar_items_namesOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_resolve_grammar_items_names ds locals env)) fun
    | .ret_resolve_grammar_items_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_grammar_items_names (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) : KayoBody kayo_resolve_grammar_items_namesIn kayo_resolve_grammar_items_namesOut Empty (Except String Unit) :=
  KayoBody.finish ((match ds with | [] => (pure (Except.ok ())) | (d :: rest) => (do let __k_lv_20 ← (do let __k_tr_0 ← (match d with | (KGrammarItemDecl.RuleEmpty rhs) => (KayoBody.lift (__kayo_fn_resolve_grammar_rhs_names rhs locals env)) | (KGrammarItemDecl.RuleLead s syms rhs) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_resolve_grammar_sym_names s locals env)); KayoBody.err __k_tr_1); (let l1 := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_resolve_grammar_syms_names syms l1 env)); KayoBody.err __k_tr_3); (let l2 := __k_lv_4; (KayoBody.lift (__kayo_fn_resolve_grammar_rhs_names rhs l2 env)))))) | (KGrammarItemDecl.IdentRule id tail) => (match tail with | (KGrammarIdentTail.NonTermBlock _ sub) | (KGrammarIdentTail.NonTermBlockSelf sub) => ((__kayo_req_resolve_grammar_items_names sub locals env)) | (KGrammarIdentTail.ParamNonTermBlock ps _ sub) => (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_bind_params_names_set ps locals)); (__kayo_req_resolve_grammar_items_names sub __k_arg_5 env)) | (KGrammarIdentTail.TokCapRule v syms rhs) => (do let __k_lv_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_resolve_grammar_syms_names syms (KayoSet.insert locals v) env)); KayoBody.err __k_tr_6); (let l2 := __k_lv_7; (KayoBody.lift (__kayo_fn_resolve_grammar_rhs_names rhs l2 env)))) | (KGrammarIdentTail.TokVariantRule _ vs syms rhs) => (do let __k_lv_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_resolve_grammar_syms_names syms (__kayo_fn_bind_str_list_set (__kayo_fn_id_list_vec vs) locals) env)); KayoBody.err __k_tr_8); (let l2 := __k_lv_9; (KayoBody.lift (__kayo_fn_resolve_grammar_rhs_names rhs l2 env)))) | (KGrammarIdentTail.TypedCallRule _ args syms rhs) => (do let __k_lv_11 ← (do let __k_tr_10 ← (KayoBody.lift (__kayo_fn_resolve_expr_list_names args locals env)); KayoBody.err __k_tr_10); (do let __k_lv_13 ← (do let __k_tr_12 ← (KayoBody.lift (__kayo_fn_resolve_grammar_syms_names syms (KayoSet.insert locals id) env)); KayoBody.err __k_tr_12); (let l2 := __k_lv_13; (KayoBody.lift (__kayo_fn_resolve_grammar_rhs_names rhs l2 env))))) | (KGrammarIdentTail.ByteReadRule _ _ opt_args syms rhs) => (do let __k_lv_15 ← (do let __k_tr_14 ← (match opt_args with | (KOptCallArgs.Some args) => (KayoBody.lift (__kayo_fn_resolve_expr_list_names args locals env)) | (KOptCallArgs.None ) => (pure (Except.ok ()))); KayoBody.err __k_tr_14); (do let __k_lv_17 ← (do let __k_tr_16 ← (KayoBody.lift (__kayo_fn_resolve_grammar_syms_names syms (KayoSet.insert locals id) env)); KayoBody.err __k_tr_16); (let l2 := __k_lv_17; (KayoBody.lift (__kayo_fn_resolve_grammar_rhs_names rhs l2 env))))) | (KGrammarIdentTail.TypedOneRule _ syms rhs) | (KGrammarIdentTail.TypedOptRule _ syms rhs) | (KGrammarIdentTail.TypedMany0Rule _ syms rhs) | (KGrammarIdentTail.TypedMany1Rule _ syms rhs) | (KGrammarIdentTail.TypedSep0Rule _ _ syms rhs) | (KGrammarIdentTail.TypedSep1Rule _ _ syms rhs) | (KGrammarIdentTail.TypedSep0TrailingRule _ _ syms rhs) | (KGrammarIdentTail.TypedSep1TrailingRule _ _ syms rhs) | (KGrammarIdentTail.NonTermRule syms rhs) => (do let __k_lv_19 ← (do let __k_tr_18 ← (KayoBody.lift (__kayo_fn_resolve_grammar_syms_names syms (KayoSet.insert locals id) env)); KayoBody.err __k_tr_18); (let l2 := __k_lv_19; (KayoBody.lift (__kayo_fn_resolve_grammar_rhs_names rhs l2 env))))) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_0); ((__kayo_req_resolve_grammar_items_names rest locals env)))) : KayoBody kayo_resolve_grammar_items_namesIn kayo_resolve_grammar_items_namesOut String (Except String Unit)) Except.error
def kayo_resolve_grammar_items_names_body : kayo_resolve_grammar_items_namesIn → KayoBody kayo_resolve_grammar_items_namesIn kayo_resolve_grammar_items_namesOut Empty kayo_resolve_grammar_items_namesOut
  | .call_resolve_grammar_items_names ds locals env => do let v ← __kayo_body_resolve_grammar_items_names ds locals env; pure (.ret_resolve_grammar_items_names v)
def kayo_resolve_grammar_items_names_step (r : kayo_resolve_grammar_items_namesIn → Outcome kayo_resolve_grammar_items_namesOut) (s : kayo_resolve_grammar_items_namesIn) := (kayo_resolve_grammar_items_names_body s).run r
theorem kayo_resolve_grammar_items_names_fuel_mono : FuelMono (runFuel kayo_resolve_grammar_items_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_grammar_items_names_body)
def __kayo_fn_resolve_grammar_items_names_fuel (fuel : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := do
  match ← runFuel kayo_resolve_grammar_items_names_step fuel (.call_resolve_grammar_items_names ds locals env) with
  | .ret_resolve_grammar_items_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_grammar_items_names := @__kayo_fn_resolve_grammar_items_names_fuel
def __kayo_fn_resolve_grammar_items_names (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) := __kayo_fn_resolve_grammar_items_names_fuel defaultFuel ds locals env
end
def __kayo_fn_law_body (ld : KLawDecl) : KayoRes KLawBody :=
  (match ld with | (KLawDecl.Law _ body) | (KLawDecl.LawUsing _ body _) | (KLawDecl.Premise _ body _) => (pure body))
def __kayo_fn_resolve_law_names (ld : KLawDecl) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_law_body ld)); (match __k_scrut_0 with | (KLawBody.ForallSlice es mname _ body) | (KLawBody.ForallSliceInst es mname _ _ body) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_machine_law_scope mname env)); (let scope := __k_lv_1; (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set (KPat.List es) (KayoSet.empty : KayoSet String))); (let binders := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← (pure (__kayo_fn_check_const_param_shadow binders scope)); KayoBody.err __k_tr_3); (KayoBody.lift (__kayo_fn_resolve_expr_names body binders scope))))))) | (KLawBody.Expr body) => (KayoBody.lift (__kayo_fn_resolve_expr_names body (KayoSet.empty : KayoSet String) env)) | (KLawBody.ForallVals ps body) => (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_bind_params_names_set ps (KayoSet.empty : KayoSet String))); KayoBody.lift (__kayo_fn_resolve_expr_names body __k_arg_5 env)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_resolve_hook_items_names (hs : (List KHookItem)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match hs with | [] => (pure (Except.ok ())) | ((KHookItem.Law ld) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_law_names ld env)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_resolve_hook_items_names rest env))) | (_ :: rest) => (KayoBody.lift (__kayo_fn_resolve_hook_items_names rest env))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_resolve_laws_names (ls : (List KLawDecl)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure ls); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev ld => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (KayoBody.lift (__kayo_fn_resolve_law_names ld env)))) __k_fi_1) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_resolve_rule_diffs_names (diffs : (List KTapeDiff)) (locals : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match diffs with | [] => (pure (Except.ok ())) | ((KTapeDiff.Write _ _ e) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_expr_names e locals env)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_resolve_rule_diffs_names rest locals env))) | ((KTapeDiff.Read _ _) :: rest) => (KayoBody.lift (__kayo_fn_resolve_rule_diffs_names rest locals env))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_resolve_machine_items_names (items : (List KMachineItem)) (tape_names : (KayoSet String)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match items with | [] => (pure (Except.ok ())) | ((KMachineItem.Rule (KRuleDecl.Pure _ opt_ps _ expr)) :: rest) => (do let __k_lv_3 ← (do let __k_tr_0 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_rule_params_vec opt_ps)); KayoLift.kLift (__kayo_fn_bind_params_names_set __k_arg_1 (KayoSet.empty : KayoSet String))); pure (__kayo_fn_check_const_param_shadow __k_arg_2 env)); KayoBody.err __k_tr_0); (do let __k_lv_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_rule_params_vec opt_ps)); KayoLift.kLift (__kayo_fn_bind_params_names_set __k_arg_4 tape_names)); (let b0 := __k_lv_5; (do let __k_lv_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_resolve_expr_names expr b0 env)); KayoBody.err __k_tr_6); (KayoBody.lift (__kayo_fn_resolve_machine_items_names rest tape_names env)))))) | ((KMachineItem.Rule (KRuleDecl.Rule _ opt_ps _ rbody opt_wh)) :: rest) => (do let __k_lv_8 ← (KayoLift.kLift (__kayo_fn_rule_body_trans rbody)); (let trans_opt := __k_lv_8; (do let __k_lv_15 ← (do let __k_tr_9 ← (do let __k_arg_14 ← (do let __k_arg_10 ← (KayoLift.kLift (__kayo_fn_rule_body_diffs rbody)); let __k_arg_13 ← (do let __k_arg_11 ← (KayoLift.kLift (__kayo_fn_rule_params_vec opt_ps)); let __k_arg_12 ← (match trans_opt with | (Option.some (sp, _)) => (KayoBody.lift (__kayo_fn_bind_state_pat_names_set sp (KayoSet.empty : KayoSet String))) | Option.none => (pure (KayoSet.empty : KayoSet String))); KayoLift.kLift (__kayo_fn_bind_params_names_set __k_arg_11 __k_arg_12)); KayoBody.lift (__kayo_fn_bind_diffs_names_set __k_arg_10 __k_arg_13)); pure (__kayo_fn_check_const_param_shadow __k_arg_14 env)); KayoBody.err __k_tr_9); (do let __k_lv_17 ← (do let __k_arg_16 ← (KayoLift.kLift (__kayo_fn_rule_params_vec opt_ps)); KayoLift.kLift (__kayo_fn_bind_params_names_set __k_arg_16 tape_names)); (let b0 := __k_lv_17; (do let __k_lv_18 ← (match trans_opt with | (Option.some (sp, _)) => (KayoBody.lift (__kayo_fn_bind_state_pat_names_set sp b0)) | Option.none => (pure b0)); (let b1 := __k_lv_18; (do let __k_lv_19 ← (KayoLift.kLift (__kayo_fn_rule_body_diffs rbody)); (let diffs := __k_lv_19; (do let __k_lv_20 ← (KayoBody.lift (__kayo_fn_bind_diffs_names_set diffs b1)); (let b2 := __k_lv_20; (do let __k_lv_22 ← (match opt_wh with | (Option.some wb) => (do let __k_tr_21 ← (KayoBody.lift (__kayo_fn_resolve_block_names_env wb b2 env)); KayoBody.err __k_tr_21) | Option.none => (pure b2)); (let b3 := __k_lv_22; (do let __k_lv_25 ← (do let __k_tr_23 ← (match trans_opt with | (Option.some (_, to_e)) => (do let __k_arg_24 ← (KayoLift.kLift (__kayo_fn_state_value to_e)); KayoBody.lift (__kayo_fn_resolve_expr_names __k_arg_24 b3 env)) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_23); (do let __k_lv_27 ← (do let __k_tr_26 ← (KayoBody.lift (__kayo_fn_resolve_rule_diffs_names diffs b3 env)); KayoBody.err __k_tr_26); (KayoBody.lift (__kayo_fn_resolve_machine_items_names rest tape_names env))))))))))))))))) | (_ :: rest) => (KayoBody.lift (__kayo_fn_resolve_machine_items_names rest tape_names env))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] def __kayo_fn_resolve_top_items_names (items : (List KTopItem)) (env : CheckEnv) (mtapes : (KayoMap String (List String))) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match items with | [] => (pure (Except.ok ())) | (it :: rest) => (do let __k_lv_30 ← (do let __k_tr_0 ← (match it with | (KTopItem.Const _ _ val) => (KayoBody.lift (__kayo_fn_resolve_expr_names val (KayoSet.empty : KayoSet String) env)) | (KTopItem.Fn (KFnDecl.Fn attrs _ tps ps _ req body)) | (KTopItem.Fn (KFnDecl.TransparentFn attrs _ tps ps _ req body)) | (KTopItem.Fn (KFnDecl.PartialFn attrs _ tps ps _ req body)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn attrs _ tps ps _ req body)) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_with_const_params (__kayo_fn_v2_generic_params tps) env)); (let scope := __k_lv_1; (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_bind_params_names_set ps (KayoSet.empty : KayoSet String))); (let b := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← (pure (__kayo_fn_check_const_param_shadow b scope)); KayoBody.err __k_tr_3); (do let __k_lv_6 ← (do let __k_tr_5 ← (match req with | (Option.some r) => (KayoBody.lift (__kayo_fn_resolve_expr_names r b scope)) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_5); (do let __k_lv_8 ← (do let __k_tr_7 ← (KayoBody.lift (__kayo_fn_resolve_attrs_names attrs b scope)); KayoBody.err __k_tr_7); (do let __k_lv_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_resolve_block_names_env body b scope)); KayoBody.err __k_tr_9); (pure (Except.ok ())))))))))) | (KTopItem.Query _ ps _ body) => (do let __k_lv_13 ← (do let __k_tr_11 ← (do let __k_arg_12 ← (KayoLift.kLift (__kayo_fn_bind_params_names_set ps (KayoSet.empty : KayoSet String))); KayoBody.lift (__kayo_fn_resolve_block_names_env body __k_arg_12 env)); KayoBody.err __k_tr_11); (pure (Except.ok ()))) | (KTopItem.Law ld) => (KayoBody.lift (__kayo_fn_resolve_law_names ld env)) | (KTopItem.Effect _ g hs) => (do let __k_arg_14 ← (KayoLift.kLift (__kayo_fn_with_const_params (__kayo_fn_v2_generic_params g) env)); KayoBody.lift (__kayo_fn_resolve_hook_items_names hs __k_arg_14)) | (KTopItem.Grammar _ _ _ ds) => (KayoBody.lift (__kayo_fn_resolve_grammar_items_names ds (KayoSet.empty : KayoSet String) env)) | (KTopItem.LawGroup _ _ ls) => (KayoBody.lift (__kayo_fn_resolve_laws_names ls env)) | (KTopItem.Abi _ _ its) => (do let __k_arg_19 ← (do let __k_fl_15 ← (pure its); let __k_fi_16 ← (pure ([] : List KLawDecl)); __k_fl_15.foldlM (fun __fold_acc_0 __fold_el_1 => (let ai := __fold_el_1; (do let __k_scrut_18 ← (match ai with | (KAbiItem.Law l) => (pure (Option.some l)) | _ => (pure Option.none)); (match __k_scrut_18 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_16); KayoBody.lift (__kayo_fn_resolve_laws_names __k_arg_19 env)) | (KTopItem.Machine md) => (do let __k_lv_22 ← (do let __k_arg_21 ← (do let __k_fb_20 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); pure (__k_fb_20).fst); KayoLift.kLift (__kayo_fn_with_const_params __k_arg_21 env)); (let scope := __k_lv_22; (do let __k_lv_25 ← (do let __k_arg_24 ← (do let __k_k_23 ← (KayoLift.kLift (__kayo_fn_v2_machine_name md)); pure (KayoMap.getOr mtapes __k_k_23 ([] : List String))); pure (__kayo_fn_bind_str_list_set __k_arg_24 (KayoSet.empty : KayoSet String))); (let names := __k_lv_25; (do let __k_lv_27 ← (do let __k_tr_26 ← (pure (__kayo_fn_check_const_param_shadow names scope)); KayoBody.err __k_tr_26); (do let __k_arg_29 ← (do let __k_fb_28 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); pure (__k_fb_28).snd); KayoBody.lift (__kayo_fn_resolve_machine_items_names __k_arg_29 names scope))))))) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_resolve_top_items_names rest env mtapes)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_items (prog : KProgram) (initial : CheckEnv) : Outcome (Except String CheckEnv) :=
  (KayoBody.finish ((match prog with | (KProgram.Program pub_items tests) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_strip_pub pub_items)); (let items := __k_lv_0; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_collect_decls items initial)); (let env0 := __k_lv_1; (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_build_all_machine_tapes items initial)); (let mtapes := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_resolve_top_items_names items env0 mtapes)); KayoBody.err __k_tr_3); (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_resolve_tests_names tests env0)); KayoBody.err __k_tr_5); (do let __k_lv_8 ← (do let __k_tr_7 ← (KayoBody.lift (__kayo_fn_check_top_items items env0)); KayoBody.err __k_tr_7); (let env1 := __k_lv_8; (do let __k_lv_13 ← (do let __k_fl_9 ← (pure items); let __k_fi_10 ← (pure ([] : List (String × KTopItem))); __k_fl_9.foldlM (fun __fold_acc_0 __fold_el_1 => (let item := __fold_el_1; (do let __k_scrut_12 ← (match item with | (KTopItem.Query n _ _ _) | (KTopItem.Law (KLawDecl.Law n _)) | (KTopItem.Law (KLawDecl.LawUsing n _ _)) | (KTopItem.Law (KLawDecl.Premise n _ _)) => (pure (Option.some (n, item))) | _ => (pure Option.none)); (match __k_scrut_12 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_10); (let observers := __k_lv_13; (do let __k_lv_16 ← (do let __k_fl_14 ← (pure observers); let __k_fi_15 ← (pure (KayoMap.empty : KayoMap String Bool)); __k_fl_14.foldlM (fun acc entry => (pure (KayoMap.insert acc (entry).fst true))) __k_fi_15); (let pending := __k_lv_16; (do let __k_lv_18 ← (do let __k_tr_17 ← (KayoBody.lift (__kayo_fn_check_world2 observers ({ env1 with pending := pending } : CheckEnv))); KayoBody.err __k_tr_17); (do let __k_lv_20 ← (do let __k_tr_19 ← (KayoBody.lift (__kayo_fn_check_member_laws items env1)); KayoBody.err __k_tr_19); (do let __k_lv_22 ← (do let __k_tr_21 ← (KayoBody.lift (__kayo_fn_check_tests_static tests env1)); KayoBody.err __k_tr_21); (pure (Except.ok env1)))))))))))))))))))) : KayoBody Unit Unit String (Except String CheckEnv)) Except.error : KayoBody Unit Unit Empty (Except String CheckEnv)).run (fun _ => .timeout)
@[expose] section
inductive kayo_measured_fn_in_cycleIn where
  | call_measured_fn_in_cycle (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String)))))
inductive kayo_measured_fn_in_cycleOut where
  | ret_measured_fn_in_cycle : Bool → kayo_measured_fn_in_cycleOut
abbrev __kayo_req_measured_fn_in_cycle {ε : Type} (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) : KayoBody kayo_measured_fn_in_cycleIn kayo_measured_fn_in_cycleOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_measured_fn_in_cycle graph nodes)) fun
    | .ret_measured_fn_in_cycle v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_measured_fn_in_cycle (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) : KayoBody kayo_measured_fn_in_cycleIn kayo_measured_fn_in_cycleOut Empty Bool :=
  (match nodes with | [] => (pure false) | ((n, (true, callees)) :: rest) => (do let __k_sc_4 ← (do let __k_arg_3 ← (do let __k_fl_0 ← (pure callees); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let c := __fold_el_1; (if (c != n) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); KayoBody.lift (__kayo_fn_calls_reach graph __k_arg_3 n ([] : List String))); if __k_sc_4 then pure true else ((__kayo_req_measured_fn_in_cycle graph rest))) | (_ :: rest) => ((__kayo_req_measured_fn_in_cycle graph rest)))
def kayo_measured_fn_in_cycle_body : kayo_measured_fn_in_cycleIn → KayoBody kayo_measured_fn_in_cycleIn kayo_measured_fn_in_cycleOut Empty kayo_measured_fn_in_cycleOut
  | .call_measured_fn_in_cycle graph nodes => do let v ← __kayo_body_measured_fn_in_cycle graph nodes; pure (.ret_measured_fn_in_cycle v)
def kayo_measured_fn_in_cycle_step (r : kayo_measured_fn_in_cycleIn → Outcome kayo_measured_fn_in_cycleOut) (s : kayo_measured_fn_in_cycleIn) := (kayo_measured_fn_in_cycle_body s).run r
theorem kayo_measured_fn_in_cycle_fuel_mono : FuelMono (runFuel kayo_measured_fn_in_cycle_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_measured_fn_in_cycle_body)
def __kayo_fn_measured_fn_in_cycle_fuel (fuel : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) : Outcome Bool := do
  match ← runFuel kayo_measured_fn_in_cycle_step fuel (.call_measured_fn_in_cycle graph nodes) with
  | .ret_measured_fn_in_cycle v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_measured_fn_in_cycle := @__kayo_fn_measured_fn_in_cycle_fuel
def __kayo_fn_measured_fn_in_cycle (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) : Outcome Bool := __kayo_fn_measured_fn_in_cycle_fuel defaultFuel graph nodes
end
@[expose] section
inductive kayo_check_mutual_recursion_measuresIn where
  | call_check_mutual_recursion_measures (prog : KProgram)
inductive kayo_check_mutual_recursion_measuresOut where
  | ret_check_mutual_recursion_measures : (Except String Unit) → kayo_check_mutual_recursion_measuresOut
abbrev __kayo_req_check_mutual_recursion_measures {ε : Type} (prog : KProgram) : KayoBody kayo_check_mutual_recursion_measuresIn kayo_check_mutual_recursion_measuresOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_mutual_recursion_measures prog)) fun
    | .ret_check_mutual_recursion_measures v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_mutual_recursion_measures (prog : KProgram) : KayoBody kayo_check_mutual_recursion_measuresIn kayo_check_mutual_recursion_measuresOut Empty (Except String Unit) :=
  (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_strip_pub (__kayo_fn_program_items prog))); (let items := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_fn_call_graph items)); (let graph := __k_lv_1; (do let __k_lv_9 ← (do let __k_fl_2 ← (pure items); let __k_fi_3 ← (pure ([] : List (String × (Bool × (List String))))); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_8 ← (match it with | (KTopItem.Fn (KFnDecl.Fn attrs n _ _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentFn attrs n _ _ _ _ _)) => (do let __k_arg_7 ← (do let __k_t2_6 ← (do let __k_t1_5 ← (KayoLift.kLift (__kayo_fn_attrs_have_decreases attrs)); pure (__k_t1_5, (KayoMap.getOr graph n ([] : List String)))); pure (n, __k_t2_6)); pure (Option.some __k_arg_7)) | _ => (pure Option.none)); (match __k_scrut_8 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_3); (let nodes := __k_lv_9; (do let __k_if_10 ← (KayoBody.lift (__kayo_fn_measured_fn_in_cycle graph nodes)); if __k_if_10 then (pure (Except.error "mutual-recursion-measure")) else (pure (Except.ok ())))))))))
def kayo_check_mutual_recursion_measures_body : kayo_check_mutual_recursion_measuresIn → KayoBody kayo_check_mutual_recursion_measuresIn kayo_check_mutual_recursion_measuresOut Empty kayo_check_mutual_recursion_measuresOut
  | .call_check_mutual_recursion_measures prog => do let v ← __kayo_body_check_mutual_recursion_measures prog; pure (.ret_check_mutual_recursion_measures v)
def kayo_check_mutual_recursion_measures_step (r : kayo_check_mutual_recursion_measuresIn → Outcome kayo_check_mutual_recursion_measuresOut) (s : kayo_check_mutual_recursion_measuresIn) := (kayo_check_mutual_recursion_measures_body s).run r
theorem kayo_check_mutual_recursion_measures_fuel_mono : FuelMono (runFuel kayo_check_mutual_recursion_measures_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_mutual_recursion_measures_body)
def __kayo_fn_check_mutual_recursion_measures_fuel (fuel : Nat) (prog : KProgram) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_mutual_recursion_measures_step fuel (.call_check_mutual_recursion_measures prog) with
  | .ret_check_mutual_recursion_measures v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_mutual_recursion_measures := @__kayo_fn_check_mutual_recursion_measures_fuel
def __kayo_fn_check_mutual_recursion_measures (prog : KProgram) : Outcome (Except String Unit) := __kayo_fn_check_mutual_recursion_measures_fuel defaultFuel prog
end
@[expose] section
inductive kayo_try_ok_exprIn where
  | call_try_ok_expr (e : KExpr) (t : Bool)
  | call_try_ok_exprs (es : (List KExpr)) (t : Bool)
inductive kayo_try_ok_exprOut where
  | ret_try_ok_expr : Bool → kayo_try_ok_exprOut
  | ret_try_ok_exprs : Bool → kayo_try_ok_exprOut
abbrev __kayo_req_try_ok_expr {ε : Type} (e : KExpr) (t : Bool) : KayoBody kayo_try_ok_exprIn kayo_try_ok_exprOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_expr e t)) fun
    | .ret_try_ok_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_try_ok_exprs {ε : Type} (es : (List KExpr)) (t : Bool) : KayoBody kayo_try_ok_exprIn kayo_try_ok_exprOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_exprs es t)) fun
    | .ret_try_ok_exprs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_expr (e : KExpr) (t : Bool) : KayoBody kayo_try_ok_exprIn kayo_try_ok_exprOut Empty Bool :=
  (match e with | (KExpr.Try a) => (if t then ((__kayo_req_try_ok_expr a t)) else pure false) | (KExpr.Handle a arms) => (do let __k_sc_0 ← ((__kayo_req_try_ok_expr a t)); if __k_sc_0 then ((__kayo_req_try_ok_exprs (__kayo_fn_handle_arm_exprs arms) false)) else pure false) | other => (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_expr_children other)); (__kayo_req_try_ok_exprs __k_arg_1 t)))
def __kayo_body_try_ok_exprs (es : (List KExpr)) (t : Bool) : KayoBody kayo_try_ok_exprIn kayo_try_ok_exprOut Empty Bool :=
  (match es with | [] => (pure true) | (e :: rest) => (do let __k_sc_0 ← ((__kayo_req_try_ok_expr e t)); if __k_sc_0 then ((__kayo_req_try_ok_exprs rest t)) else pure false))
def kayo_try_ok_expr_body : kayo_try_ok_exprIn → KayoBody kayo_try_ok_exprIn kayo_try_ok_exprOut Empty kayo_try_ok_exprOut
  | .call_try_ok_expr e t => do let v ← __kayo_body_try_ok_expr e t; pure (.ret_try_ok_expr v)
  | .call_try_ok_exprs es t => do let v ← __kayo_body_try_ok_exprs es t; pure (.ret_try_ok_exprs v)
def kayo_try_ok_expr_step (r : kayo_try_ok_exprIn → Outcome kayo_try_ok_exprOut) (s : kayo_try_ok_exprIn) := (kayo_try_ok_expr_body s).run r
theorem kayo_try_ok_expr_fuel_mono : FuelMono (runFuel kayo_try_ok_expr_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_expr_body)
theorem kayo_try_ok_expr_step_eq (__r : kayo_try_ok_exprIn → Outcome kayo_try_ok_exprOut) (e : KExpr) (t : Bool) :
    kayo_try_ok_expr_step __r (.call_try_ok_expr e t) =
      KayoProg.run (do let v ← __kayo_body_try_ok_expr e t; pure (.ret_try_ok_expr v)) __r := rfl
abbrev kayo_try_ok_exprsIn := kayo_try_ok_exprIn
abbrev kayo_try_ok_exprsOut := kayo_try_ok_exprOut
abbrev kayo_try_ok_exprs_step := kayo_try_ok_expr_step
theorem kayo_try_ok_exprs_fuel_mono : FuelMono (runFuel kayo_try_ok_exprs_step) := kayo_try_ok_expr_fuel_mono
theorem kayo_try_ok_exprs_step_eq (__r : kayo_try_ok_exprIn → Outcome kayo_try_ok_exprOut) (es : (List KExpr)) (t : Bool) :
    kayo_try_ok_exprs_step __r (.call_try_ok_exprs es t) =
      KayoProg.run (do let v ← __kayo_body_try_ok_exprs es t; pure (.ret_try_ok_exprs v)) __r := rfl
def __kayo_fn_try_ok_expr_fuel (fuel : Nat) (e : KExpr) (t : Bool) : Outcome Bool := do
  match ← runFuel kayo_try_ok_expr_step fuel (.call_try_ok_expr e t) with
  | .ret_try_ok_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_expr := @__kayo_fn_try_ok_expr_fuel
def __kayo_fn_try_ok_expr (e : KExpr) (t : Bool) : Outcome Bool := __kayo_fn_try_ok_expr_fuel defaultFuel e t
def __kayo_fn_try_ok_exprs_fuel (fuel : Nat) (es : (List KExpr)) (t : Bool) : Outcome Bool := do
  match ← runFuel kayo_try_ok_expr_step fuel (.call_try_ok_exprs es t) with
  | .ret_try_ok_exprs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_exprs := @__kayo_fn_try_ok_exprs_fuel
def __kayo_fn_try_ok_exprs (es : (List KExpr)) (t : Bool) : Outcome Bool := __kayo_fn_try_ok_exprs_fuel defaultFuel es t
end
@[expose] section
inductive kayo_try_ok_blockIn where
  | call_try_ok_block (b : KBlock) (t : Bool)
inductive kayo_try_ok_blockOut where
  | ret_try_ok_block : Bool → kayo_try_ok_blockOut
abbrev __kayo_req_try_ok_block {ε : Type} (b : KBlock) (t : Bool) : KayoBody kayo_try_ok_blockIn kayo_try_ok_blockOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_block b t)) fun
    | .ret_try_ok_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_block (b : KBlock) (t : Bool) : KayoBody kayo_try_ok_blockIn kayo_try_ok_blockOut Empty Bool :=
  (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_block_exprs b)); KayoBody.lift (__kayo_fn_try_ok_exprs __k_arg_0 t))
def kayo_try_ok_block_body : kayo_try_ok_blockIn → KayoBody kayo_try_ok_blockIn kayo_try_ok_blockOut Empty kayo_try_ok_blockOut
  | .call_try_ok_block b t => do let v ← __kayo_body_try_ok_block b t; pure (.ret_try_ok_block v)
def kayo_try_ok_block_step (r : kayo_try_ok_blockIn → Outcome kayo_try_ok_blockOut) (s : kayo_try_ok_blockIn) := (kayo_try_ok_block_body s).run r
theorem kayo_try_ok_block_fuel_mono : FuelMono (runFuel kayo_try_ok_block_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_block_body)
def __kayo_fn_try_ok_block_fuel (fuel : Nat) (b : KBlock) (t : Bool) : Outcome Bool := do
  match ← runFuel kayo_try_ok_block_step fuel (.call_try_ok_block b t) with
  | .ret_try_ok_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_block := @__kayo_fn_try_ok_block_fuel
def __kayo_fn_try_ok_block (b : KBlock) (t : Bool) : Outcome Bool := __kayo_fn_try_ok_block_fuel defaultFuel b t
end
@[expose] section
inductive kayo_try_ok_hook_bindsIn where
  | call_try_ok_hook_binds (hbs : (List KHookBind))
inductive kayo_try_ok_hook_bindsOut where
  | ret_try_ok_hook_binds : Bool → kayo_try_ok_hook_bindsOut
abbrev __kayo_req_try_ok_hook_binds {ε : Type} (hbs : (List KHookBind)) : KayoBody kayo_try_ok_hook_bindsIn kayo_try_ok_hook_bindsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_hook_binds hbs)) fun
    | .ret_try_ok_hook_binds v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_hook_binds (hbs : (List KHookBind)) : KayoBody kayo_try_ok_hook_bindsIn kayo_try_ok_hook_bindsOut Empty Bool :=
  (match hbs with | [] => (pure true) | ((KHookBind.Bind _ _ args ret) :: rest) => (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_exprs args false)); if __k_sc_0 then (KayoBody.lift (__kayo_fn_try_ok_expr ret false)) else pure false); if __k_sc_1 then ((__kayo_req_try_ok_hook_binds rest)) else pure false))
def kayo_try_ok_hook_binds_body : kayo_try_ok_hook_bindsIn → KayoBody kayo_try_ok_hook_bindsIn kayo_try_ok_hook_bindsOut Empty kayo_try_ok_hook_bindsOut
  | .call_try_ok_hook_binds hbs => do let v ← __kayo_body_try_ok_hook_binds hbs; pure (.ret_try_ok_hook_binds v)
def kayo_try_ok_hook_binds_step (r : kayo_try_ok_hook_bindsIn → Outcome kayo_try_ok_hook_bindsOut) (s : kayo_try_ok_hook_bindsIn) := (kayo_try_ok_hook_binds_body s).run r
theorem kayo_try_ok_hook_binds_fuel_mono : FuelMono (runFuel kayo_try_ok_hook_binds_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_hook_binds_body)
def __kayo_fn_try_ok_hook_binds_fuel (fuel : Nat) (hbs : (List KHookBind)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_hook_binds_step fuel (.call_try_ok_hook_binds hbs) with
  | .ret_try_ok_hook_binds v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_hook_binds := @__kayo_fn_try_ok_hook_binds_fuel
def __kayo_fn_try_ok_hook_binds (hbs : (List KHookBind)) : Outcome Bool := __kayo_fn_try_ok_hook_binds_fuel defaultFuel hbs
end
@[expose] section
inductive kayo_try_ok_testsIn where
  | call_try_ok_tests (tests : (List KTestDecl))
inductive kayo_try_ok_testsOut where
  | ret_try_ok_tests : Bool → kayo_try_ok_testsOut
abbrev __kayo_req_try_ok_tests {ε : Type} (tests : (List KTestDecl)) : KayoBody kayo_try_ok_testsIn kayo_try_ok_testsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_tests tests)) fun
    | .ret_try_ok_tests v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_tests (tests : (List KTestDecl)) : KayoBody kayo_try_ok_testsIn kayo_try_ok_testsOut Empty Bool :=
  (match tests with | [] => (pure true) | ((KTestDecl.Test _ opt_wh body) :: rest) => (do let __k_lv_0 ← (match opt_wh with | (Option.some (KOptWith.With hbs)) => (KayoBody.lift (__kayo_fn_try_ok_hook_binds hbs)) | Option.none => (pure true)); (let wh_ok := __k_lv_0; (do let __k_sc_1 ← (if wh_ok then (KayoBody.lift (__kayo_fn_try_ok_block body false)) else pure false); if __k_sc_1 then ((__kayo_req_try_ok_tests rest)) else pure false))))
def kayo_try_ok_tests_body : kayo_try_ok_testsIn → KayoBody kayo_try_ok_testsIn kayo_try_ok_testsOut Empty kayo_try_ok_testsOut
  | .call_try_ok_tests tests => do let v ← __kayo_body_try_ok_tests tests; pure (.ret_try_ok_tests v)
def kayo_try_ok_tests_step (r : kayo_try_ok_testsIn → Outcome kayo_try_ok_testsOut) (s : kayo_try_ok_testsIn) := (kayo_try_ok_tests_body s).run r
theorem kayo_try_ok_tests_fuel_mono : FuelMono (runFuel kayo_try_ok_tests_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_tests_body)
def __kayo_fn_try_ok_tests_fuel (fuel : Nat) (tests : (List KTestDecl)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_tests_step fuel (.call_try_ok_tests tests) with
  | .ret_try_ok_tests v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_tests := @__kayo_fn_try_ok_tests_fuel
def __kayo_fn_try_ok_tests (tests : (List KTestDecl)) : Outcome Bool := __kayo_fn_try_ok_tests_fuel defaultFuel tests
end
@[expose] section
inductive kayo_try_ok_lawIn where
  | call_try_ok_law (l : KLawDecl)
inductive kayo_try_ok_lawOut where
  | ret_try_ok_law : Bool → kayo_try_ok_lawOut
abbrev __kayo_req_try_ok_law {ε : Type} (l : KLawDecl) : KayoBody kayo_try_ok_lawIn kayo_try_ok_lawOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_law l)) fun
    | .ret_try_ok_law v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_law (l : KLawDecl) : KayoBody kayo_try_ok_lawIn kayo_try_ok_lawOut Empty Bool :=
  (do let __k_lv_0 ← (match l with | (KLawDecl.Law _ b) | (KLawDecl.LawUsing _ b _) | (KLawDecl.Premise _ b _) => (pure b)); (let body := __k_lv_0; (match body with | (KLawBody.Expr e) => (KayoBody.lift (__kayo_fn_try_ok_expr e false)) | (KLawBody.ForallSlice _ _ _ e) | (KLawBody.ForallSliceInst _ _ _ _ e) => (KayoBody.lift (__kayo_fn_try_ok_expr e false)) | (KLawBody.ForallVals _ e) => (KayoBody.lift (__kayo_fn_try_ok_expr e false)))))
def kayo_try_ok_law_body : kayo_try_ok_lawIn → KayoBody kayo_try_ok_lawIn kayo_try_ok_lawOut Empty kayo_try_ok_lawOut
  | .call_try_ok_law l => do let v ← __kayo_body_try_ok_law l; pure (.ret_try_ok_law v)
def kayo_try_ok_law_step (r : kayo_try_ok_lawIn → Outcome kayo_try_ok_lawOut) (s : kayo_try_ok_lawIn) := (kayo_try_ok_law_body s).run r
theorem kayo_try_ok_law_fuel_mono : FuelMono (runFuel kayo_try_ok_law_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_law_body)
def __kayo_fn_try_ok_law_fuel (fuel : Nat) (l : KLawDecl) : Outcome Bool := do
  match ← runFuel kayo_try_ok_law_step fuel (.call_try_ok_law l) with
  | .ret_try_ok_law v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_law := @__kayo_fn_try_ok_law_fuel
def __kayo_fn_try_ok_law (l : KLawDecl) : Outcome Bool := __kayo_fn_try_ok_law_fuel defaultFuel l
end
@[expose] section
inductive kayo_try_ok_abi_itemsIn where
  | call_try_ok_abi_items (xs : (List KAbiItem))
inductive kayo_try_ok_abi_itemsOut where
  | ret_try_ok_abi_items : Bool → kayo_try_ok_abi_itemsOut
abbrev __kayo_req_try_ok_abi_items {ε : Type} (xs : (List KAbiItem)) : KayoBody kayo_try_ok_abi_itemsIn kayo_try_ok_abi_itemsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_abi_items xs)) fun
    | .ret_try_ok_abi_items v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_abi_items (xs : (List KAbiItem)) : KayoBody kayo_try_ok_abi_itemsIn kayo_try_ok_abi_itemsOut Empty Bool :=
  (match xs with | [] => (pure true) | ((KAbiItem.Law l) :: rest) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_law l)); if __k_sc_0 then ((__kayo_req_try_ok_abi_items rest)) else pure false) | (_ :: rest) => ((__kayo_req_try_ok_abi_items rest)))
def kayo_try_ok_abi_items_body : kayo_try_ok_abi_itemsIn → KayoBody kayo_try_ok_abi_itemsIn kayo_try_ok_abi_itemsOut Empty kayo_try_ok_abi_itemsOut
  | .call_try_ok_abi_items xs => do let v ← __kayo_body_try_ok_abi_items xs; pure (.ret_try_ok_abi_items v)
def kayo_try_ok_abi_items_step (r : kayo_try_ok_abi_itemsIn → Outcome kayo_try_ok_abi_itemsOut) (s : kayo_try_ok_abi_itemsIn) := (kayo_try_ok_abi_items_body s).run r
theorem kayo_try_ok_abi_items_fuel_mono : FuelMono (runFuel kayo_try_ok_abi_items_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_abi_items_body)
def __kayo_fn_try_ok_abi_items_fuel (fuel : Nat) (xs : (List KAbiItem)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_abi_items_step fuel (.call_try_ok_abi_items xs) with
  | .ret_try_ok_abi_items v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_abi_items := @__kayo_fn_try_ok_abi_items_fuel
def __kayo_fn_try_ok_abi_items (xs : (List KAbiItem)) : Outcome Bool := __kayo_fn_try_ok_abi_items_fuel defaultFuel xs
end
@[expose] section
inductive kayo_try_ok_attrsIn where
  | call_try_ok_attrs (attrs : (List KAttr))
inductive kayo_try_ok_attrsOut where
  | ret_try_ok_attrs : Bool → kayo_try_ok_attrsOut
abbrev __kayo_req_try_ok_attrs {ε : Type} (attrs : (List KAttr)) : KayoBody kayo_try_ok_attrsIn kayo_try_ok_attrsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_attrs attrs)) fun
    | .ret_try_ok_attrs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_attrs (attrs : (List KAttr)) : KayoBody kayo_try_ok_attrsIn kayo_try_ok_attrsOut Empty Bool :=
  (match attrs with | [] => (pure true) | ((KAttr.Decreases e) :: rest) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_expr e false)); if __k_sc_0 then ((__kayo_req_try_ok_attrs rest)) else pure false) | (_ :: rest) => ((__kayo_req_try_ok_attrs rest)))
def kayo_try_ok_attrs_body : kayo_try_ok_attrsIn → KayoBody kayo_try_ok_attrsIn kayo_try_ok_attrsOut Empty kayo_try_ok_attrsOut
  | .call_try_ok_attrs attrs => do let v ← __kayo_body_try_ok_attrs attrs; pure (.ret_try_ok_attrs v)
def kayo_try_ok_attrs_step (r : kayo_try_ok_attrsIn → Outcome kayo_try_ok_attrsOut) (s : kayo_try_ok_attrsIn) := (kayo_try_ok_attrs_body s).run r
theorem kayo_try_ok_attrs_fuel_mono : FuelMono (runFuel kayo_try_ok_attrs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_attrs_body)
def __kayo_fn_try_ok_attrs_fuel (fuel : Nat) (attrs : (List KAttr)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_attrs_step fuel (.call_try_ok_attrs attrs) with
  | .ret_try_ok_attrs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_attrs := @__kayo_fn_try_ok_attrs_fuel
def __kayo_fn_try_ok_attrs (attrs : (List KAttr)) : Outcome Bool := __kayo_fn_try_ok_attrs_fuel defaultFuel attrs
end
@[expose] section
inductive kayo_try_ok_fnIn where
  | call_try_ok_fn (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock)
inductive kayo_try_ok_fnOut where
  | ret_try_ok_fn : Bool → kayo_try_ok_fnOut
abbrev __kayo_req_try_ok_fn {ε : Type} (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) : KayoBody kayo_try_ok_fnIn kayo_try_ok_fnOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_fn attrs req body)) fun
    | .ret_try_ok_fn v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_fn (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) : KayoBody kayo_try_ok_fnIn kayo_try_ok_fnOut Empty Bool :=
  (do let __k_lv_0 ← (match req with | (Option.some r) => (KayoBody.lift (__kayo_fn_try_ok_expr r false)) | Option.none => (pure true)); (let req_ok := __k_lv_0; (do let __k_sc_1 ← (if req_ok then (KayoBody.lift (__kayo_fn_try_ok_attrs attrs)) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_try_ok_block body true)) else pure false)))
def kayo_try_ok_fn_body : kayo_try_ok_fnIn → KayoBody kayo_try_ok_fnIn kayo_try_ok_fnOut Empty kayo_try_ok_fnOut
  | .call_try_ok_fn attrs req body => do let v ← __kayo_body_try_ok_fn attrs req body; pure (.ret_try_ok_fn v)
def kayo_try_ok_fn_step (r : kayo_try_ok_fnIn → Outcome kayo_try_ok_fnOut) (s : kayo_try_ok_fnIn) := (kayo_try_ok_fn_body s).run r
theorem kayo_try_ok_fn_fuel_mono : FuelMono (runFuel kayo_try_ok_fn_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_fn_body)
def __kayo_fn_try_ok_fn_fuel (fuel : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) : Outcome Bool := do
  match ← runFuel kayo_try_ok_fn_step fuel (.call_try_ok_fn attrs req body) with
  | .ret_try_ok_fn v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_fn := @__kayo_fn_try_ok_fn_fuel
def __kayo_fn_try_ok_fn (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) : Outcome Bool := __kayo_fn_try_ok_fn_fuel defaultFuel attrs req body
end
@[expose] section
inductive kayo_try_ok_hook_itemsIn where
  | call_try_ok_hook_items (hs : (List KHookItem))
inductive kayo_try_ok_hook_itemsOut where
  | ret_try_ok_hook_items : Bool → kayo_try_ok_hook_itemsOut
abbrev __kayo_req_try_ok_hook_items {ε : Type} (hs : (List KHookItem)) : KayoBody kayo_try_ok_hook_itemsIn kayo_try_ok_hook_itemsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_hook_items hs)) fun
    | .ret_try_ok_hook_items v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_hook_items (hs : (List KHookItem)) : KayoBody kayo_try_ok_hook_itemsIn kayo_try_ok_hook_itemsOut Empty Bool :=
  (match hs with | [] => (pure true) | ((KHookItem.Law l) :: rest) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_law l)); if __k_sc_0 then ((__kayo_req_try_ok_hook_items rest)) else pure false) | (_ :: rest) => ((__kayo_req_try_ok_hook_items rest)))
def kayo_try_ok_hook_items_body : kayo_try_ok_hook_itemsIn → KayoBody kayo_try_ok_hook_itemsIn kayo_try_ok_hook_itemsOut Empty kayo_try_ok_hook_itemsOut
  | .call_try_ok_hook_items hs => do let v ← __kayo_body_try_ok_hook_items hs; pure (.ret_try_ok_hook_items v)
def kayo_try_ok_hook_items_step (r : kayo_try_ok_hook_itemsIn → Outcome kayo_try_ok_hook_itemsOut) (s : kayo_try_ok_hook_itemsIn) := (kayo_try_ok_hook_items_body s).run r
theorem kayo_try_ok_hook_items_fuel_mono : FuelMono (runFuel kayo_try_ok_hook_items_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_hook_items_body)
def __kayo_fn_try_ok_hook_items_fuel (fuel : Nat) (hs : (List KHookItem)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_hook_items_step fuel (.call_try_ok_hook_items hs) with
  | .ret_try_ok_hook_items v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_hook_items := @__kayo_fn_try_ok_hook_items_fuel
def __kayo_fn_try_ok_hook_items (hs : (List KHookItem)) : Outcome Bool := __kayo_fn_try_ok_hook_items_fuel defaultFuel hs
end
@[expose] section
inductive kayo_try_ok_lawsIn where
  | call_try_ok_laws (ls : (List KLawDecl))
inductive kayo_try_ok_lawsOut where
  | ret_try_ok_laws : Bool → kayo_try_ok_lawsOut
abbrev __kayo_req_try_ok_laws {ε : Type} (ls : (List KLawDecl)) : KayoBody kayo_try_ok_lawsIn kayo_try_ok_lawsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_laws ls)) fun
    | .ret_try_ok_laws v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_laws (ls : (List KLawDecl)) : KayoBody kayo_try_ok_lawsIn kayo_try_ok_lawsOut Empty Bool :=
  (match ls with | [] => (pure true) | (l :: rest) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_law l)); if __k_sc_0 then ((__kayo_req_try_ok_laws rest)) else pure false))
def kayo_try_ok_laws_body : kayo_try_ok_lawsIn → KayoBody kayo_try_ok_lawsIn kayo_try_ok_lawsOut Empty kayo_try_ok_lawsOut
  | .call_try_ok_laws ls => do let v ← __kayo_body_try_ok_laws ls; pure (.ret_try_ok_laws v)
def kayo_try_ok_laws_step (r : kayo_try_ok_lawsIn → Outcome kayo_try_ok_lawsOut) (s : kayo_try_ok_lawsIn) := (kayo_try_ok_laws_body s).run r
theorem kayo_try_ok_laws_fuel_mono : FuelMono (runFuel kayo_try_ok_laws_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_laws_body)
def __kayo_fn_try_ok_laws_fuel (fuel : Nat) (ls : (List KLawDecl)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_laws_step fuel (.call_try_ok_laws ls) with
  | .ret_try_ok_laws v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_laws := @__kayo_fn_try_ok_laws_fuel
def __kayo_fn_try_ok_laws (ls : (List KLawDecl)) : Outcome Bool := __kayo_fn_try_ok_laws_fuel defaultFuel ls
end
@[expose] section
inductive kayo_try_ok_opt_blockIn where
  | call_try_ok_opt_block (b : (Option KBlock)) (t : Bool)
inductive kayo_try_ok_opt_blockOut where
  | ret_try_ok_opt_block : Bool → kayo_try_ok_opt_blockOut
abbrev __kayo_req_try_ok_opt_block {ε : Type} (b : (Option KBlock)) (t : Bool) : KayoBody kayo_try_ok_opt_blockIn kayo_try_ok_opt_blockOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_opt_block b t)) fun
    | .ret_try_ok_opt_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_opt_block (b : (Option KBlock)) (t : Bool) : KayoBody kayo_try_ok_opt_blockIn kayo_try_ok_opt_blockOut Empty Bool :=
  (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_opt_block_exprs b)); KayoBody.lift (__kayo_fn_try_ok_exprs __k_arg_0 t))
def kayo_try_ok_opt_block_body : kayo_try_ok_opt_blockIn → KayoBody kayo_try_ok_opt_blockIn kayo_try_ok_opt_blockOut Empty kayo_try_ok_opt_blockOut
  | .call_try_ok_opt_block b t => do let v ← __kayo_body_try_ok_opt_block b t; pure (.ret_try_ok_opt_block v)
def kayo_try_ok_opt_block_step (r : kayo_try_ok_opt_blockIn → Outcome kayo_try_ok_opt_blockOut) (s : kayo_try_ok_opt_blockIn) := (kayo_try_ok_opt_block_body s).run r
theorem kayo_try_ok_opt_block_fuel_mono : FuelMono (runFuel kayo_try_ok_opt_block_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_opt_block_body)
def __kayo_fn_try_ok_opt_block_fuel (fuel : Nat) (b : (Option KBlock)) (t : Bool) : Outcome Bool := do
  match ← runFuel kayo_try_ok_opt_block_step fuel (.call_try_ok_opt_block b t) with
  | .ret_try_ok_opt_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_opt_block := @__kayo_fn_try_ok_opt_block_fuel
def __kayo_fn_try_ok_opt_block (b : (Option KBlock)) (t : Bool) : Outcome Bool := __kayo_fn_try_ok_opt_block_fuel defaultFuel b t
end
@[expose] section
inductive kayo_try_ok_field_initsIn where
  | call_try_ok_field_inits (fs : (List KFieldInit)) (t : Bool)
inductive kayo_try_ok_field_initsOut where
  | ret_try_ok_field_inits : Bool → kayo_try_ok_field_initsOut
abbrev __kayo_req_try_ok_field_inits {ε : Type} (fs : (List KFieldInit)) (t : Bool) : KayoBody kayo_try_ok_field_initsIn kayo_try_ok_field_initsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_field_inits fs t)) fun
    | .ret_try_ok_field_inits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_field_inits (fs : (List KFieldInit)) (t : Bool) : KayoBody kayo_try_ok_field_initsIn kayo_try_ok_field_initsOut Empty Bool :=
  (KayoBody.lift (__kayo_fn_try_ok_exprs (__kayo_fn_field_init_exprs fs) t))
def kayo_try_ok_field_inits_body : kayo_try_ok_field_initsIn → KayoBody kayo_try_ok_field_initsIn kayo_try_ok_field_initsOut Empty kayo_try_ok_field_initsOut
  | .call_try_ok_field_inits fs t => do let v ← __kayo_body_try_ok_field_inits fs t; pure (.ret_try_ok_field_inits v)
def kayo_try_ok_field_inits_step (r : kayo_try_ok_field_initsIn → Outcome kayo_try_ok_field_initsOut) (s : kayo_try_ok_field_initsIn) := (kayo_try_ok_field_inits_body s).run r
theorem kayo_try_ok_field_inits_fuel_mono : FuelMono (runFuel kayo_try_ok_field_inits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_field_inits_body)
def __kayo_fn_try_ok_field_inits_fuel (fuel : Nat) (fs : (List KFieldInit)) (t : Bool) : Outcome Bool := do
  match ← runFuel kayo_try_ok_field_inits_step fuel (.call_try_ok_field_inits fs t) with
  | .ret_try_ok_field_inits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_field_inits := @__kayo_fn_try_ok_field_inits_fuel
def __kayo_fn_try_ok_field_inits (fs : (List KFieldInit)) (t : Bool) : Outcome Bool := __kayo_fn_try_ok_field_inits_fuel defaultFuel fs t
end
@[expose] section
inductive kayo_try_ok_state_armsIn where
  | call_try_ok_state_arms (arms : (List KStateMatchArm))
  | call_try_ok_state_expr (se : KStateExpr)
inductive kayo_try_ok_state_armsOut where
  | ret_try_ok_state_arms : Bool → kayo_try_ok_state_armsOut
  | ret_try_ok_state_expr : Bool → kayo_try_ok_state_armsOut
abbrev __kayo_req_try_ok_state_arms {ε : Type} (arms : (List KStateMatchArm)) : KayoBody kayo_try_ok_state_armsIn kayo_try_ok_state_armsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_state_arms arms)) fun
    | .ret_try_ok_state_arms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_try_ok_state_expr {ε : Type} (se : KStateExpr) : KayoBody kayo_try_ok_state_armsIn kayo_try_ok_state_armsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_state_expr se)) fun
    | .ret_try_ok_state_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_state_arms (arms : (List KStateMatchArm)) : KayoBody kayo_try_ok_state_armsIn kayo_try_ok_state_armsOut Empty Bool :=
  (match arms with | [] => (pure true) | ((KStateMatchArm.Arm _ se) :: rest) => (do let __k_sc_0 ← ((__kayo_req_try_ok_state_expr se)); if __k_sc_0 then ((__kayo_req_try_ok_state_arms rest)) else pure false))
def __kayo_body_try_ok_state_expr (se : KStateExpr) : KayoBody kayo_try_ok_state_armsIn kayo_try_ok_state_armsOut Empty Bool :=
  (match se with | (KStateExpr.Unit _) => (pure true) | (KStateExpr.Tuple _ args) => (KayoBody.lift (__kayo_fn_try_ok_exprs args true)) | (KStateExpr.Struct _ fs) => (KayoBody.lift (__kayo_fn_try_ok_field_inits fs true)) | (KStateExpr.If (KCondExpr.Wrap c) a b) => (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_expr c true)); if __k_sc_0 then ((__kayo_req_try_ok_state_expr a)) else pure false); if __k_sc_1 then ((__kayo_req_try_ok_state_expr b)) else pure false) | (KStateExpr.Match (KCondExpr.Wrap c) arms) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_try_ok_expr c true)); if __k_sc_2 then ((__kayo_req_try_ok_state_arms arms)) else pure false))
def kayo_try_ok_state_arms_body : kayo_try_ok_state_armsIn → KayoBody kayo_try_ok_state_armsIn kayo_try_ok_state_armsOut Empty kayo_try_ok_state_armsOut
  | .call_try_ok_state_arms arms => do let v ← __kayo_body_try_ok_state_arms arms; pure (.ret_try_ok_state_arms v)
  | .call_try_ok_state_expr se => do let v ← __kayo_body_try_ok_state_expr se; pure (.ret_try_ok_state_expr v)
def kayo_try_ok_state_arms_step (r : kayo_try_ok_state_armsIn → Outcome kayo_try_ok_state_armsOut) (s : kayo_try_ok_state_armsIn) := (kayo_try_ok_state_arms_body s).run r
theorem kayo_try_ok_state_arms_fuel_mono : FuelMono (runFuel kayo_try_ok_state_arms_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_state_arms_body)
theorem kayo_try_ok_state_arms_step_eq (__r : kayo_try_ok_state_armsIn → Outcome kayo_try_ok_state_armsOut) (arms : (List KStateMatchArm)) :
    kayo_try_ok_state_arms_step __r (.call_try_ok_state_arms arms) =
      KayoProg.run (do let v ← __kayo_body_try_ok_state_arms arms; pure (.ret_try_ok_state_arms v)) __r := rfl
abbrev kayo_try_ok_state_exprIn := kayo_try_ok_state_armsIn
abbrev kayo_try_ok_state_exprOut := kayo_try_ok_state_armsOut
abbrev kayo_try_ok_state_expr_step := kayo_try_ok_state_arms_step
theorem kayo_try_ok_state_expr_fuel_mono : FuelMono (runFuel kayo_try_ok_state_expr_step) := kayo_try_ok_state_arms_fuel_mono
theorem kayo_try_ok_state_expr_step_eq (__r : kayo_try_ok_state_armsIn → Outcome kayo_try_ok_state_armsOut) (se : KStateExpr) :
    kayo_try_ok_state_expr_step __r (.call_try_ok_state_expr se) =
      KayoProg.run (do let v ← __kayo_body_try_ok_state_expr se; pure (.ret_try_ok_state_expr v)) __r := rfl
def __kayo_fn_try_ok_state_arms_fuel (fuel : Nat) (arms : (List KStateMatchArm)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_state_arms_step fuel (.call_try_ok_state_arms arms) with
  | .ret_try_ok_state_arms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_state_arms := @__kayo_fn_try_ok_state_arms_fuel
def __kayo_fn_try_ok_state_arms (arms : (List KStateMatchArm)) : Outcome Bool := __kayo_fn_try_ok_state_arms_fuel defaultFuel arms
def __kayo_fn_try_ok_state_expr_fuel (fuel : Nat) (se : KStateExpr) : Outcome Bool := do
  match ← runFuel kayo_try_ok_state_arms_step fuel (.call_try_ok_state_expr se) with
  | .ret_try_ok_state_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_state_expr := @__kayo_fn_try_ok_state_expr_fuel
def __kayo_fn_try_ok_state_expr (se : KStateExpr) : Outcome Bool := __kayo_fn_try_ok_state_expr_fuel defaultFuel se
end
@[expose] section
inductive kayo_try_ok_tape_diffsIn where
  | call_try_ok_tape_diffs (ds : (List KTapeDiff))
inductive kayo_try_ok_tape_diffsOut where
  | ret_try_ok_tape_diffs : Bool → kayo_try_ok_tape_diffsOut
abbrev __kayo_req_try_ok_tape_diffs {ε : Type} (ds : (List KTapeDiff)) : KayoBody kayo_try_ok_tape_diffsIn kayo_try_ok_tape_diffsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_tape_diffs ds)) fun
    | .ret_try_ok_tape_diffs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_tape_diffs (ds : (List KTapeDiff)) : KayoBody kayo_try_ok_tape_diffsIn kayo_try_ok_tape_diffsOut Empty Bool :=
  (match ds with | [] => (pure true) | ((KTapeDiff.Write _ _ e) :: rest) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_expr e true)); if __k_sc_0 then ((__kayo_req_try_ok_tape_diffs rest)) else pure false) | (_ :: rest) => ((__kayo_req_try_ok_tape_diffs rest)))
def kayo_try_ok_tape_diffs_body : kayo_try_ok_tape_diffsIn → KayoBody kayo_try_ok_tape_diffsIn kayo_try_ok_tape_diffsOut Empty kayo_try_ok_tape_diffsOut
  | .call_try_ok_tape_diffs ds => do let v ← __kayo_body_try_ok_tape_diffs ds; pure (.ret_try_ok_tape_diffs v)
def kayo_try_ok_tape_diffs_step (r : kayo_try_ok_tape_diffsIn → Outcome kayo_try_ok_tape_diffsOut) (s : kayo_try_ok_tape_diffsIn) := (kayo_try_ok_tape_diffs_body s).run r
theorem kayo_try_ok_tape_diffs_fuel_mono : FuelMono (runFuel kayo_try_ok_tape_diffs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_tape_diffs_body)
def __kayo_fn_try_ok_tape_diffs_fuel (fuel : Nat) (ds : (List KTapeDiff)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_tape_diffs_step fuel (.call_try_ok_tape_diffs ds) with
  | .ret_try_ok_tape_diffs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_tape_diffs := @__kayo_fn_try_ok_tape_diffs_fuel
def __kayo_fn_try_ok_tape_diffs (ds : (List KTapeDiff)) : Outcome Bool := __kayo_fn_try_ok_tape_diffs_fuel defaultFuel ds
end
@[expose] section
inductive kayo_try_ok_tape_or_initsIn where
  | call_try_ok_tape_or_inits (xs : (List KTapeOrInit))
inductive kayo_try_ok_tape_or_initsOut where
  | ret_try_ok_tape_or_inits : Bool → kayo_try_ok_tape_or_initsOut
abbrev __kayo_req_try_ok_tape_or_inits {ε : Type} (xs : (List KTapeOrInit)) : KayoBody kayo_try_ok_tape_or_initsIn kayo_try_ok_tape_or_initsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_tape_or_inits xs)) fun
    | .ret_try_ok_tape_or_inits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_tape_or_inits (xs : (List KTapeOrInit)) : KayoBody kayo_try_ok_tape_or_initsIn kayo_try_ok_tape_or_initsOut Empty Bool :=
  (match xs with | [] => (pure true) | ((KTapeOrInit.ReadOrInit _ e) :: rest) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_expr e true)); if __k_sc_0 then ((__kayo_req_try_ok_tape_or_inits rest)) else pure false) | ((KTapeOrInit.WriteExpr _ a b) :: rest) => (do let __k_sc_2 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_try_ok_expr a true)); if __k_sc_1 then (KayoBody.lift (__kayo_fn_try_ok_expr b true)) else pure false); if __k_sc_2 then ((__kayo_req_try_ok_tape_or_inits rest)) else pure false) | ((KTapeOrInit.WriteWild _ b) :: rest) => (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_try_ok_expr b true)); if __k_sc_3 then ((__kayo_req_try_ok_tape_or_inits rest)) else pure false) | (_ :: rest) => ((__kayo_req_try_ok_tape_or_inits rest)))
def kayo_try_ok_tape_or_inits_body : kayo_try_ok_tape_or_initsIn → KayoBody kayo_try_ok_tape_or_initsIn kayo_try_ok_tape_or_initsOut Empty kayo_try_ok_tape_or_initsOut
  | .call_try_ok_tape_or_inits xs => do let v ← __kayo_body_try_ok_tape_or_inits xs; pure (.ret_try_ok_tape_or_inits v)
def kayo_try_ok_tape_or_inits_step (r : kayo_try_ok_tape_or_initsIn → Outcome kayo_try_ok_tape_or_initsOut) (s : kayo_try_ok_tape_or_initsIn) := (kayo_try_ok_tape_or_inits_body s).run r
theorem kayo_try_ok_tape_or_inits_fuel_mono : FuelMono (runFuel kayo_try_ok_tape_or_inits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_tape_or_inits_body)
def __kayo_fn_try_ok_tape_or_inits_fuel (fuel : Nat) (xs : (List KTapeOrInit)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_tape_or_inits_step fuel (.call_try_ok_tape_or_inits xs) with
  | .ret_try_ok_tape_or_inits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_tape_or_inits := @__kayo_fn_try_ok_tape_or_inits_fuel
def __kayo_fn_try_ok_tape_or_inits (xs : (List KTapeOrInit)) : Outcome Bool := __kayo_fn_try_ok_tape_or_inits_fuel defaultFuel xs
end
@[expose] section
inductive kayo_try_ok_rule_bodyIn where
  | call_try_ok_rule_body (body : KRuleBody)
inductive kayo_try_ok_rule_bodyOut where
  | ret_try_ok_rule_body : Bool → kayo_try_ok_rule_bodyOut
abbrev __kayo_req_try_ok_rule_body {ε : Type} (body : KRuleBody) : KayoBody kayo_try_ok_rule_bodyIn kayo_try_ok_rule_bodyOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_rule_body body)) fun
    | .ret_try_ok_rule_body v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_rule_body (body : KRuleBody) : KayoBody kayo_try_ok_rule_bodyIn kayo_try_ok_rule_bodyOut Empty Bool :=
  (match body with | (KRuleBody.Plain ds) => (KayoBody.lift (__kayo_fn_try_ok_tape_diffs ds)) | (KRuleBody.TransTuple _ _ args ds) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_exprs args true)); if __k_sc_0 then (KayoBody.lift (__kayo_fn_try_ok_tape_diffs ds)) else pure false) | (KRuleBody.TransIf _ (KCondExpr.Wrap c) s1 s2 ds) => (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_try_ok_expr c true)); if __k_sc_1 then (KayoBody.lift (__kayo_fn_try_ok_state_expr s1)) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_try_ok_state_expr s2)) else pure false); if __k_sc_3 then (KayoBody.lift (__kayo_fn_try_ok_tape_diffs ds)) else pure false) | (KRuleBody.TransMatch _ (KCondExpr.Wrap c) arms ds) => (do let __k_sc_5 ← (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_try_ok_expr c true)); if __k_sc_4 then (KayoBody.lift (__kayo_fn_try_ok_state_arms arms)) else pure false); if __k_sc_5 then (KayoBody.lift (__kayo_fn_try_ok_tape_diffs ds)) else pure false) | (KRuleBody.TransBrace _ _ xs (KRuleSecondBrace.None )) => (KayoBody.lift (__kayo_fn_try_ok_tape_or_inits xs)) | (KRuleBody.TransBrace _ _ xs (KRuleSecondBrace.Diffs ds)) => (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_try_ok_tape_or_inits xs)); if __k_sc_6 then (KayoBody.lift (__kayo_fn_try_ok_tape_diffs ds)) else pure false))
def kayo_try_ok_rule_body_body : kayo_try_ok_rule_bodyIn → KayoBody kayo_try_ok_rule_bodyIn kayo_try_ok_rule_bodyOut Empty kayo_try_ok_rule_bodyOut
  | .call_try_ok_rule_body body => do let v ← __kayo_body_try_ok_rule_body body; pure (.ret_try_ok_rule_body v)
def kayo_try_ok_rule_body_step (r : kayo_try_ok_rule_bodyIn → Outcome kayo_try_ok_rule_bodyOut) (s : kayo_try_ok_rule_bodyIn) := (kayo_try_ok_rule_body_body s).run r
theorem kayo_try_ok_rule_body_fuel_mono : FuelMono (runFuel kayo_try_ok_rule_body_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_rule_body_body)
def __kayo_fn_try_ok_rule_body_fuel (fuel : Nat) (body : KRuleBody) : Outcome Bool := do
  match ← runFuel kayo_try_ok_rule_body_step fuel (.call_try_ok_rule_body body) with
  | .ret_try_ok_rule_body v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_rule_body := @__kayo_fn_try_ok_rule_body_fuel
def __kayo_fn_try_ok_rule_body (body : KRuleBody) : Outcome Bool := __kayo_fn_try_ok_rule_body_fuel defaultFuel body
end
@[expose] section
inductive kayo_try_ok_machine_itemsIn where
  | call_try_ok_machine_items (items : (List KMachineItem))
inductive kayo_try_ok_machine_itemsOut where
  | ret_try_ok_machine_items : Bool → kayo_try_ok_machine_itemsOut
abbrev __kayo_req_try_ok_machine_items {ε : Type} (items : (List KMachineItem)) : KayoBody kayo_try_ok_machine_itemsIn kayo_try_ok_machine_itemsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_machine_items items)) fun
    | .ret_try_ok_machine_items v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_machine_items (items : (List KMachineItem)) : KayoBody kayo_try_ok_machine_itemsIn kayo_try_ok_machine_itemsOut Empty Bool :=
  (match items with | [] => (pure true) | ((KMachineItem.Rule (KRuleDecl.Rule _ _ _ body guard)) :: rest) => (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_rule_body body)); if __k_sc_0 then (KayoBody.lift (__kayo_fn_try_ok_opt_block guard true)) else pure false); if __k_sc_1 then ((__kayo_req_try_ok_machine_items rest)) else pure false) | ((KMachineItem.Rule (KRuleDecl.Pure _ _ _ expr)) :: rest) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_try_ok_expr expr true)); if __k_sc_2 then ((__kayo_req_try_ok_machine_items rest)) else pure false) | (_ :: rest) => ((__kayo_req_try_ok_machine_items rest)))
def kayo_try_ok_machine_items_body : kayo_try_ok_machine_itemsIn → KayoBody kayo_try_ok_machine_itemsIn kayo_try_ok_machine_itemsOut Empty kayo_try_ok_machine_itemsOut
  | .call_try_ok_machine_items items => do let v ← __kayo_body_try_ok_machine_items items; pure (.ret_try_ok_machine_items v)
def kayo_try_ok_machine_items_step (r : kayo_try_ok_machine_itemsIn → Outcome kayo_try_ok_machine_itemsOut) (s : kayo_try_ok_machine_itemsIn) := (kayo_try_ok_machine_items_body s).run r
theorem kayo_try_ok_machine_items_fuel_mono : FuelMono (runFuel kayo_try_ok_machine_items_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_machine_items_body)
def __kayo_fn_try_ok_machine_items_fuel (fuel : Nat) (items : (List KMachineItem)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_machine_items_step fuel (.call_try_ok_machine_items items) with
  | .ret_try_ok_machine_items v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_machine_items := @__kayo_fn_try_ok_machine_items_fuel
def __kayo_fn_try_ok_machine_items (items : (List KMachineItem)) : Outcome Bool := __kayo_fn_try_ok_machine_items_fuel defaultFuel items
end
@[expose] section
inductive kayo_try_ok_refine_fieldsIn where
  | call_try_ok_refine_fields (fs : (List KRefineField))
inductive kayo_try_ok_refine_fieldsOut where
  | ret_try_ok_refine_fields : Bool → kayo_try_ok_refine_fieldsOut
abbrev __kayo_req_try_ok_refine_fields {ε : Type} (fs : (List KRefineField)) : KayoBody kayo_try_ok_refine_fieldsIn kayo_try_ok_refine_fieldsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_refine_fields fs)) fun
    | .ret_try_ok_refine_fields v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_refine_fields (fs : (List KRefineField)) : KayoBody kayo_try_ok_refine_fieldsIn kayo_try_ok_refine_fieldsOut Empty Bool :=
  (match fs with | [] => (pure true) | ((KRefineField.Map e) :: rest) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_expr e false)); if __k_sc_0 then ((__kayo_req_try_ok_refine_fields rest)) else pure false) | (_ :: rest) => ((__kayo_req_try_ok_refine_fields rest)))
def kayo_try_ok_refine_fields_body : kayo_try_ok_refine_fieldsIn → KayoBody kayo_try_ok_refine_fieldsIn kayo_try_ok_refine_fieldsOut Empty kayo_try_ok_refine_fieldsOut
  | .call_try_ok_refine_fields fs => do let v ← __kayo_body_try_ok_refine_fields fs; pure (.ret_try_ok_refine_fields v)
def kayo_try_ok_refine_fields_step (r : kayo_try_ok_refine_fieldsIn → Outcome kayo_try_ok_refine_fieldsOut) (s : kayo_try_ok_refine_fieldsIn) := (kayo_try_ok_refine_fields_body s).run r
theorem kayo_try_ok_refine_fields_fuel_mono : FuelMono (runFuel kayo_try_ok_refine_fields_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_refine_fields_body)
def __kayo_fn_try_ok_refine_fields_fuel (fuel : Nat) (fs : (List KRefineField)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_refine_fields_step fuel (.call_try_ok_refine_fields fs) with
  | .ret_try_ok_refine_fields v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_refine_fields := @__kayo_fn_try_ok_refine_fields_fuel
def __kayo_fn_try_ok_refine_fields (fs : (List KRefineField)) : Outcome Bool := __kayo_fn_try_ok_refine_fields_fuel defaultFuel fs
end
@[expose] section
inductive kayo_try_ok_top_itemIn where
  | call_try_ok_top_item (item : KTopItem)
inductive kayo_try_ok_top_itemOut where
  | ret_try_ok_top_item : Bool → kayo_try_ok_top_itemOut
abbrev __kayo_req_try_ok_top_item {ε : Type} (item : KTopItem) : KayoBody kayo_try_ok_top_itemIn kayo_try_ok_top_itemOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_top_item item)) fun
    | .ret_try_ok_top_item v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_top_item (item : KTopItem) : KayoBody kayo_try_ok_top_itemIn kayo_try_ok_top_itemOut Empty Bool :=
  (match item with | (KTopItem.Pub inner) => ((__kayo_req_try_ok_top_item inner)) | (KTopItem.Const _ _ e) => (KayoBody.lift (__kayo_fn_try_ok_expr e false)) | (KTopItem.Fn (KFnDecl.Fn attrs _ _ _ _ req body)) => (KayoBody.lift (__kayo_fn_try_ok_fn attrs req body)) | (KTopItem.Fn (KFnDecl.PartialFn attrs _ _ _ _ req body)) => (KayoBody.lift (__kayo_fn_try_ok_fn attrs req body)) | (KTopItem.Fn (KFnDecl.TransparentFn attrs _ _ _ _ req body)) => (KayoBody.lift (__kayo_fn_try_ok_fn attrs req body)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn attrs _ _ _ _ req body)) => (KayoBody.lift (__kayo_fn_try_ok_fn attrs req body)) | (KTopItem.Machine (KMachineDecl.Machine _ _ _ _ items)) | (KTopItem.Machine (KMachineDecl.Typed _ _ _ _ _ items)) => (KayoBody.lift (__kayo_fn_try_ok_machine_items items)) | (KTopItem.Effect _ _ hs) => (KayoBody.lift (__kayo_fn_try_ok_hook_items hs)) | (KTopItem.Law l) => (KayoBody.lift (__kayo_fn_try_ok_law l)) | (KTopItem.Abi _ _ xs) => (KayoBody.lift (__kayo_fn_try_ok_abi_items xs)) | (KTopItem.LawGroup _ _ ls) => (KayoBody.lift (__kayo_fn_try_ok_laws ls)) | (KTopItem.Refinement _ _ _ _ fs _) => (KayoBody.lift (__kayo_fn_try_ok_refine_fields fs)) | (KTopItem.Query _ _ _ b) => (KayoBody.lift (__kayo_fn_try_ok_block b true)) | _ => (pure true))
def kayo_try_ok_top_item_body : kayo_try_ok_top_itemIn → KayoBody kayo_try_ok_top_itemIn kayo_try_ok_top_itemOut Empty kayo_try_ok_top_itemOut
  | .call_try_ok_top_item item => do let v ← __kayo_body_try_ok_top_item item; pure (.ret_try_ok_top_item v)
def kayo_try_ok_top_item_step (r : kayo_try_ok_top_itemIn → Outcome kayo_try_ok_top_itemOut) (s : kayo_try_ok_top_itemIn) := (kayo_try_ok_top_item_body s).run r
theorem kayo_try_ok_top_item_fuel_mono : FuelMono (runFuel kayo_try_ok_top_item_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_top_item_body)
def __kayo_fn_try_ok_top_item_fuel (fuel : Nat) (item : KTopItem) : Outcome Bool := do
  match ← runFuel kayo_try_ok_top_item_step fuel (.call_try_ok_top_item item) with
  | .ret_try_ok_top_item v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_top_item := @__kayo_fn_try_ok_top_item_fuel
def __kayo_fn_try_ok_top_item (item : KTopItem) : Outcome Bool := __kayo_fn_try_ok_top_item_fuel defaultFuel item
end
@[expose] section
inductive kayo_try_ok_top_itemsIn where
  | call_try_ok_top_items (items : (List KTopItem))
inductive kayo_try_ok_top_itemsOut where
  | ret_try_ok_top_items : Bool → kayo_try_ok_top_itemsOut
abbrev __kayo_req_try_ok_top_items {ε : Type} (items : (List KTopItem)) : KayoBody kayo_try_ok_top_itemsIn kayo_try_ok_top_itemsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_try_ok_top_items items)) fun
    | .ret_try_ok_top_items v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_ok_top_items (items : (List KTopItem)) : KayoBody kayo_try_ok_top_itemsIn kayo_try_ok_top_itemsOut Empty Bool :=
  (match items with | [] => (pure true) | (it :: rest) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_top_item it)); if __k_sc_0 then ((__kayo_req_try_ok_top_items rest)) else pure false))
def kayo_try_ok_top_items_body : kayo_try_ok_top_itemsIn → KayoBody kayo_try_ok_top_itemsIn kayo_try_ok_top_itemsOut Empty kayo_try_ok_top_itemsOut
  | .call_try_ok_top_items items => do let v ← __kayo_body_try_ok_top_items items; pure (.ret_try_ok_top_items v)
def kayo_try_ok_top_items_step (r : kayo_try_ok_top_itemsIn → Outcome kayo_try_ok_top_itemsOut) (s : kayo_try_ok_top_itemsIn) := (kayo_try_ok_top_items_body s).run r
theorem kayo_try_ok_top_items_fuel_mono : FuelMono (runFuel kayo_try_ok_top_items_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_ok_top_items_body)
def __kayo_fn_try_ok_top_items_fuel (fuel : Nat) (items : (List KTopItem)) : Outcome Bool := do
  match ← runFuel kayo_try_ok_top_items_step fuel (.call_try_ok_top_items items) with
  | .ret_try_ok_top_items v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_ok_top_items := @__kayo_fn_try_ok_top_items_fuel
def __kayo_fn_try_ok_top_items (items : (List KTopItem)) : Outcome Bool := __kayo_fn_try_ok_top_items_fuel defaultFuel items
end
def __kayo_fn_check_try_targets (prog : KProgram) : Outcome (Except String Unit) :=
  ((match prog with | (KProgram.Program items tests) => (do let __k_if_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_try_ok_top_items items)); if __k_sc_0 then (KayoBody.lift (__kayo_fn_try_ok_tests tests)) else pure false); if __k_if_1 then (pure (Except.ok ())) else (pure (Except.error "try-without-target")))) : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_type_params_unique (prog : KProgram) : KayoRes (Except String Unit) :=
  (match prog with | (KProgram.Program items _) => (KayoLift.kLift (__kayo_fn_check_generic_names items)))
def __kayo_fn_check_in_scope (prog : KProgram) (initial : CheckEnv) : Outcome (Except String CheckEnv) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_check_type_params_unique prog)); KayoBody.err __k_tr_0); (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_check_try_targets prog)); KayoBody.err __k_tr_2); (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_check_mutual_recursion_measures prog)); KayoBody.err __k_tr_4); (KayoBody.lift (__kayo_fn_check_items prog initial))))) : KayoBody Unit Unit String (Except String CheckEnv)) Except.error : KayoBody Unit Unit Empty (Except String CheckEnv)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_initial_states (items : (List KTopItem)) : KayoRes (Except String Unit) :=
  (do let __k_lv_4 ← (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ([] : List KMachineItem)); __k_fl_0.foldlM (fun acc it => (match it with | (KTopItem.Machine md) => (do let __k_b_3 ← (do let __k_fb_2 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); pure (__k_fb_2).snd); pure (acc ++ __k_b_3)) | _ => (pure acc))) __k_fi_1); (let members := __k_lv_4; (do let __k_if_7 ← (do let __k_fl_5 ← (pure members); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun bad mi => (if bad then pure true else (match mi with | (KMachineItem.States ((KVariantDecl.Unit _) :: _)) | (KMachineItem.States ((KVariantDecl.TermUnit _) :: _)) | (KMachineItem.States []) => (pure false) | (KMachineItem.States _) => (pure true) | _ => (pure false)))) __k_fi_6); if __k_if_7 then (pure (Except.error "ctor-arity-mismatch")) else (pure (Except.ok ())))))
def __kayo_fn_const_index_value (c : NamedConst) : (Except String KType) :=
  Id.run ((let __k_scrut_0 := (c).value; (match __k_scrut_0 with | (Option.some v) => (do let __k_if_1 ← (if (decide (v < (0 : Int))) then pure true else (pure (decide (v > (9223372036854775807 : Int))))); if __k_if_1 then (pure (Except.error "const-nat-out-of-range")) else (pure (Except.ok (KType.NatLit v)))) | Option.none => (pure (Except.error "type-mismatch")))) : Id (Except String KType))
@[expose] def __kayo_fn_v2_nat_form (t : KType) : Outcome (Option NatForm_m5check) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_v2_nat_terms t)); KayoBody.opt __k_tr_0); (let terms := __k_lv_1; (do let __k_arg_7 ← (do let __k_sf_6 ← (do let __k_fl_2 ← (pure (terms).entries); let __k_fi_3 ← (pure ([] : List (String × Int))); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_if_5 ← (if ((e).fst != "") then (pure ((e).snd != (0 : Int))) else pure false); if __k_if_5 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_3); pure ({ constant := (KayoMap.getOr terms "" (0 : Int)), terms := __k_sf_6 } : NatForm_m5check)); pure (Option.some __k_arg_7)))) : KayoBody Unit Unit Unit (Option NatForm_m5check)) (fun _ => Option.none) : KayoBody Unit Unit Empty (Option NatForm_m5check)).run (fun _ => .timeout)
def __kayo_fn_v2_nat_term (x : String) (k : Int) : KType :=
  (if (k == (1 : Int)) then (KType.Named x) else (KType.NatMul (KType.NatLit k) (KType.Named x)))
def __kayo_fn_v2_nat_type (form : NatForm_m5check) : KayoRes KType :=
  (let __k_scrut_0 := (form).terms; (match __k_scrut_0 with | [] => (pure (KType.NatLit (form).constant)) | ((x, k) :: rest) => (do let __k_lv_3 ← (do let __k_fl_1 ← (pure rest); let __k_fi_2 ← (pure (__kayo_fn_v2_nat_term x k)); __k_fl_1.foldlM (fun acc e => (pure (KType.NatAdd acc (__kayo_fn_v2_nat_term (e).fst (e).snd)))) __k_fi_2); (let sum := __k_lv_3; (if ((form).constant == (0 : Int)) then (pure sum) else (if (decide ((form).constant < (0 : Int))) then (do let __k_ca_5 ← (do let __k_ca_4 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (form).constant)); pure (KType.NatLit __k_ca_4)); pure (KType.NatSub sum __k_ca_5)) else (pure (KType.NatAdd sum (KType.NatLit (form).constant)))))))))
@[expose] section
inductive kayo_v2_normal_typeIn where
  | call_v2_normal_type (t : KType)
  | call_v2_normal_types (ts : KTypeList)
inductive kayo_v2_normal_typeOut where
  | ret_v2_normal_type : KType → kayo_v2_normal_typeOut
  | ret_v2_normal_types : KTypeList → kayo_v2_normal_typeOut
abbrev __kayo_req_v2_normal_type {ε : Type} (t : KType) : KayoBody kayo_v2_normal_typeIn kayo_v2_normal_typeOut ε KType :=
  KayoBody.bind (KayoBody.request (.call_v2_normal_type t)) fun
    | .ret_v2_normal_type v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_v2_normal_types {ε : Type} (ts : KTypeList) : KayoBody kayo_v2_normal_typeIn kayo_v2_normal_typeOut ε KTypeList :=
  KayoBody.bind (KayoBody.request (.call_v2_normal_types ts)) fun
    | .ret_v2_normal_types v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_normal_type (t : KType) : KayoBody kayo_v2_normal_typeIn kayo_v2_normal_typeOut Empty KType :=
  (match t with | (KType.Generic n args) => (do let __k_ca_0 ← ((__kayo_req_v2_normal_types args)); pure (KType.Generic n __k_ca_0)) | (KType.Tuple a rest) => (do let __k_ca_1 ← ((__kayo_req_v2_normal_type a)); let __k_ca_2 ← ((__kayo_req_v2_normal_types rest)); pure (KType.Tuple __k_ca_1 __k_ca_2)) | (KType.MachineStates m ss) => (do let __k_ca_3 ← ((__kayo_req_v2_normal_type m)); pure (KType.MachineStates __k_ca_3 ss)) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_v2_nat_form t)); (match __k_scrut_4 with | (Option.some form) => (KayoLift.kLift (__kayo_fn_v2_nat_type form)) | Option.none => (pure t))) | _ => (pure t))
def __kayo_body_v2_normal_types (ts : KTypeList) : KayoBody kayo_v2_normal_typeIn kayo_v2_normal_typeOut Empty KTypeList :=
  (match ts with | (KTypeList.Nil ) => (pure KTypeList.Nil) | (KTypeList.Single a) => (do let __k_ca_0 ← ((__kayo_req_v2_normal_type a)); pure (KTypeList.Single __k_ca_0)) | (KTypeList.Cons a (KTypeList.Nil )) => (do let __k_ca_1 ← ((__kayo_req_v2_normal_type a)); pure (KTypeList.Single __k_ca_1)) | (KTypeList.Cons a rest) => (do let __k_ca_2 ← ((__kayo_req_v2_normal_type a)); let __k_ca_3 ← ((__kayo_req_v2_normal_types rest)); pure (KTypeList.Cons __k_ca_2 __k_ca_3)))
def kayo_v2_normal_type_body : kayo_v2_normal_typeIn → KayoBody kayo_v2_normal_typeIn kayo_v2_normal_typeOut Empty kayo_v2_normal_typeOut
  | .call_v2_normal_type t => do let v ← __kayo_body_v2_normal_type t; pure (.ret_v2_normal_type v)
  | .call_v2_normal_types ts => do let v ← __kayo_body_v2_normal_types ts; pure (.ret_v2_normal_types v)
def kayo_v2_normal_type_step (r : kayo_v2_normal_typeIn → Outcome kayo_v2_normal_typeOut) (s : kayo_v2_normal_typeIn) := (kayo_v2_normal_type_body s).run r
theorem kayo_v2_normal_type_fuel_mono : FuelMono (runFuel kayo_v2_normal_type_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_normal_type_body)
theorem kayo_v2_normal_type_step_eq (__r : kayo_v2_normal_typeIn → Outcome kayo_v2_normal_typeOut) (t : KType) :
    kayo_v2_normal_type_step __r (.call_v2_normal_type t) =
      KayoProg.run (do let v ← __kayo_body_v2_normal_type t; pure (.ret_v2_normal_type v)) __r := rfl
abbrev kayo_v2_normal_typesIn := kayo_v2_normal_typeIn
abbrev kayo_v2_normal_typesOut := kayo_v2_normal_typeOut
abbrev kayo_v2_normal_types_step := kayo_v2_normal_type_step
theorem kayo_v2_normal_types_fuel_mono : FuelMono (runFuel kayo_v2_normal_types_step) := kayo_v2_normal_type_fuel_mono
theorem kayo_v2_normal_types_step_eq (__r : kayo_v2_normal_typeIn → Outcome kayo_v2_normal_typeOut) (ts : KTypeList) :
    kayo_v2_normal_types_step __r (.call_v2_normal_types ts) =
      KayoProg.run (do let v ← __kayo_body_v2_normal_types ts; pure (.ret_v2_normal_types v)) __r := rfl
def __kayo_fn_v2_normal_type_fuel (fuel : Nat) (t : KType) : Outcome KType := do
  match ← runFuel kayo_v2_normal_type_step fuel (.call_v2_normal_type t) with
  | .ret_v2_normal_type v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_normal_type := @__kayo_fn_v2_normal_type_fuel
def __kayo_fn_v2_normal_type (t : KType) : Outcome KType := __kayo_fn_v2_normal_type_fuel defaultFuel t
def __kayo_fn_v2_normal_types_fuel (fuel : Nat) (ts : KTypeList) : Outcome KTypeList := do
  match ← runFuel kayo_v2_normal_type_step fuel (.call_v2_normal_types ts) with
  | .ret_v2_normal_types v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_normal_types := @__kayo_fn_v2_normal_types_fuel
def __kayo_fn_v2_normal_types (ts : KTypeList) : Outcome KTypeList := __kayo_fn_v2_normal_types_fuel defaultFuel ts
end
@[expose] section
inductive kayo_nat_normal_formIn where
  | call_nat_normal_form (t : KType)
inductive kayo_nat_normal_formOut where
  | ret_nat_normal_form : KType → kayo_nat_normal_formOut
abbrev __kayo_req_nat_normal_form {ε : Type} (t : KType) : KayoBody kayo_nat_normal_formIn kayo_nat_normal_formOut ε KType :=
  KayoBody.bind (KayoBody.request (.call_nat_normal_form t)) fun
    | .ret_nat_normal_form v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_nat_normal_form (t : KType) : KayoBody kayo_nat_normal_formIn kayo_nat_normal_formOut Empty KType :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_v2_nat_terms t)); (match __k_scrut_0 with | (Option.some terms) => (do let __k_fl_1 ← (do let __k_fl_3 ← (pure (terms).entries); let __k_fi_4 ← (pure ([] : List (String × Int))); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_if_6 ← (if ((e).fst != "") then (pure ((e).snd == (0 : Int))) else pure false); if __k_if_6 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_4); let __k_fi_2 ← (KayoBody.lift (__kayo_fn_v2_normal_type t)); __k_fl_1.foldlM (fun acc e => (pure (KType.NatAdd acc (KType.NatMul (KType.NatLit (0 : Int)) (KType.Named (e).fst))))) __k_fi_2) | Option.none => (pure t)))
def kayo_nat_normal_form_body : kayo_nat_normal_formIn → KayoBody kayo_nat_normal_formIn kayo_nat_normal_formOut Empty kayo_nat_normal_formOut
  | .call_nat_normal_form t => do let v ← __kayo_body_nat_normal_form t; pure (.ret_nat_normal_form v)
def kayo_nat_normal_form_step (r : kayo_nat_normal_formIn → Outcome kayo_nat_normal_formOut) (s : kayo_nat_normal_formIn) := (kayo_nat_normal_form_body s).run r
theorem kayo_nat_normal_form_fuel_mono : FuelMono (runFuel kayo_nat_normal_form_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_nat_normal_form_body)
def __kayo_fn_nat_normal_form_fuel (fuel : Nat) (t : KType) : Outcome KType := do
  match ← runFuel kayo_nat_normal_form_step fuel (.call_nat_normal_form t) with
  | .ret_nat_normal_form v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_nat_normal_form := @__kayo_fn_nat_normal_form_fuel
def __kayo_fn_nat_normal_form (t : KType) : Outcome KType := __kayo_fn_nat_normal_form_fuel defaultFuel t
end
def __kayo_fn_machine_name (m : KType) : String :=
  Id.run ((match m with | (KType.Named n) | (KType.Generic n _) | (KType.MachineStates (KType.Named n) _) | (KType.MachineStates (KType.Generic n _) _) => (pure n) | _ => (pure "")) : Id String)
def __kayo_fn_v2_nat_form_fits (form : NatForm_m5check) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure ((form).terms ++ [("", (form).constant)])); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun fits e => (do let __k_sc_3 ← (if fits then (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (9223372036854775808 : Int))); pure (decide (__k_cmp_2 <= (e).snd))) else pure false); if __k_sc_3 then (pure (decide ((e).snd <= (9223372036854775807 : Int)))) else pure false)) __k_fi_1)
@[expose] section
inductive kayo_v2_nat_differencesIn where
  | call_v2_nat_differences (t : KType)
inductive kayo_v2_nat_differencesOut where
  | ret_v2_nat_differences : (List NatForm_m5check) → kayo_v2_nat_differencesOut
abbrev __kayo_req_v2_nat_differences {ε : Type} (t : KType) : KayoBody kayo_v2_nat_differencesIn kayo_v2_nat_differencesOut ε (List NatForm_m5check) :=
  KayoBody.bind (KayoBody.request (.call_v2_nat_differences t)) fun
    | .ret_v2_nat_differences v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_nat_differences (t : KType) : KayoBody kayo_v2_nat_differencesIn kayo_v2_nat_differencesOut Empty (List NatForm_m5check) :=
  (match t with | (KType.NatAdd a b) | (KType.NatMul a b) => (do let __k_a_0 ← ((__kayo_req_v2_nat_differences a)); let __k_b_1 ← ((__kayo_req_v2_nat_differences b)); pure (__k_a_0 ++ __k_b_1)) | (KType.NatSub a b) => (do let __k_a_4 ← (do let __k_a_2 ← ((__kayo_req_v2_nat_differences a)); let __k_b_3 ← ((__kayo_req_v2_nat_differences b)); pure (__k_a_2 ++ __k_b_3)); let __k_b_6 ← (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_v2_nat_form t)); (match __k_scrut_5 with | (Option.some form) => (pure [form]) | Option.none => (pure ([] : List NatForm_m5check)))); pure (__k_a_4 ++ __k_b_6)) | _ => (pure ([] : List NatForm_m5check)))
def kayo_v2_nat_differences_body : kayo_v2_nat_differencesIn → KayoBody kayo_v2_nat_differencesIn kayo_v2_nat_differencesOut Empty kayo_v2_nat_differencesOut
  | .call_v2_nat_differences t => do let v ← __kayo_body_v2_nat_differences t; pure (.ret_v2_nat_differences v)
def kayo_v2_nat_differences_step (r : kayo_v2_nat_differencesIn → Outcome kayo_v2_nat_differencesOut) (s : kayo_v2_nat_differencesIn) := (kayo_v2_nat_differences_body s).run r
theorem kayo_v2_nat_differences_fuel_mono : FuelMono (runFuel kayo_v2_nat_differences_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_nat_differences_body)
def __kayo_fn_v2_nat_differences_fuel (fuel : Nat) (t : KType) : Outcome (List NatForm_m5check) := do
  match ← runFuel kayo_v2_nat_differences_step fuel (.call_v2_nat_differences t) with
  | .ret_v2_nat_differences v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_nat_differences := @__kayo_fn_v2_nat_differences_fuel
def __kayo_fn_v2_nat_differences (t : KType) : Outcome (List NatForm_m5check) := __kayo_fn_v2_nat_differences_fuel defaultFuel t
end
def __kayo_fn_v2_nat_not_negative (form : NatForm_m5check) (bounds : (KayoMap String Int)) : Bool :=
  Id.run ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure (form).terms); let __k_fi_1 ← (pure (form).constant); __k_fl_0.foldlM (fun sum e => (pure ((sum : Int) + (((e).snd : Int) * (KayoMap.getOr bounds (e).fst (0 : Int)))))) __k_fi_1); (let least := __k_lv_2; (do let __k_fl_3 ← (pure (form).terms); let __k_fi_4 ← (pure (decide ((0 : Int) <= least))); __k_fl_3.foldlM (fun ok e => (if ok then (pure (decide ((0 : Int) <= (e).snd))) else pure false)) __k_fi_4))) : Id Bool)
def __kayo_checked_v2_nat_not_negative (form : NatForm_m5check) (bounds : (KayoMap String Int)) : KayoRes Bool :=
  (do let __k_lv_3 ← (do let __k_fl_0 ← (pure (form).terms); let __k_fi_1 ← (pure (form).constant); __k_fl_0.foldlM (fun sum e => (do let __k_b_2 ← (KayoLift.kLift (KayoInt.kMul (e).snd (KayoMap.getOr bounds (e).fst (0 : Int)))); KayoLift.kLift (KayoInt.kAdd sum __k_b_2))) __k_fi_1); (let least := __k_lv_3; (do let __k_fl_4 ← (pure (form).terms); let __k_fi_5 ← (pure (decide ((0 : Int) <= least))); __k_fl_4.foldlM (fun ok e => (if ok then (pure (decide ((0 : Int) <= (e).snd))) else pure false)) __k_fi_5)))
@[expose] section
inductive kayo_v2_nat_negativesIn where
  | call_v2_nat_negatives (t : KType)
inductive kayo_v2_nat_negativesOut where
  | ret_v2_nat_negatives : (List NatForm_m5check) → kayo_v2_nat_negativesOut
abbrev __kayo_req_v2_nat_negatives {ε : Type} (t : KType) : KayoBody kayo_v2_nat_negativesIn kayo_v2_nat_negativesOut ε (List NatForm_m5check) :=
  KayoBody.bind (KayoBody.request (.call_v2_nat_negatives t)) fun
    | .ret_v2_nat_negatives v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_nat_negatives (t : KType) : KayoBody kayo_v2_nat_negativesIn kayo_v2_nat_negativesOut Empty (List NatForm_m5check) :=
  (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_v2_nat_differences t)); let __k_fi_1 ← (pure ([] : List NatForm_m5check)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_if_4 ← (do let __k_nb_3 ← (KayoLift.kLift (__kayo_checked_v2_nat_not_negative d (KayoMap.empty : KayoMap String Int))); pure (!__k_nb_3)); if __k_if_4 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1)
def kayo_v2_nat_negatives_body : kayo_v2_nat_negativesIn → KayoBody kayo_v2_nat_negativesIn kayo_v2_nat_negativesOut Empty kayo_v2_nat_negativesOut
  | .call_v2_nat_negatives t => do let v ← __kayo_body_v2_nat_negatives t; pure (.ret_v2_nat_negatives v)
def kayo_v2_nat_negatives_step (r : kayo_v2_nat_negativesIn → Outcome kayo_v2_nat_negativesOut) (s : kayo_v2_nat_negativesIn) := (kayo_v2_nat_negatives_body s).run r
theorem kayo_v2_nat_negatives_fuel_mono : FuelMono (runFuel kayo_v2_nat_negatives_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_nat_negatives_body)
def __kayo_fn_v2_nat_negatives_fuel (fuel : Nat) (t : KType) : Outcome (List NatForm_m5check) := do
  match ← runFuel kayo_v2_nat_negatives_step fuel (.call_v2_nat_negatives t) with
  | .ret_v2_nat_negatives v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_nat_negatives := @__kayo_fn_v2_nat_negatives_fuel
def __kayo_fn_v2_nat_negatives (t : KType) : Outcome (List NatForm_m5check) := __kayo_fn_v2_nat_negatives_fuel defaultFuel t
end
@[expose] section
inductive kayo_v2_nat_fitsIn where
  | call_v2_nat_fits (t : KType)
inductive kayo_v2_nat_fitsOut where
  | ret_v2_nat_fits : Bool → kayo_v2_nat_fitsOut
abbrev __kayo_req_v2_nat_fits {ε : Type} (t : KType) : KayoBody kayo_v2_nat_fitsIn kayo_v2_nat_fitsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_v2_nat_fits t)) fun
    | .ret_v2_nat_fits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_nat_fits (t : KType) : KayoBody kayo_v2_nat_fitsIn kayo_v2_nat_fitsOut Empty Bool :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_v2_nat_form t)); (match __k_scrut_0 with | (Option.some form) => (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_v2_nat_negatives t)); let __k_fi_2 ← (KayoLift.kLift (__kayo_fn_v2_nat_form_fits form)); __k_fl_1.foldlM (fun fits d => (if fits then (KayoLift.kLift (__kayo_fn_v2_nat_form_fits d)) else pure false)) __k_fi_2) | Option.none => (pure false)))
def kayo_v2_nat_fits_body : kayo_v2_nat_fitsIn → KayoBody kayo_v2_nat_fitsIn kayo_v2_nat_fitsOut Empty kayo_v2_nat_fitsOut
  | .call_v2_nat_fits t => do let v ← __kayo_body_v2_nat_fits t; pure (.ret_v2_nat_fits v)
def kayo_v2_nat_fits_step (r : kayo_v2_nat_fitsIn → Outcome kayo_v2_nat_fitsOut) (s : kayo_v2_nat_fitsIn) := (kayo_v2_nat_fits_body s).run r
theorem kayo_v2_nat_fits_fuel_mono : FuelMono (runFuel kayo_v2_nat_fits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_nat_fits_body)
def __kayo_fn_v2_nat_fits_fuel (fuel : Nat) (t : KType) : Outcome Bool := do
  match ← runFuel kayo_v2_nat_fits_step fuel (.call_v2_nat_fits t) with
  | .ret_v2_nat_fits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_nat_fits := @__kayo_fn_v2_nat_fits_fuel
def __kayo_fn_v2_nat_fits (t : KType) : Outcome Bool := __kayo_fn_v2_nat_fits_fuel defaultFuel t
end
@[expose] section
inductive kayo_v2_substIn where
  | call_v2_subst (t : KType) (m : (KayoMap String KType))
  | call_v2_subst_list (ts : KTypeList) (m : (KayoMap String KType))
inductive kayo_v2_substOut where
  | ret_v2_subst : KType → kayo_v2_substOut
  | ret_v2_subst_list : KTypeList → kayo_v2_substOut
abbrev __kayo_req_v2_subst {ε : Type} (t : KType) (m : (KayoMap String KType)) : KayoBody kayo_v2_substIn kayo_v2_substOut ε KType :=
  KayoBody.bind (KayoBody.request (.call_v2_subst t m)) fun
    | .ret_v2_subst v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_v2_subst_list {ε : Type} (ts : KTypeList) (m : (KayoMap String KType)) : KayoBody kayo_v2_substIn kayo_v2_substOut ε KTypeList :=
  KayoBody.bind (KayoBody.request (.call_v2_subst_list ts m)) fun
    | .ret_v2_subst_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_subst (t : KType) (m : (KayoMap String KType)) : KayoBody kayo_v2_substIn kayo_v2_substOut Empty KType :=
  (match t with | (KType.Named n) => (pure (KayoMap.getOr m n t)) | (KType.Generic n ts) => (do let __k_ca_0 ← ((__kayo_req_v2_subst_list ts m)); pure (KType.Generic n __k_ca_0)) | (KType.Tuple a ts) => (do let __k_ca_1 ← ((__kayo_req_v2_subst a m)); let __k_ca_2 ← ((__kayo_req_v2_subst_list ts m)); pure (KType.Tuple __k_ca_1 __k_ca_2)) | (KType.MachineStep a) => (do let __k_ca_3 ← ((__kayo_req_v2_subst a m)); pure (KType.MachineStep __k_ca_3)) | (KType.MachineTapes a) => (do let __k_ca_4 ← ((__kayo_req_v2_subst a m)); pure (KType.MachineTapes __k_ca_4)) | (KType.MachineStates a ss) => (do let __k_ca_5 ← ((__kayo_req_v2_subst a m)); pure (KType.MachineStates __k_ca_5 ss)) | (KType.NatAdd a b) => (do let __k_ca_6 ← ((__kayo_req_v2_subst a m)); let __k_ca_7 ← ((__kayo_req_v2_subst b m)); pure (KType.NatAdd __k_ca_6 __k_ca_7)) | (KType.NatSub a b) => (do let __k_ca_8 ← ((__kayo_req_v2_subst a m)); let __k_ca_9 ← ((__kayo_req_v2_subst b m)); pure (KType.NatSub __k_ca_8 __k_ca_9)) | (KType.NatMul a b) => (do let __k_ca_10 ← ((__kayo_req_v2_subst a m)); let __k_ca_11 ← ((__kayo_req_v2_subst b m)); pure (KType.NatMul __k_ca_10 __k_ca_11)) | _ => (pure t))
def __kayo_body_v2_subst_list (ts : KTypeList) (m : (KayoMap String KType)) : KayoBody kayo_v2_substIn kayo_v2_substOut Empty KTypeList :=
  (match ts with | (KTypeList.Nil ) => (pure KTypeList.Nil) | (KTypeList.Single a) => (do let __k_ca_0 ← ((__kayo_req_v2_subst a m)); pure (KTypeList.Single __k_ca_0)) | (KTypeList.Cons a rest) => (do let __k_ca_1 ← ((__kayo_req_v2_subst a m)); let __k_ca_2 ← ((__kayo_req_v2_subst_list rest m)); pure (KTypeList.Cons __k_ca_1 __k_ca_2)))
def kayo_v2_subst_body : kayo_v2_substIn → KayoBody kayo_v2_substIn kayo_v2_substOut Empty kayo_v2_substOut
  | .call_v2_subst t m => do let v ← __kayo_body_v2_subst t m; pure (.ret_v2_subst v)
  | .call_v2_subst_list ts m => do let v ← __kayo_body_v2_subst_list ts m; pure (.ret_v2_subst_list v)
def kayo_v2_subst_step (r : kayo_v2_substIn → Outcome kayo_v2_substOut) (s : kayo_v2_substIn) := (kayo_v2_subst_body s).run r
theorem kayo_v2_subst_fuel_mono : FuelMono (runFuel kayo_v2_subst_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_subst_body)
theorem kayo_v2_subst_step_eq (__r : kayo_v2_substIn → Outcome kayo_v2_substOut) (t : KType) (m : (KayoMap String KType)) :
    kayo_v2_subst_step __r (.call_v2_subst t m) =
      KayoProg.run (do let v ← __kayo_body_v2_subst t m; pure (.ret_v2_subst v)) __r := rfl
abbrev kayo_v2_subst_listIn := kayo_v2_substIn
abbrev kayo_v2_subst_listOut := kayo_v2_substOut
abbrev kayo_v2_subst_list_step := kayo_v2_subst_step
theorem kayo_v2_subst_list_fuel_mono : FuelMono (runFuel kayo_v2_subst_list_step) := kayo_v2_subst_fuel_mono
theorem kayo_v2_subst_list_step_eq (__r : kayo_v2_substIn → Outcome kayo_v2_substOut) (ts : KTypeList) (m : (KayoMap String KType)) :
    kayo_v2_subst_list_step __r (.call_v2_subst_list ts m) =
      KayoProg.run (do let v ← __kayo_body_v2_subst_list ts m; pure (.ret_v2_subst_list v)) __r := rfl
def __kayo_fn_v2_subst_fuel (fuel : Nat) (t : KType) (m : (KayoMap String KType)) : Outcome KType := do
  match ← runFuel kayo_v2_subst_step fuel (.call_v2_subst t m) with
  | .ret_v2_subst v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_subst := @__kayo_fn_v2_subst_fuel
def __kayo_fn_v2_subst (t : KType) (m : (KayoMap String KType)) : Outcome KType := __kayo_fn_v2_subst_fuel defaultFuel t m
def __kayo_fn_v2_subst_list_fuel (fuel : Nat) (ts : KTypeList) (m : (KayoMap String KType)) : Outcome KTypeList := do
  match ← runFuel kayo_v2_subst_step fuel (.call_v2_subst_list ts m) with
  | .ret_v2_subst_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_subst_list := @__kayo_fn_v2_subst_list_fuel
def __kayo_fn_v2_subst_list (ts : KTypeList) (m : (KayoMap String KType)) : Outcome KTypeList := __kayo_fn_v2_subst_list_fuel defaultFuel ts m
end
@[expose] section
inductive kayo_resolve_argsIn where
  | call_resolve_args (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope)
  | call_resolve_nat (t : KType) (cs : NatScope)
  | call_resolve_state_set (m : KType) (ss : (List String)) (cs : NatScope)
  | call_resolve_type (t : KType) (cs : NatScope)
  | call_resolve_type_args (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope)
inductive kayo_resolve_argsOut where
  | ret_resolve_args : (Except String (List KType)) → kayo_resolve_argsOut
  | ret_resolve_nat : (Except String KType) → kayo_resolve_argsOut
  | ret_resolve_state_set : (Except String KType) → kayo_resolve_argsOut
  | ret_resolve_type : (Except String KType) → kayo_resolve_argsOut
  | ret_resolve_type_args : (Except String KTypeList) → kayo_resolve_argsOut
abbrev __kayo_req_resolve_args {ε : Type} (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut ε (Except String (List KType)) :=
  KayoBody.bind (KayoBody.request (.call_resolve_args ts ps cs)) fun
    | .ret_resolve_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_nat {ε : Type} (t : KType) (cs : NatScope) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut ε (Except String KType) :=
  KayoBody.bind (KayoBody.request (.call_resolve_nat t cs)) fun
    | .ret_resolve_nat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_state_set {ε : Type} (m : KType) (ss : (List String)) (cs : NatScope) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut ε (Except String KType) :=
  KayoBody.bind (KayoBody.request (.call_resolve_state_set m ss cs)) fun
    | .ret_resolve_state_set v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_type {ε : Type} (t : KType) (cs : NatScope) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut ε (Except String KType) :=
  KayoBody.bind (KayoBody.request (.call_resolve_type t cs)) fun
    | .ret_resolve_type v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_type_args {ε : Type} (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut ε (Except String KTypeList) :=
  KayoBody.bind (KayoBody.request (.call_resolve_type_args ts ps cs)) fun
    | .ret_resolve_type_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_args (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut Empty (Except String (List KType)) :=
  KayoBody.finish ((let __k_scrut_0 := (ts, ps); (match __k_scrut_0 with | ([], _) => (pure (Except.ok ([] : List KType))) | ((t :: rest), []) => (do let __k_arg_6 ← (do let __k_a_3 ← (do let __k_el_2 ← (do let __k_tr_1 ← ((__kayo_req_resolve_type t cs)); KayoBody.err __k_tr_1); pure [__k_el_2]); let __k_b_5 ← (do let __k_tr_4 ← ((__kayo_req_resolve_args rest ([] : List KGenericParam) cs)); KayoBody.err __k_tr_4); pure (__k_a_3 ++ __k_b_5)); pure (Except.ok __k_arg_6)) | ((t :: rest), (p :: more)) => (do let __k_lv_11 ← (do let __k_if_8 ← (do let __k_cmp_7 ← (KayoLift.kLift (__kayo_fn_v2_param_min p)); pure (__k_cmp_7 == Option.none)); if __k_if_8 then (do let __k_tr_9 ← ((__kayo_req_resolve_type t cs)); KayoBody.err __k_tr_9) else (do let __k_tr_10 ← ((__kayo_req_resolve_nat t cs)); KayoBody.err __k_tr_10)); (let arg := __k_lv_11; (do let __k_arg_14 ← (do let __k_b_13 ← (do let __k_tr_12 ← ((__kayo_req_resolve_args rest more cs)); KayoBody.err __k_tr_12); pure ([arg] ++ __k_b_13)); pure (Except.ok __k_arg_14)))))) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut String (Except String (List KType))) Except.error
def __kayo_body_resolve_nat (t : KType) (cs : NatScope) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut Empty (Except String KType) :=
  KayoBody.finish ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_v2_nat_terms t)); (match __k_scrut_0 with | Option.none => ((__kayo_req_resolve_type t cs)) | (Option.some terms) => (do let __k_lv_6 ← (do let __k_fl_1 ← (pure (terms).entries); let __k_fi_2 ← (pure ([] : List (String × NamedConst))); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_scrut_5 ← (let __k_scrut_4 := (KayoMap.get (cs).consts (e).fst); (match __k_scrut_4 with | (Option.some c) => (pure (Option.some ((e).fst, c))) | Option.none => (pure Option.none))); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_2); (let named := __k_lv_6; (do let __k_lv_12 ← (do let __k_tr_7 ← (do let __k_fl_8 ← (pure named); let __k_fi_9 ← (pure (Except.ok ())); __k_fl_8.foldlM (fun prev e => (do let __k_lv_11 ← (do let __k_tr_10 ← (pure prev); KayoBody.err __k_tr_10); (pure (__kayo_fn_check_const_visible (e).snd cs)))) __k_fi_9); KayoBody.err __k_tr_7); (do let __k_lv_21 ← (do let __k_tr_13 ← (do let __k_fl_14 ← (pure named); let __k_fi_15 ← (pure (Except.ok (KayoMap.empty : KayoMap String KType))); __k_fl_14.foldlM (fun acc e => (do let __k_arg_20 ← (do let __k_m_17 ← (do let __k_tr_16 ← (pure acc); KayoBody.err __k_tr_16); let __k_v_19 ← (do let __k_tr_18 ← (pure (__kayo_fn_const_index_value (e).snd)); KayoBody.err __k_tr_18); pure (KayoMap.insert __k_m_17 (e).fst __k_v_19)); pure (Except.ok __k_arg_20))) __k_fi_15); KayoBody.err __k_tr_13); (let values := __k_lv_21; (do let __k_lv_22 ← (KayoBody.lift (__kayo_fn_v2_subst t values)); (let resolved := __k_lv_22; (do let __k_if_24 ← (do let __k_nb_23 ← (KayoBody.lift (__kayo_fn_v2_nat_fits resolved)); pure (!__k_nb_23)); if __k_if_24 then (pure (Except.error "const-nat-out-of-range")) else (do let __k_if_27 ← (do let __k_cmp_26 ← (do let __k_l_25 ← (KayoBody.lift (__kayo_fn_v2_nat_negatives resolved)); pure (UInt64.ofNat (__k_l_25).length)); pure (__k_cmp_26 == (0 : UInt64))); if __k_if_27 then (do let __k_arg_28 ← (KayoBody.lift (__kayo_fn_nat_normal_form resolved)); pure (Except.ok __k_arg_28)) else (pure (Except.ok resolved))))))))))))) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut String (Except String KType)) Except.error
def __kayo_body_resolve_state_set (m : KType) (ss : (List String)) (cs : NatScope) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut Empty (Except String KType) :=
  KayoBody.finish ((let n := (__kayo_fn_machine_name m); (let __k_scrut_1 := (KayoMap.get (cs).machine_states n); (match __k_scrut_1 with | (Option.some declared) => (do let __k_if_4 ← (do let __k_fl_2 ← (pure ss); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun known s => (if known then (KayoLift.kLift (__kayo_fn_list_contains_str declared s)) else pure false)) __k_fi_3); if __k_if_4 then (do let __k_arg_9 ← (do let __k_arg_6 ← (do let __k_tr_5 ← ((__kayo_req_resolve_type m cs)); KayoBody.err __k_tr_5); let __k_arg_8 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_state_list ss)); KayoLift.kLift (__kayo_fn_state_set_of declared __k_arg_7)); KayoLift.kLift (__kayo_fn_with_states __k_arg_6 __k_arg_8)); pure (Except.ok __k_arg_9)) else (pure (Except.error "unknown-machine-state"))) | Option.none => (do let __k_if_10 ← (if (m == (KType.Named n)) then (KayoLift.kLift (__kayo_fn_list_contains_str ["Option", "Result", "List", "Trace", "Map", "Set", "Pool"] n)) else pure false); if __k_if_10 then (pure (Except.error "parse-error")) else (pure (Except.error "type-mismatch")))))) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut String (Except String KType)) Except.error
def __kayo_body_resolve_type (t : KType) (cs : NatScope) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut Empty (Except String KType) :=
  KayoBody.finish ((match t with | (KType.Generic "Pool" (KTypeList.Single (KType.MachineStates _ _))) => (pure (Except.error "unknown-pool-machine")) | (KType.Generic "Trace" (KTypeList.Single (KType.MachineStates _ _))) => (pure (Except.error "type-mismatch")) | (KType.Generic n ts) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← ((__kayo_req_resolve_type_args ts (KayoMap.getOr (cs).types n ([] : List KGenericParam)) cs)); KayoBody.err __k_tr_0); pure (KType.Generic n __k_ca_1)); pure (Except.ok __k_arg_2)) | (KType.Tuple a ts) => (do let __k_arg_7 ← (do let __k_ca_4 ← (do let __k_tr_3 ← ((__kayo_req_resolve_type a cs)); KayoBody.err __k_tr_3); let __k_ca_6 ← (do let __k_tr_5 ← ((__kayo_req_resolve_type_args ts ([] : List KGenericParam) cs)); KayoBody.err __k_tr_5); pure (KType.Tuple __k_ca_4 __k_ca_6)); pure (Except.ok __k_arg_7)) | (KType.MachineStep a) => (do let __k_arg_10 ← (do let __k_ca_9 ← (do let __k_tr_8 ← ((__kayo_req_resolve_type a cs)); KayoBody.err __k_tr_8); pure (KType.MachineStep __k_ca_9)); pure (Except.ok __k_arg_10)) | (KType.MachineTapes a) => (do let __k_arg_13 ← (do let __k_ca_12 ← (do let __k_tr_11 ← ((__kayo_req_resolve_type a cs)); KayoBody.err __k_tr_11); pure (KType.MachineTapes __k_ca_12)); pure (Except.ok __k_arg_13)) | (KType.MachineStates m ss) => ((__kayo_req_resolve_state_set m (__kayo_fn_id_list_vec ss) cs)) | (KType.NatLit _) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => ((__kayo_req_resolve_nat t cs)) | _ => (pure (Except.ok t))) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut String (Except String KType)) Except.error
def __kayo_body_resolve_type_args (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut Empty (Except String KTypeList) :=
  KayoBody.finish ((do let __k_arg_2 ← (do let __k_arg_1 ← (do let __k_tr_0 ← ((__kayo_req_resolve_args (__kayo_fn_type_list_vec ts) ps cs)); KayoBody.err __k_tr_0); KayoLift.kLift (__kayo_fn_ty_list __k_arg_1)); pure (Except.ok __k_arg_2)) : KayoBody kayo_resolve_argsIn kayo_resolve_argsOut String (Except String KTypeList)) Except.error
def kayo_resolve_args_body : kayo_resolve_argsIn → KayoBody kayo_resolve_argsIn kayo_resolve_argsOut Empty kayo_resolve_argsOut
  | .call_resolve_args ts ps cs => do let v ← __kayo_body_resolve_args ts ps cs; pure (.ret_resolve_args v)
  | .call_resolve_nat t cs => do let v ← __kayo_body_resolve_nat t cs; pure (.ret_resolve_nat v)
  | .call_resolve_state_set m ss cs => do let v ← __kayo_body_resolve_state_set m ss cs; pure (.ret_resolve_state_set v)
  | .call_resolve_type t cs => do let v ← __kayo_body_resolve_type t cs; pure (.ret_resolve_type v)
  | .call_resolve_type_args ts ps cs => do let v ← __kayo_body_resolve_type_args ts ps cs; pure (.ret_resolve_type_args v)
def kayo_resolve_args_step (r : kayo_resolve_argsIn → Outcome kayo_resolve_argsOut) (s : kayo_resolve_argsIn) := (kayo_resolve_args_body s).run r
theorem kayo_resolve_args_fuel_mono : FuelMono (runFuel kayo_resolve_args_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_args_body)
theorem kayo_resolve_args_step_eq (__r : kayo_resolve_argsIn → Outcome kayo_resolve_argsOut) (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) :
    kayo_resolve_args_step __r (.call_resolve_args ts ps cs) =
      KayoProg.run (do let v ← __kayo_body_resolve_args ts ps cs; pure (.ret_resolve_args v)) __r := rfl
abbrev kayo_resolve_natIn := kayo_resolve_argsIn
abbrev kayo_resolve_natOut := kayo_resolve_argsOut
abbrev kayo_resolve_nat_step := kayo_resolve_args_step
theorem kayo_resolve_nat_fuel_mono : FuelMono (runFuel kayo_resolve_nat_step) := kayo_resolve_args_fuel_mono
theorem kayo_resolve_nat_step_eq (__r : kayo_resolve_argsIn → Outcome kayo_resolve_argsOut) (t : KType) (cs : NatScope) :
    kayo_resolve_nat_step __r (.call_resolve_nat t cs) =
      KayoProg.run (do let v ← __kayo_body_resolve_nat t cs; pure (.ret_resolve_nat v)) __r := rfl
abbrev kayo_resolve_state_setIn := kayo_resolve_argsIn
abbrev kayo_resolve_state_setOut := kayo_resolve_argsOut
abbrev kayo_resolve_state_set_step := kayo_resolve_args_step
theorem kayo_resolve_state_set_fuel_mono : FuelMono (runFuel kayo_resolve_state_set_step) := kayo_resolve_args_fuel_mono
theorem kayo_resolve_state_set_step_eq (__r : kayo_resolve_argsIn → Outcome kayo_resolve_argsOut) (m : KType) (ss : (List String)) (cs : NatScope) :
    kayo_resolve_state_set_step __r (.call_resolve_state_set m ss cs) =
      KayoProg.run (do let v ← __kayo_body_resolve_state_set m ss cs; pure (.ret_resolve_state_set v)) __r := rfl
abbrev kayo_resolve_typeIn := kayo_resolve_argsIn
abbrev kayo_resolve_typeOut := kayo_resolve_argsOut
abbrev kayo_resolve_type_step := kayo_resolve_args_step
theorem kayo_resolve_type_fuel_mono : FuelMono (runFuel kayo_resolve_type_step) := kayo_resolve_args_fuel_mono
theorem kayo_resolve_type_step_eq (__r : kayo_resolve_argsIn → Outcome kayo_resolve_argsOut) (t : KType) (cs : NatScope) :
    kayo_resolve_type_step __r (.call_resolve_type t cs) =
      KayoProg.run (do let v ← __kayo_body_resolve_type t cs; pure (.ret_resolve_type v)) __r := rfl
abbrev kayo_resolve_type_argsIn := kayo_resolve_argsIn
abbrev kayo_resolve_type_argsOut := kayo_resolve_argsOut
abbrev kayo_resolve_type_args_step := kayo_resolve_args_step
theorem kayo_resolve_type_args_fuel_mono : FuelMono (runFuel kayo_resolve_type_args_step) := kayo_resolve_args_fuel_mono
theorem kayo_resolve_type_args_step_eq (__r : kayo_resolve_argsIn → Outcome kayo_resolve_argsOut) (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) :
    kayo_resolve_type_args_step __r (.call_resolve_type_args ts ps cs) =
      KayoProg.run (do let v ← __kayo_body_resolve_type_args ts ps cs; pure (.ret_resolve_type_args v)) __r := rfl
def __kayo_fn_resolve_args_fuel (fuel : Nat) (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) : Outcome (Except String (List KType)) := do
  match ← runFuel kayo_resolve_args_step fuel (.call_resolve_args ts ps cs) with
  | .ret_resolve_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_args := @__kayo_fn_resolve_args_fuel
def __kayo_fn_resolve_args (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) : Outcome (Except String (List KType)) := __kayo_fn_resolve_args_fuel defaultFuel ts ps cs
def __kayo_fn_resolve_nat_fuel (fuel : Nat) (t : KType) (cs : NatScope) : Outcome (Except String KType) := do
  match ← runFuel kayo_resolve_args_step fuel (.call_resolve_nat t cs) with
  | .ret_resolve_nat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_nat := @__kayo_fn_resolve_nat_fuel
def __kayo_fn_resolve_nat (t : KType) (cs : NatScope) : Outcome (Except String KType) := __kayo_fn_resolve_nat_fuel defaultFuel t cs
def __kayo_fn_resolve_state_set_fuel (fuel : Nat) (m : KType) (ss : (List String)) (cs : NatScope) : Outcome (Except String KType) := do
  match ← runFuel kayo_resolve_args_step fuel (.call_resolve_state_set m ss cs) with
  | .ret_resolve_state_set v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_state_set := @__kayo_fn_resolve_state_set_fuel
def __kayo_fn_resolve_state_set (m : KType) (ss : (List String)) (cs : NatScope) : Outcome (Except String KType) := __kayo_fn_resolve_state_set_fuel defaultFuel m ss cs
def __kayo_fn_resolve_type_fuel (fuel : Nat) (t : KType) (cs : NatScope) : Outcome (Except String KType) := do
  match ← runFuel kayo_resolve_args_step fuel (.call_resolve_type t cs) with
  | .ret_resolve_type v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_type := @__kayo_fn_resolve_type_fuel
def __kayo_fn_resolve_type (t : KType) (cs : NatScope) : Outcome (Except String KType) := __kayo_fn_resolve_type_fuel defaultFuel t cs
def __kayo_fn_resolve_type_args_fuel (fuel : Nat) (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) : Outcome (Except String KTypeList) := do
  match ← runFuel kayo_resolve_args_step fuel (.call_resolve_type_args ts ps cs) with
  | .ret_resolve_type_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_type_args := @__kayo_fn_resolve_type_args_fuel
def __kayo_fn_resolve_type_args (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) : Outcome (Except String KTypeList) := __kayo_fn_resolve_type_args_fuel defaultFuel ts ps cs
end
@[expose] section
inductive kayo_resolve_inst_argsIn where
  | call_resolve_inst_args (ts : (List KType)) (target : KExpr) (cs : NatScope)
inductive kayo_resolve_inst_argsOut where
  | ret_resolve_inst_args : (Except String (List KType)) → kayo_resolve_inst_argsOut
abbrev __kayo_req_resolve_inst_args {ε : Type} (ts : (List KType)) (target : KExpr) (cs : NatScope) : KayoBody kayo_resolve_inst_argsIn kayo_resolve_inst_argsOut ε (Except String (List KType)) :=
  KayoBody.bind (KayoBody.request (.call_resolve_inst_args ts target cs)) fun
    | .ret_resolve_inst_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_inst_args (ts : (List KType)) (target : KExpr) (cs : NatScope) : KayoBody kayo_resolve_inst_argsIn kayo_resolve_inst_argsOut Empty (Except String (List KType)) :=
  (do let __k_lv_0 ← (pure (__kayo_fn_inst_target target)); (let __k_p1_2 := (__k_lv_0).1; let __k_p2_3 := (__k_lv_0).2; (let callee := __k_p1_2; (let n := __k_p2_3; (do let __k_arg_1 ← (match callee with | (Option.some f) => (pure (KayoMap.getOr (cs).fns f ([] : List KGenericParam))) | Option.none => (pure (KayoMap.getOr (cs).types n ([] : List KGenericParam)))); KayoBody.lift (__kayo_fn_resolve_args ts __k_arg_1 cs))))))
def kayo_resolve_inst_args_body : kayo_resolve_inst_argsIn → KayoBody kayo_resolve_inst_argsIn kayo_resolve_inst_argsOut Empty kayo_resolve_inst_argsOut
  | .call_resolve_inst_args ts target cs => do let v ← __kayo_body_resolve_inst_args ts target cs; pure (.ret_resolve_inst_args v)
def kayo_resolve_inst_args_step (r : kayo_resolve_inst_argsIn → Outcome kayo_resolve_inst_argsOut) (s : kayo_resolve_inst_argsIn) := (kayo_resolve_inst_args_body s).run r
theorem kayo_resolve_inst_args_fuel_mono : FuelMono (runFuel kayo_resolve_inst_args_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_inst_args_body)
def __kayo_fn_resolve_inst_args_fuel (fuel : Nat) (ts : (List KType)) (target : KExpr) (cs : NatScope) : Outcome (Except String (List KType)) := do
  match ← runFuel kayo_resolve_inst_args_step fuel (.call_resolve_inst_args ts target cs) with
  | .ret_resolve_inst_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_inst_args := @__kayo_fn_resolve_inst_args_fuel
def __kayo_fn_resolve_inst_args (ts : (List KType)) (target : KExpr) (cs : NatScope) : Outcome (Except String (List KType)) := __kayo_fn_resolve_inst_args_fuel defaultFuel ts target cs
end
@[expose] section
inductive kayo_resolve_opt_typeIn where
  | call_resolve_opt_type (t : (Option KType)) (cs : NatScope)
inductive kayo_resolve_opt_typeOut where
  | ret_resolve_opt_type : (Except String (Option KType)) → kayo_resolve_opt_typeOut
abbrev __kayo_req_resolve_opt_type {ε : Type} (t : (Option KType)) (cs : NatScope) : KayoBody kayo_resolve_opt_typeIn kayo_resolve_opt_typeOut ε (Except String (Option KType)) :=
  KayoBody.bind (KayoBody.request (.call_resolve_opt_type t cs)) fun
    | .ret_resolve_opt_type v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_opt_type (t : (Option KType)) (cs : NatScope) : KayoBody kayo_resolve_opt_typeIn kayo_resolve_opt_typeOut Empty (Except String (Option KType)) :=
  KayoBody.finish ((match t with | (Option.some x) => (do let __k_arg_2 ← (do let __k_arg_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_type x cs)); KayoBody.err __k_tr_0); pure (Option.some __k_arg_1)); pure (Except.ok __k_arg_2)) | Option.none => (pure (Except.ok Option.none))) : KayoBody kayo_resolve_opt_typeIn kayo_resolve_opt_typeOut String (Except String (Option KType))) Except.error
def kayo_resolve_opt_type_body : kayo_resolve_opt_typeIn → KayoBody kayo_resolve_opt_typeIn kayo_resolve_opt_typeOut Empty kayo_resolve_opt_typeOut
  | .call_resolve_opt_type t cs => do let v ← __kayo_body_resolve_opt_type t cs; pure (.ret_resolve_opt_type v)
def kayo_resolve_opt_type_step (r : kayo_resolve_opt_typeIn → Outcome kayo_resolve_opt_typeOut) (s : kayo_resolve_opt_typeIn) := (kayo_resolve_opt_type_body s).run r
theorem kayo_resolve_opt_type_fuel_mono : FuelMono (runFuel kayo_resolve_opt_type_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_opt_type_body)
def __kayo_fn_resolve_opt_type_fuel (fuel : Nat) (t : (Option KType)) (cs : NatScope) : Outcome (Except String (Option KType)) := do
  match ← runFuel kayo_resolve_opt_type_step fuel (.call_resolve_opt_type t cs) with
  | .ret_resolve_opt_type v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_opt_type := @__kayo_fn_resolve_opt_type_fuel
def __kayo_fn_resolve_opt_type (t : (Option KType)) (cs : NatScope) : Outcome (Except String (Option KType)) := __kayo_fn_resolve_opt_type_fuel defaultFuel t cs
end
@[expose] section
inductive kayo_desugar_block_pipesIn where
  | call_desugar_block_pipes (b : KBlock) (cs : NatScope)
  | call_desugar_expr_list_pipes (es : (List KExpr)) (cs : NatScope)
  | call_desugar_expr_pipes (e : KExpr) (cs : NatScope)
  | call_desugar_field_inits_pipes (fs : (List KFieldInit)) (cs : NatScope)
  | call_desugar_handle_arms_pipes (arms : (List KHandleArm)) (cs : NatScope)
  | call_desugar_list_elems_pipes (es : (List KListElem)) (cs : NatScope)
  | call_desugar_match_arms_pipes (arms : (List KMatchArm)) (cs : NatScope)
  | call_desugar_pipe_target (lhs : KExpr) (rhs : KExpr) (cs : NatScope)
inductive kayo_desugar_block_pipesOut where
  | ret_desugar_block_pipes : (Except String KBlock) → kayo_desugar_block_pipesOut
  | ret_desugar_expr_list_pipes : (Except String (List KExpr)) → kayo_desugar_block_pipesOut
  | ret_desugar_expr_pipes : (Except String KExpr) → kayo_desugar_block_pipesOut
  | ret_desugar_field_inits_pipes : (Except String (List KFieldInit)) → kayo_desugar_block_pipesOut
  | ret_desugar_handle_arms_pipes : (Except String (List KHandleArm)) → kayo_desugar_block_pipesOut
  | ret_desugar_list_elems_pipes : (Except String (List KListElem)) → kayo_desugar_block_pipesOut
  | ret_desugar_match_arms_pipes : (Except String (List KMatchArm)) → kayo_desugar_block_pipesOut
  | ret_desugar_pipe_target : (Except String KExpr) → kayo_desugar_block_pipesOut
abbrev __kayo_req_desugar_block_pipes {ε : Type} (b : KBlock) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut ε (Except String KBlock) :=
  KayoBody.bind (KayoBody.request (.call_desugar_block_pipes b cs)) fun
    | .ret_desugar_block_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_desugar_expr_list_pipes {ε : Type} (es : (List KExpr)) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut ε (Except String (List KExpr)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_expr_list_pipes es cs)) fun
    | .ret_desugar_expr_list_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_desugar_expr_pipes {ε : Type} (e : KExpr) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut ε (Except String KExpr) :=
  KayoBody.bind (KayoBody.request (.call_desugar_expr_pipes e cs)) fun
    | .ret_desugar_expr_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_desugar_field_inits_pipes {ε : Type} (fs : (List KFieldInit)) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut ε (Except String (List KFieldInit)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_field_inits_pipes fs cs)) fun
    | .ret_desugar_field_inits_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_desugar_handle_arms_pipes {ε : Type} (arms : (List KHandleArm)) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut ε (Except String (List KHandleArm)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_handle_arms_pipes arms cs)) fun
    | .ret_desugar_handle_arms_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_desugar_list_elems_pipes {ε : Type} (es : (List KListElem)) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut ε (Except String (List KListElem)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_list_elems_pipes es cs)) fun
    | .ret_desugar_list_elems_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_desugar_match_arms_pipes {ε : Type} (arms : (List KMatchArm)) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut ε (Except String (List KMatchArm)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_match_arms_pipes arms cs)) fun
    | .ret_desugar_match_arms_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_desugar_pipe_target {ε : Type} (lhs : KExpr) (rhs : KExpr) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut ε (Except String KExpr) :=
  KayoBody.bind (KayoBody.request (.call_desugar_pipe_target lhs rhs cs)) fun
    | .ret_desugar_pipe_target v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_block_pipes (b : KBlock) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut Empty (Except String KBlock) :=
  KayoBody.finish ((match b with | (KBlock.Empty ) => (pure (Except.ok KBlock.Empty)) | (KBlock.Tail e) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← ((__kayo_req_desugar_expr_pipes e cs)); KayoBody.err __k_tr_0); pure (KBlock.Tail __k_ca_1)); pure (Except.ok __k_arg_2)) | (KBlock.ExprSeq e rest) => (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_desugar_expr_pipes e cs)); KayoBody.err __k_tr_3); (let e2 := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_desugar_block_pipes rest cs)); KayoBody.err __k_tr_5); (let r2 := __k_lv_6; (pure (Except.ok (KBlock.ExprSeq e2 r2))))))) | (KBlock.StmtSeq s rest) => (do let __k_lv_19 ← (match s with | (KStmt.Let p ty val) => (do let __k_ca_8 ← (do let __k_tr_7 ← (KayoBody.lift (__kayo_fn_resolve_opt_type ty cs)); KayoBody.err __k_tr_7); let __k_ca_10 ← (do let __k_tr_9 ← ((__kayo_req_desugar_expr_pipes val cs)); KayoBody.err __k_tr_9); pure (KStmt.Let p __k_ca_8 __k_ca_10)) | (KStmt.Requires e) => (do let __k_ca_12 ← (do let __k_tr_11 ← ((__kayo_req_desugar_expr_pipes e cs)); KayoBody.err __k_tr_11); pure (KStmt.Requires __k_ca_12)) | (KStmt.Emit e) => (do let __k_ca_14 ← (do let __k_tr_13 ← ((__kayo_req_desugar_expr_pipes e cs)); KayoBody.err __k_tr_13); pure (KStmt.Emit __k_ca_14)) | (KStmt.Discard e) => (do let __k_ca_16 ← (do let __k_tr_15 ← ((__kayo_req_desugar_expr_pipes e cs)); KayoBody.err __k_tr_15); pure (KStmt.Discard __k_ca_16)) | (KStmt.Expr e) => (do let __k_ca_18 ← (do let __k_tr_17 ← ((__kayo_req_desugar_expr_pipes e cs)); KayoBody.err __k_tr_17); pure (KStmt.Expr __k_ca_18))); (let s2 := __k_lv_19; (do let __k_lv_21 ← (do let __k_tr_20 ← ((__kayo_req_desugar_block_pipes rest cs)); KayoBody.err __k_tr_20); (let r2 := __k_lv_21; (pure (Except.ok (KBlock.StmtSeq s2 r2)))))))) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut String (Except String KBlock)) Except.error
def __kayo_body_desugar_expr_list_pipes (es : (List KExpr)) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut Empty (Except String (List KExpr)) :=
  KayoBody.finish ((match es with | [] => (pure (Except.ok ([] : List KExpr))) | (e :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_desugar_expr_pipes e cs)); KayoBody.err __k_tr_0); (let e2 := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_desugar_expr_list_pipes rest cs)); KayoBody.err __k_tr_2); (let r2 := __k_lv_3; (pure (Except.ok ([e2] ++ r2)))))))) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut String (Except String (List KExpr))) Except.error
def __kayo_body_desugar_expr_pipes (e : KExpr) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut Empty (Except String KExpr) :=
  KayoBody.finish ((match e with | (KExpr.Pipe lhs rhs) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_desugar_expr_pipes lhs cs)); KayoBody.err __k_tr_0); (let l2 := __k_lv_1; ((__kayo_req_desugar_pipe_target l2 rhs cs)))) | (KExpr.Inst ts target) => (do let __k_arg_6 ← (do let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_resolve_inst_args ts target cs)); KayoBody.err __k_tr_2); let __k_ca_5 ← (do let __k_tr_4 ← ((__kayo_req_desugar_expr_pipes target cs)); KayoBody.err __k_tr_4); pure (KExpr.Inst __k_ca_3 __k_ca_5)); pure (Except.ok __k_arg_6)) | (KExpr.Turbofish n ts tail) => ((__kayo_req_desugar_expr_pipes (__kayo_fn_turbofish_inst n ts tail) cs)) | (KExpr.Unconstrained t) => (do let __k_arg_9 ← (do let __k_ca_8 ← (do let __k_tr_7 ← (KayoBody.lift (__kayo_fn_resolve_type t cs)); KayoBody.err __k_tr_7); pure (KExpr.Unconstrained __k_ca_8)); pure (Except.ok __k_arg_9)) | (KExpr.Block b) => (do let __k_arg_12 ← (do let __k_ca_11 ← (do let __k_tr_10 ← ((__kayo_req_desugar_block_pipes b cs)); KayoBody.err __k_tr_10); pure (KExpr.Block __k_ca_11)); pure (Except.ok __k_arg_12)) | (KExpr.Tuple a rest) => (do let __k_arg_17 ← (do let __k_ca_14 ← (do let __k_tr_13 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_13); let __k_ca_16 ← (do let __k_tr_15 ← ((__kayo_req_desugar_expr_list_pipes rest cs)); KayoBody.err __k_tr_15); pure (KExpr.Tuple __k_ca_14 __k_ca_16)); pure (Except.ok __k_arg_17)) | (KExpr.List es) => (do let __k_arg_20 ← (do let __k_ca_19 ← (do let __k_tr_18 ← ((__kayo_req_desugar_list_elems_pipes es cs)); KayoBody.err __k_tr_18); pure (KExpr.List __k_ca_19)); pure (Except.ok __k_arg_20)) | (KExpr.StructLit s fs) => (do let __k_arg_23 ← (do let __k_ca_22 ← (do let __k_tr_21 ← ((__kayo_req_desugar_field_inits_pipes fs cs)); KayoBody.err __k_tr_21); pure (KExpr.StructLit s __k_ca_22)); pure (Except.ok __k_arg_23)) | (KExpr.Call f args) => (do let __k_arg_26 ← (do let __k_ca_25 ← (do let __k_tr_24 ← ((__kayo_req_desugar_expr_list_pipes args cs)); KayoBody.err __k_tr_24); pure (KExpr.Call f __k_ca_25)); pure (Except.ok __k_arg_26)) | (KExpr.QualCall ns op args) => (do let __k_arg_29 ← (do let __k_ca_28 ← (do let __k_tr_27 ← ((__kayo_req_desugar_expr_list_pipes args cs)); KayoBody.err __k_tr_27); pure (KExpr.QualCall ns op __k_ca_28)); pure (Except.ok __k_arg_29)) | (KExpr.QualStruct ns v fs) => (do let __k_arg_32 ← (do let __k_ca_31 ← (do let __k_tr_30 ← ((__kayo_req_desugar_field_inits_pipes fs cs)); KayoBody.err __k_tr_30); pure (KExpr.QualStruct ns v __k_ca_31)); pure (Except.ok __k_arg_32)) | (KExpr.MachineInit m fs) => (do let __k_arg_35 ← (do let __k_ca_34 ← (do let __k_tr_33 ← ((__kayo_req_desugar_field_inits_pipes fs cs)); KayoBody.err __k_tr_33); pure (KExpr.MachineInit m __k_ca_34)); pure (Except.ok __k_arg_35)) | (KExpr.MachineRun m fs) => (do let __k_arg_38 ← (do let __k_ca_37 ← (do let __k_tr_36 ← ((__kayo_req_desugar_field_inits_pipes fs cs)); KayoBody.err __k_tr_36); pure (KExpr.MachineRun m __k_ca_37)); pure (Except.ok __k_arg_38)) | (KExpr.Field a f) => (do let __k_arg_41 ← (do let __k_ca_40 ← (do let __k_tr_39 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_39); pure (KExpr.Field __k_ca_40 f)); pure (Except.ok __k_arg_41)) | (KExpr.Index a i) => (do let __k_arg_44 ← (do let __k_ca_43 ← (do let __k_tr_42 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_42); pure (KExpr.Index __k_ca_43 i)); pure (Except.ok __k_arg_44)) | (KExpr.MethodCall a m args) => (do let __k_arg_49 ← (do let __k_ca_46 ← (do let __k_tr_45 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_45); let __k_ca_48 ← (do let __k_tr_47 ← ((__kayo_req_desugar_expr_list_pipes args cs)); KayoBody.err __k_tr_47); pure (KExpr.MethodCall __k_ca_46 m __k_ca_48)); pure (Except.ok __k_arg_49)) | (KExpr.Try a) => (do let __k_arg_52 ← (do let __k_ca_51 ← (do let __k_tr_50 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_50); pure (KExpr.Try __k_ca_51)); pure (Except.ok __k_arg_52)) | (KExpr.Handle a arms) => (do let __k_arg_57 ← (do let __k_ca_54 ← (do let __k_tr_53 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_53); let __k_ca_56 ← (do let __k_tr_55 ← ((__kayo_req_desugar_handle_arms_pipes arms cs)); KayoBody.err __k_tr_55); pure (KExpr.Handle __k_ca_54 __k_ca_56)); pure (Except.ok __k_arg_57)) | (KExpr.HandleEffect a bs) => (do let __k_arg_60 ← (do let __k_ca_59 ← (do let __k_tr_58 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_58); pure (KExpr.HandleEffect __k_ca_59 bs)); pure (Except.ok __k_arg_60)) | (KExpr.IsPat a p) => (do let __k_arg_63 ← (do let __k_ca_62 ← (do let __k_tr_61 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_61); pure (KExpr.IsPat __k_ca_62 p)); pure (Except.ok __k_arg_63)) | (KExpr.Neg a) => (do let __k_arg_66 ← (do let __k_ca_65 ← (do let __k_tr_64 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_64); pure (KExpr.Neg __k_ca_65)); pure (Except.ok __k_arg_66)) | (KExpr.Not a) => (do let __k_arg_69 ← (do let __k_ca_68 ← (do let __k_tr_67 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_67); pure (KExpr.Not __k_ca_68)); pure (Except.ok __k_arg_69)) | (KExpr.Mul a b) => (do let __k_arg_74 ← (do let __k_ca_71 ← (do let __k_tr_70 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_70); let __k_ca_73 ← (do let __k_tr_72 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_72); pure (KExpr.Mul __k_ca_71 __k_ca_73)); pure (Except.ok __k_arg_74)) | (KExpr.Div a b) => (do let __k_arg_79 ← (do let __k_ca_76 ← (do let __k_tr_75 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_75); let __k_ca_78 ← (do let __k_tr_77 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_77); pure (KExpr.Div __k_ca_76 __k_ca_78)); pure (Except.ok __k_arg_79)) | (KExpr.Rem a b) => (do let __k_arg_84 ← (do let __k_ca_81 ← (do let __k_tr_80 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_80); let __k_ca_83 ← (do let __k_tr_82 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_82); pure (KExpr.Rem __k_ca_81 __k_ca_83)); pure (Except.ok __k_arg_84)) | (KExpr.Add a b) => (do let __k_arg_89 ← (do let __k_ca_86 ← (do let __k_tr_85 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_85); let __k_ca_88 ← (do let __k_tr_87 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_87); pure (KExpr.Add __k_ca_86 __k_ca_88)); pure (Except.ok __k_arg_89)) | (KExpr.Sub a b) => (do let __k_arg_94 ← (do let __k_ca_91 ← (do let __k_tr_90 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_90); let __k_ca_93 ← (do let __k_tr_92 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_92); pure (KExpr.Sub __k_ca_91 __k_ca_93)); pure (Except.ok __k_arg_94)) | (KExpr.Concat a b) => (do let __k_arg_99 ← (do let __k_ca_96 ← (do let __k_tr_95 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_95); let __k_ca_98 ← (do let __k_tr_97 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_97); pure (KExpr.Concat __k_ca_96 __k_ca_98)); pure (Except.ok __k_arg_99)) | (KExpr.Shl a b) => (do let __k_arg_104 ← (do let __k_ca_101 ← (do let __k_tr_100 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_100); let __k_ca_103 ← (do let __k_tr_102 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_102); pure (KExpr.Shl __k_ca_101 __k_ca_103)); pure (Except.ok __k_arg_104)) | (KExpr.Shr a b) => (do let __k_arg_109 ← (do let __k_ca_106 ← (do let __k_tr_105 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_105); let __k_ca_108 ← (do let __k_tr_107 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_107); pure (KExpr.Shr __k_ca_106 __k_ca_108)); pure (Except.ok __k_arg_109)) | (KExpr.BitAnd a b) => (do let __k_arg_114 ← (do let __k_ca_111 ← (do let __k_tr_110 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_110); let __k_ca_113 ← (do let __k_tr_112 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_112); pure (KExpr.BitAnd __k_ca_111 __k_ca_113)); pure (Except.ok __k_arg_114)) | (KExpr.BitXor a b) => (do let __k_arg_119 ← (do let __k_ca_116 ← (do let __k_tr_115 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_115); let __k_ca_118 ← (do let __k_tr_117 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_117); pure (KExpr.BitXor __k_ca_116 __k_ca_118)); pure (Except.ok __k_arg_119)) | (KExpr.BitOr a b) => (do let __k_arg_124 ← (do let __k_ca_121 ← (do let __k_tr_120 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_120); let __k_ca_123 ← (do let __k_tr_122 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_122); pure (KExpr.BitOr __k_ca_121 __k_ca_123)); pure (Except.ok __k_arg_124)) | (KExpr.Eq a b) => (do let __k_arg_129 ← (do let __k_ca_126 ← (do let __k_tr_125 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_125); let __k_ca_128 ← (do let __k_tr_127 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_127); pure (KExpr.Eq __k_ca_126 __k_ca_128)); pure (Except.ok __k_arg_129)) | (KExpr.Ne a b) => (do let __k_arg_134 ← (do let __k_ca_131 ← (do let __k_tr_130 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_130); let __k_ca_133 ← (do let __k_tr_132 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_132); pure (KExpr.Ne __k_ca_131 __k_ca_133)); pure (Except.ok __k_arg_134)) | (KExpr.Lt a b) => (do let __k_arg_139 ← (do let __k_ca_136 ← (do let __k_tr_135 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_135); let __k_ca_138 ← (do let __k_tr_137 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_137); pure (KExpr.Lt __k_ca_136 __k_ca_138)); pure (Except.ok __k_arg_139)) | (KExpr.Le a b) => (do let __k_arg_144 ← (do let __k_ca_141 ← (do let __k_tr_140 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_140); let __k_ca_143 ← (do let __k_tr_142 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_142); pure (KExpr.Le __k_ca_141 __k_ca_143)); pure (Except.ok __k_arg_144)) | (KExpr.Gt a b) => (do let __k_arg_149 ← (do let __k_ca_146 ← (do let __k_tr_145 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_145); let __k_ca_148 ← (do let __k_tr_147 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_147); pure (KExpr.Gt __k_ca_146 __k_ca_148)); pure (Except.ok __k_arg_149)) | (KExpr.Ge a b) => (do let __k_arg_154 ← (do let __k_ca_151 ← (do let __k_tr_150 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_150); let __k_ca_153 ← (do let __k_tr_152 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_152); pure (KExpr.Ge __k_ca_151 __k_ca_153)); pure (Except.ok __k_arg_154)) | (KExpr.And a b) => (do let __k_arg_159 ← (do let __k_ca_156 ← (do let __k_tr_155 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_155); let __k_ca_158 ← (do let __k_tr_157 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_157); pure (KExpr.And __k_ca_156 __k_ca_158)); pure (Except.ok __k_arg_159)) | (KExpr.Or a b) => (do let __k_arg_164 ← (do let __k_ca_161 ← (do let __k_tr_160 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_160); let __k_ca_163 ← (do let __k_tr_162 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_162); pure (KExpr.Or __k_ca_161 __k_ca_163)); pure (Except.ok __k_arg_164)) | (KExpr.Implies a b) => (do let __k_arg_169 ← (do let __k_ca_166 ← (do let __k_tr_165 ← ((__kayo_req_desugar_expr_pipes a cs)); KayoBody.err __k_tr_165); let __k_ca_168 ← (do let __k_tr_167 ← ((__kayo_req_desugar_expr_pipes b cs)); KayoBody.err __k_tr_167); pure (KExpr.Implies __k_ca_166 __k_ca_168)); pure (Except.ok __k_arg_169)) | (KExpr.If (KCondExpr.Wrap c) t el) => (do let __k_lv_171 ← (do let __k_tr_170 ← ((__kayo_req_desugar_expr_pipes c cs)); KayoBody.err __k_tr_170); (let c2 := __k_lv_171; (do let __k_lv_173 ← (do let __k_tr_172 ← ((__kayo_req_desugar_block_pipes t cs)); KayoBody.err __k_tr_172); (let t2 := __k_lv_173; (do let __k_lv_176 ← (match el with | (Option.some ee) => (do let __k_arg_175 ← (do let __k_tr_174 ← ((__kayo_req_desugar_expr_pipes ee cs)); KayoBody.err __k_tr_174); pure (Option.some __k_arg_175)) | Option.none => (pure Option.none)); (let el2 := __k_lv_176; (pure (Except.ok (KExpr.If (KCondExpr.Wrap c2) t2 el2))))))))) | (KExpr.Match (KCondExpr.Wrap scr) arms) => (do let __k_arg_182 ← (do let __k_ca_179 ← (do let __k_ca_178 ← (do let __k_tr_177 ← ((__kayo_req_desugar_expr_pipes scr cs)); KayoBody.err __k_tr_177); pure (KCondExpr.Wrap __k_ca_178)); let __k_ca_181 ← (do let __k_tr_180 ← ((__kayo_req_desugar_match_arms_pipes arms cs)); KayoBody.err __k_tr_180); pure (KExpr.Match __k_ca_179 __k_ca_181)); pure (Except.ok __k_arg_182)) | (KExpr.Lambda ps body) => (do let __k_arg_185 ← (do let __k_ca_184 ← (do let __k_tr_183 ← ((__kayo_req_desugar_expr_pipes body cs)); KayoBody.err __k_tr_183); pure (KExpr.Lambda ps __k_ca_184)); pure (Except.ok __k_arg_185)) | (KExpr.Forall x dom body) => (do let __k_arg_188 ← (do let __k_ca_187 ← (do let __k_tr_186 ← ((__kayo_req_desugar_expr_pipes body cs)); KayoBody.err __k_tr_186); pure (KExpr.Forall x dom __k_ca_187)); pure (Except.ok __k_arg_188)) | (KExpr.Exists x dom body) => (do let __k_arg_191 ← (do let __k_ca_190 ← (do let __k_tr_189 ← ((__kayo_req_desugar_expr_pipes body cs)); KayoBody.err __k_tr_189); pure (KExpr.Exists x dom __k_ca_190)); pure (Except.ok __k_arg_191)) | (KExpr.Let p ty val body) => (do let __k_arg_198 ← (do let __k_ca_193 ← (do let __k_tr_192 ← (KayoBody.lift (__kayo_fn_resolve_opt_type ty cs)); KayoBody.err __k_tr_192); let __k_ca_195 ← (do let __k_tr_194 ← ((__kayo_req_desugar_expr_pipes val cs)); KayoBody.err __k_tr_194); let __k_ca_197 ← (do let __k_tr_196 ← ((__kayo_req_desugar_expr_pipes body cs)); KayoBody.err __k_tr_196); pure (KExpr.Let p __k_ca_193 __k_ca_195 __k_ca_197)); pure (Except.ok __k_arg_198)) | other => (pure (Except.ok other))) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut String (Except String KExpr)) Except.error
def __kayo_body_desugar_field_inits_pipes (fs : (List KFieldInit)) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut Empty (Except String (List KFieldInit)) :=
  KayoBody.finish ((match fs with | [] => (pure (Except.ok ([] : List KFieldInit))) | (f :: rest) => (do let __k_lv_4 ← (match f with | (KFieldInit.Shorthand n) => (pure (KFieldInit.Shorthand n)) | (KFieldInit.Init n e) => (do let __k_ca_1 ← (do let __k_tr_0 ← ((__kayo_req_desugar_expr_pipes e cs)); KayoBody.err __k_tr_0); pure (KFieldInit.Init n __k_ca_1)) | (KFieldInit.Spread e) => (do let __k_ca_3 ← (do let __k_tr_2 ← ((__kayo_req_desugar_expr_pipes e cs)); KayoBody.err __k_tr_2); pure (KFieldInit.Spread __k_ca_3))); (let f2 := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_desugar_field_inits_pipes rest cs)); KayoBody.err __k_tr_5); (let r2 := __k_lv_6; (pure (Except.ok ([f2] ++ r2)))))))) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut String (Except String (List KFieldInit))) Except.error
def __kayo_body_desugar_handle_arms_pipes (arms : (List KHandleArm)) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut Empty (Except String (List KHandleArm)) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok ([] : List KHandleArm))) | ((KHandleArm.Arm sp rhs) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_desugar_expr_pipes rhs cs)); KayoBody.err __k_tr_0); (let rhs2 := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_desugar_handle_arms_pipes rest cs)); KayoBody.err __k_tr_2); (let r2 := __k_lv_3; (pure (Except.ok ([(KHandleArm.Arm sp rhs2)] ++ r2)))))))) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut String (Except String (List KHandleArm))) Except.error
def __kayo_body_desugar_list_elems_pipes (es : (List KListElem)) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut Empty (Except String (List KListElem)) :=
  KayoBody.finish ((match es with | [] => (pure (Except.ok ([] : List KListElem))) | (el :: rest) => (do let __k_lv_4 ← (match el with | (KListElem.Expr e) => (do let __k_ca_1 ← (do let __k_tr_0 ← ((__kayo_req_desugar_expr_pipes e cs)); KayoBody.err __k_tr_0); pure (KListElem.Expr __k_ca_1)) | (KListElem.Spread e) => (do let __k_ca_3 ← (do let __k_tr_2 ← ((__kayo_req_desugar_expr_pipes e cs)); KayoBody.err __k_tr_2); pure (KListElem.Spread __k_ca_3))); (let el2 := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_desugar_list_elems_pipes rest cs)); KayoBody.err __k_tr_5); (let r2 := __k_lv_6; (pure (Except.ok ([el2] ++ r2)))))))) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut String (Except String (List KListElem))) Except.error
def __kayo_body_desugar_match_arms_pipes (arms : (List KMatchArm)) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut Empty (Except String (List KMatchArm)) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok ([] : List KMatchArm))) | ((KMatchArm.Arm p wh rhs) :: rest) => (do let __k_lv_2 ← (match wh with | (Option.some b) => (do let __k_arg_1 ← (do let __k_tr_0 ← ((__kayo_req_desugar_block_pipes b cs)); KayoBody.err __k_tr_0); pure (Option.some __k_arg_1)) | Option.none => (pure Option.none)); (let wh2 := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_desugar_expr_pipes rhs cs)); KayoBody.err __k_tr_3); (let rhs2 := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_desugar_match_arms_pipes rest cs)); KayoBody.err __k_tr_5); (let r2 := __k_lv_6; (pure (Except.ok ([(KMatchArm.Arm p wh2 rhs2)] ++ r2)))))))))) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut String (Except String (List KMatchArm))) Except.error
def __kayo_body_desugar_pipe_target (lhs : KExpr) (rhs : KExpr) (cs : NatScope) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut Empty (Except String KExpr) :=
  KayoBody.finish ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_unwrap_trivial_block rhs)); (match __k_scrut_0 with | (KExpr.Call f args) => (do let __k_arg_4 ← (do let __k_ca_3 ← (do let __k_b_2 ← (do let __k_tr_1 ← ((__kayo_req_desugar_expr_list_pipes args cs)); KayoBody.err __k_tr_1); pure ([lhs] ++ __k_b_2)); pure (KExpr.Call f __k_ca_3)); pure (Except.ok __k_arg_4)) | (KExpr.QualCall ns op args) => (do let __k_arg_8 ← (do let __k_ca_7 ← (do let __k_b_6 ← (do let __k_tr_5 ← ((__kayo_req_desugar_expr_list_pipes args cs)); KayoBody.err __k_tr_5); pure ([lhs] ++ __k_b_6)); pure (KExpr.QualCall ns op __k_ca_7)); pure (Except.ok __k_arg_8)) | (KExpr.Var f) => (pure (Except.ok (KExpr.Call f [lhs]))) | (KExpr.QualPath ns op) => (pure (Except.ok (KExpr.QualCall ns op [lhs]))) | (KExpr.Inst ts target) => (do let __k_arg_13 ← (do let __k_ca_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_resolve_inst_args ts target cs)); KayoBody.err __k_tr_9); let __k_ca_12 ← (do let __k_tr_11 ← ((__kayo_req_desugar_pipe_target lhs target cs)); KayoBody.err __k_tr_11); pure (KExpr.Inst __k_ca_10 __k_ca_12)); pure (Except.ok __k_arg_13)) | (KExpr.Turbofish n ts tail) => ((__kayo_req_desugar_pipe_target lhs (__kayo_fn_turbofish_inst n ts tail) cs)) | _ => (pure (Except.error "parse-error")))) : KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut String (Except String KExpr)) Except.error
def kayo_desugar_block_pipes_body : kayo_desugar_block_pipesIn → KayoBody kayo_desugar_block_pipesIn kayo_desugar_block_pipesOut Empty kayo_desugar_block_pipesOut
  | .call_desugar_block_pipes b cs => do let v ← __kayo_body_desugar_block_pipes b cs; pure (.ret_desugar_block_pipes v)
  | .call_desugar_expr_list_pipes es cs => do let v ← __kayo_body_desugar_expr_list_pipes es cs; pure (.ret_desugar_expr_list_pipes v)
  | .call_desugar_expr_pipes e cs => do let v ← __kayo_body_desugar_expr_pipes e cs; pure (.ret_desugar_expr_pipes v)
  | .call_desugar_field_inits_pipes fs cs => do let v ← __kayo_body_desugar_field_inits_pipes fs cs; pure (.ret_desugar_field_inits_pipes v)
  | .call_desugar_handle_arms_pipes arms cs => do let v ← __kayo_body_desugar_handle_arms_pipes arms cs; pure (.ret_desugar_handle_arms_pipes v)
  | .call_desugar_list_elems_pipes es cs => do let v ← __kayo_body_desugar_list_elems_pipes es cs; pure (.ret_desugar_list_elems_pipes v)
  | .call_desugar_match_arms_pipes arms cs => do let v ← __kayo_body_desugar_match_arms_pipes arms cs; pure (.ret_desugar_match_arms_pipes v)
  | .call_desugar_pipe_target lhs rhs cs => do let v ← __kayo_body_desugar_pipe_target lhs rhs cs; pure (.ret_desugar_pipe_target v)
def kayo_desugar_block_pipes_step (r : kayo_desugar_block_pipesIn → Outcome kayo_desugar_block_pipesOut) (s : kayo_desugar_block_pipesIn) := (kayo_desugar_block_pipes_body s).run r
theorem kayo_desugar_block_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_block_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_block_pipes_body)
theorem kayo_desugar_block_pipes_step_eq (__r : kayo_desugar_block_pipesIn → Outcome kayo_desugar_block_pipesOut) (b : KBlock) (cs : NatScope) :
    kayo_desugar_block_pipes_step __r (.call_desugar_block_pipes b cs) =
      KayoProg.run (do let v ← __kayo_body_desugar_block_pipes b cs; pure (.ret_desugar_block_pipes v)) __r := rfl
abbrev kayo_desugar_expr_list_pipesIn := kayo_desugar_block_pipesIn
abbrev kayo_desugar_expr_list_pipesOut := kayo_desugar_block_pipesOut
abbrev kayo_desugar_expr_list_pipes_step := kayo_desugar_block_pipes_step
theorem kayo_desugar_expr_list_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_expr_list_pipes_step) := kayo_desugar_block_pipes_fuel_mono
theorem kayo_desugar_expr_list_pipes_step_eq (__r : kayo_desugar_block_pipesIn → Outcome kayo_desugar_block_pipesOut) (es : (List KExpr)) (cs : NatScope) :
    kayo_desugar_expr_list_pipes_step __r (.call_desugar_expr_list_pipes es cs) =
      KayoProg.run (do let v ← __kayo_body_desugar_expr_list_pipes es cs; pure (.ret_desugar_expr_list_pipes v)) __r := rfl
abbrev kayo_desugar_expr_pipesIn := kayo_desugar_block_pipesIn
abbrev kayo_desugar_expr_pipesOut := kayo_desugar_block_pipesOut
abbrev kayo_desugar_expr_pipes_step := kayo_desugar_block_pipes_step
theorem kayo_desugar_expr_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_expr_pipes_step) := kayo_desugar_block_pipes_fuel_mono
theorem kayo_desugar_expr_pipes_step_eq (__r : kayo_desugar_block_pipesIn → Outcome kayo_desugar_block_pipesOut) (e : KExpr) (cs : NatScope) :
    kayo_desugar_expr_pipes_step __r (.call_desugar_expr_pipes e cs) =
      KayoProg.run (do let v ← __kayo_body_desugar_expr_pipes e cs; pure (.ret_desugar_expr_pipes v)) __r := rfl
abbrev kayo_desugar_field_inits_pipesIn := kayo_desugar_block_pipesIn
abbrev kayo_desugar_field_inits_pipesOut := kayo_desugar_block_pipesOut
abbrev kayo_desugar_field_inits_pipes_step := kayo_desugar_block_pipes_step
theorem kayo_desugar_field_inits_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_field_inits_pipes_step) := kayo_desugar_block_pipes_fuel_mono
theorem kayo_desugar_field_inits_pipes_step_eq (__r : kayo_desugar_block_pipesIn → Outcome kayo_desugar_block_pipesOut) (fs : (List KFieldInit)) (cs : NatScope) :
    kayo_desugar_field_inits_pipes_step __r (.call_desugar_field_inits_pipes fs cs) =
      KayoProg.run (do let v ← __kayo_body_desugar_field_inits_pipes fs cs; pure (.ret_desugar_field_inits_pipes v)) __r := rfl
abbrev kayo_desugar_handle_arms_pipesIn := kayo_desugar_block_pipesIn
abbrev kayo_desugar_handle_arms_pipesOut := kayo_desugar_block_pipesOut
abbrev kayo_desugar_handle_arms_pipes_step := kayo_desugar_block_pipes_step
theorem kayo_desugar_handle_arms_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_handle_arms_pipes_step) := kayo_desugar_block_pipes_fuel_mono
theorem kayo_desugar_handle_arms_pipes_step_eq (__r : kayo_desugar_block_pipesIn → Outcome kayo_desugar_block_pipesOut) (arms : (List KHandleArm)) (cs : NatScope) :
    kayo_desugar_handle_arms_pipes_step __r (.call_desugar_handle_arms_pipes arms cs) =
      KayoProg.run (do let v ← __kayo_body_desugar_handle_arms_pipes arms cs; pure (.ret_desugar_handle_arms_pipes v)) __r := rfl
abbrev kayo_desugar_list_elems_pipesIn := kayo_desugar_block_pipesIn
abbrev kayo_desugar_list_elems_pipesOut := kayo_desugar_block_pipesOut
abbrev kayo_desugar_list_elems_pipes_step := kayo_desugar_block_pipes_step
theorem kayo_desugar_list_elems_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_list_elems_pipes_step) := kayo_desugar_block_pipes_fuel_mono
theorem kayo_desugar_list_elems_pipes_step_eq (__r : kayo_desugar_block_pipesIn → Outcome kayo_desugar_block_pipesOut) (es : (List KListElem)) (cs : NatScope) :
    kayo_desugar_list_elems_pipes_step __r (.call_desugar_list_elems_pipes es cs) =
      KayoProg.run (do let v ← __kayo_body_desugar_list_elems_pipes es cs; pure (.ret_desugar_list_elems_pipes v)) __r := rfl
abbrev kayo_desugar_match_arms_pipesIn := kayo_desugar_block_pipesIn
abbrev kayo_desugar_match_arms_pipesOut := kayo_desugar_block_pipesOut
abbrev kayo_desugar_match_arms_pipes_step := kayo_desugar_block_pipes_step
theorem kayo_desugar_match_arms_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_match_arms_pipes_step) := kayo_desugar_block_pipes_fuel_mono
theorem kayo_desugar_match_arms_pipes_step_eq (__r : kayo_desugar_block_pipesIn → Outcome kayo_desugar_block_pipesOut) (arms : (List KMatchArm)) (cs : NatScope) :
    kayo_desugar_match_arms_pipes_step __r (.call_desugar_match_arms_pipes arms cs) =
      KayoProg.run (do let v ← __kayo_body_desugar_match_arms_pipes arms cs; pure (.ret_desugar_match_arms_pipes v)) __r := rfl
abbrev kayo_desugar_pipe_targetIn := kayo_desugar_block_pipesIn
abbrev kayo_desugar_pipe_targetOut := kayo_desugar_block_pipesOut
abbrev kayo_desugar_pipe_target_step := kayo_desugar_block_pipes_step
theorem kayo_desugar_pipe_target_fuel_mono : FuelMono (runFuel kayo_desugar_pipe_target_step) := kayo_desugar_block_pipes_fuel_mono
theorem kayo_desugar_pipe_target_step_eq (__r : kayo_desugar_block_pipesIn → Outcome kayo_desugar_block_pipesOut) (lhs : KExpr) (rhs : KExpr) (cs : NatScope) :
    kayo_desugar_pipe_target_step __r (.call_desugar_pipe_target lhs rhs cs) =
      KayoProg.run (do let v ← __kayo_body_desugar_pipe_target lhs rhs cs; pure (.ret_desugar_pipe_target v)) __r := rfl
def __kayo_fn_desugar_block_pipes_fuel (fuel : Nat) (b : KBlock) (cs : NatScope) : Outcome (Except String KBlock) := do
  match ← runFuel kayo_desugar_block_pipes_step fuel (.call_desugar_block_pipes b cs) with
  | .ret_desugar_block_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_block_pipes := @__kayo_fn_desugar_block_pipes_fuel
def __kayo_fn_desugar_block_pipes (b : KBlock) (cs : NatScope) : Outcome (Except String KBlock) := __kayo_fn_desugar_block_pipes_fuel defaultFuel b cs
def __kayo_fn_desugar_expr_list_pipes_fuel (fuel : Nat) (es : (List KExpr)) (cs : NatScope) : Outcome (Except String (List KExpr)) := do
  match ← runFuel kayo_desugar_block_pipes_step fuel (.call_desugar_expr_list_pipes es cs) with
  | .ret_desugar_expr_list_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_expr_list_pipes := @__kayo_fn_desugar_expr_list_pipes_fuel
def __kayo_fn_desugar_expr_list_pipes (es : (List KExpr)) (cs : NatScope) : Outcome (Except String (List KExpr)) := __kayo_fn_desugar_expr_list_pipes_fuel defaultFuel es cs
def __kayo_fn_desugar_expr_pipes_fuel (fuel : Nat) (e : KExpr) (cs : NatScope) : Outcome (Except String KExpr) := do
  match ← runFuel kayo_desugar_block_pipes_step fuel (.call_desugar_expr_pipes e cs) with
  | .ret_desugar_expr_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_expr_pipes := @__kayo_fn_desugar_expr_pipes_fuel
def __kayo_fn_desugar_expr_pipes (e : KExpr) (cs : NatScope) : Outcome (Except String KExpr) := __kayo_fn_desugar_expr_pipes_fuel defaultFuel e cs
def __kayo_fn_desugar_field_inits_pipes_fuel (fuel : Nat) (fs : (List KFieldInit)) (cs : NatScope) : Outcome (Except String (List KFieldInit)) := do
  match ← runFuel kayo_desugar_block_pipes_step fuel (.call_desugar_field_inits_pipes fs cs) with
  | .ret_desugar_field_inits_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_field_inits_pipes := @__kayo_fn_desugar_field_inits_pipes_fuel
def __kayo_fn_desugar_field_inits_pipes (fs : (List KFieldInit)) (cs : NatScope) : Outcome (Except String (List KFieldInit)) := __kayo_fn_desugar_field_inits_pipes_fuel defaultFuel fs cs
def __kayo_fn_desugar_handle_arms_pipes_fuel (fuel : Nat) (arms : (List KHandleArm)) (cs : NatScope) : Outcome (Except String (List KHandleArm)) := do
  match ← runFuel kayo_desugar_block_pipes_step fuel (.call_desugar_handle_arms_pipes arms cs) with
  | .ret_desugar_handle_arms_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_handle_arms_pipes := @__kayo_fn_desugar_handle_arms_pipes_fuel
def __kayo_fn_desugar_handle_arms_pipes (arms : (List KHandleArm)) (cs : NatScope) : Outcome (Except String (List KHandleArm)) := __kayo_fn_desugar_handle_arms_pipes_fuel defaultFuel arms cs
def __kayo_fn_desugar_list_elems_pipes_fuel (fuel : Nat) (es : (List KListElem)) (cs : NatScope) : Outcome (Except String (List KListElem)) := do
  match ← runFuel kayo_desugar_block_pipes_step fuel (.call_desugar_list_elems_pipes es cs) with
  | .ret_desugar_list_elems_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_list_elems_pipes := @__kayo_fn_desugar_list_elems_pipes_fuel
def __kayo_fn_desugar_list_elems_pipes (es : (List KListElem)) (cs : NatScope) : Outcome (Except String (List KListElem)) := __kayo_fn_desugar_list_elems_pipes_fuel defaultFuel es cs
def __kayo_fn_desugar_match_arms_pipes_fuel (fuel : Nat) (arms : (List KMatchArm)) (cs : NatScope) : Outcome (Except String (List KMatchArm)) := do
  match ← runFuel kayo_desugar_block_pipes_step fuel (.call_desugar_match_arms_pipes arms cs) with
  | .ret_desugar_match_arms_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_match_arms_pipes := @__kayo_fn_desugar_match_arms_pipes_fuel
def __kayo_fn_desugar_match_arms_pipes (arms : (List KMatchArm)) (cs : NatScope) : Outcome (Except String (List KMatchArm)) := __kayo_fn_desugar_match_arms_pipes_fuel defaultFuel arms cs
def __kayo_fn_desugar_pipe_target_fuel (fuel : Nat) (lhs : KExpr) (rhs : KExpr) (cs : NatScope) : Outcome (Except String KExpr) := do
  match ← runFuel kayo_desugar_block_pipes_step fuel (.call_desugar_pipe_target lhs rhs cs) with
  | .ret_desugar_pipe_target v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_pipe_target := @__kayo_fn_desugar_pipe_target_fuel
def __kayo_fn_desugar_pipe_target (lhs : KExpr) (rhs : KExpr) (cs : NatScope) : Outcome (Except String KExpr) := __kayo_fn_desugar_pipe_target_fuel defaultFuel lhs rhs cs
end
@[expose] section
inductive kayo_desugar_hook_binds_pipesIn where
  | call_desugar_hook_binds_pipes (hbs : (List KHookBind)) (cs : NatScope)
inductive kayo_desugar_hook_binds_pipesOut where
  | ret_desugar_hook_binds_pipes : (Except String (List KHookBind)) → kayo_desugar_hook_binds_pipesOut
abbrev __kayo_req_desugar_hook_binds_pipes {ε : Type} (hbs : (List KHookBind)) (cs : NatScope) : KayoBody kayo_desugar_hook_binds_pipesIn kayo_desugar_hook_binds_pipesOut ε (Except String (List KHookBind)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_hook_binds_pipes hbs cs)) fun
    | .ret_desugar_hook_binds_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_hook_binds_pipes (hbs : (List KHookBind)) (cs : NatScope) : KayoBody kayo_desugar_hook_binds_pipesIn kayo_desugar_hook_binds_pipesOut Empty (Except String (List KHookBind)) :=
  KayoBody.finish ((match hbs with | [] => (pure (Except.ok ([] : List KHookBind))) | ((KHookBind.Bind e f args ret) :: rest) => (do let __k_lv_4 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_expr_list_pipes args cs)); KayoBody.err __k_tr_0); let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes ret cs)); KayoBody.err __k_tr_2); pure (KHookBind.Bind e f __k_ca_1 __k_ca_3)); (let b2 := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_desugar_hook_binds_pipes rest cs)); KayoBody.err __k_tr_5); (let r2 := __k_lv_6; (pure (Except.ok ([b2] ++ r2)))))))) : KayoBody kayo_desugar_hook_binds_pipesIn kayo_desugar_hook_binds_pipesOut String (Except String (List KHookBind))) Except.error
def kayo_desugar_hook_binds_pipes_body : kayo_desugar_hook_binds_pipesIn → KayoBody kayo_desugar_hook_binds_pipesIn kayo_desugar_hook_binds_pipesOut Empty kayo_desugar_hook_binds_pipesOut
  | .call_desugar_hook_binds_pipes hbs cs => do let v ← __kayo_body_desugar_hook_binds_pipes hbs cs; pure (.ret_desugar_hook_binds_pipes v)
def kayo_desugar_hook_binds_pipes_step (r : kayo_desugar_hook_binds_pipesIn → Outcome kayo_desugar_hook_binds_pipesOut) (s : kayo_desugar_hook_binds_pipesIn) := (kayo_desugar_hook_binds_pipes_body s).run r
theorem kayo_desugar_hook_binds_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_hook_binds_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_hook_binds_pipes_body)
def __kayo_fn_desugar_hook_binds_pipes_fuel (fuel : Nat) (hbs : (List KHookBind)) (cs : NatScope) : Outcome (Except String (List KHookBind)) := do
  match ← runFuel kayo_desugar_hook_binds_pipes_step fuel (.call_desugar_hook_binds_pipes hbs cs) with
  | .ret_desugar_hook_binds_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_hook_binds_pipes := @__kayo_fn_desugar_hook_binds_pipes_fuel
def __kayo_fn_desugar_hook_binds_pipes (hbs : (List KHookBind)) (cs : NatScope) : Outcome (Except String (List KHookBind)) := __kayo_fn_desugar_hook_binds_pipes_fuel defaultFuel hbs cs
end
@[expose] section
inductive kayo_desugar_tests_pipesIn where
  | call_desugar_tests_pipes (tests : (List KTestDecl)) (cs : NatScope)
inductive kayo_desugar_tests_pipesOut where
  | ret_desugar_tests_pipes : (Except String (List KTestDecl)) → kayo_desugar_tests_pipesOut
abbrev __kayo_req_desugar_tests_pipes {ε : Type} (tests : (List KTestDecl)) (cs : NatScope) : KayoBody kayo_desugar_tests_pipesIn kayo_desugar_tests_pipesOut ε (Except String (List KTestDecl)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_tests_pipes tests cs)) fun
    | .ret_desugar_tests_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_tests_pipes (tests : (List KTestDecl)) (cs : NatScope) : KayoBody kayo_desugar_tests_pipesIn kayo_desugar_tests_pipesOut Empty (Except String (List KTestDecl)) :=
  KayoBody.finish ((match tests with | [] => (pure (Except.ok ([] : List KTestDecl))) | ((KTestDecl.Test n opt_with body) :: rest) => (do let __k_lv_3 ← (match opt_with with | (Option.some (KOptWith.With hbs)) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_hook_binds_pipes hbs cs)); KayoBody.err __k_tr_0); pure (KOptWith.With __k_ca_1)); pure (Option.some __k_arg_2)) | Option.none => (pure Option.none)); (let ow2 := __k_lv_3; (do let __k_lv_6 ← (do let __k_ca_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_desugar_block_pipes body cs)); KayoBody.err __k_tr_4); pure (KTestDecl.Test n ow2 __k_ca_5)); (let t2 := __k_lv_6; (do let __k_lv_8 ← (do let __k_tr_7 ← ((__kayo_req_desugar_tests_pipes rest cs)); KayoBody.err __k_tr_7); (let r2 := __k_lv_8; (pure (Except.ok ([t2] ++ r2)))))))))) : KayoBody kayo_desugar_tests_pipesIn kayo_desugar_tests_pipesOut String (Except String (List KTestDecl))) Except.error
def kayo_desugar_tests_pipes_body : kayo_desugar_tests_pipesIn → KayoBody kayo_desugar_tests_pipesIn kayo_desugar_tests_pipesOut Empty kayo_desugar_tests_pipesOut
  | .call_desugar_tests_pipes tests cs => do let v ← __kayo_body_desugar_tests_pipes tests cs; pure (.ret_desugar_tests_pipes v)
def kayo_desugar_tests_pipes_step (r : kayo_desugar_tests_pipesIn → Outcome kayo_desugar_tests_pipesOut) (s : kayo_desugar_tests_pipesIn) := (kayo_desugar_tests_pipes_body s).run r
theorem kayo_desugar_tests_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_tests_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_tests_pipes_body)
def __kayo_fn_desugar_tests_pipes_fuel (fuel : Nat) (tests : (List KTestDecl)) (cs : NatScope) : Outcome (Except String (List KTestDecl)) := do
  match ← runFuel kayo_desugar_tests_pipes_step fuel (.call_desugar_tests_pipes tests cs) with
  | .ret_desugar_tests_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_tests_pipes := @__kayo_fn_desugar_tests_pipes_fuel
def __kayo_fn_desugar_tests_pipes (tests : (List KTestDecl)) (cs : NatScope) : Outcome (Except String (List KTestDecl)) := __kayo_fn_desugar_tests_pipes_fuel defaultFuel tests cs
end
@[expose] section
inductive kayo_desugar_attrs_pipesIn where
  | call_desugar_attrs_pipes (attrs : (List KAttr)) (cs : NatScope)
inductive kayo_desugar_attrs_pipesOut where
  | ret_desugar_attrs_pipes : (Except String (List KAttr)) → kayo_desugar_attrs_pipesOut
abbrev __kayo_req_desugar_attrs_pipes {ε : Type} (attrs : (List KAttr)) (cs : NatScope) : KayoBody kayo_desugar_attrs_pipesIn kayo_desugar_attrs_pipesOut ε (Except String (List KAttr)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_attrs_pipes attrs cs)) fun
    | .ret_desugar_attrs_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_attrs_pipes (attrs : (List KAttr)) (cs : NatScope) : KayoBody kayo_desugar_attrs_pipesIn kayo_desugar_attrs_pipesOut Empty (Except String (List KAttr)) :=
  KayoBody.finish ((match attrs with | [] => (pure (Except.ok ([] : List KAttr))) | (a :: rest) => (do let __k_lv_2 ← (match a with | (KAttr.Decreases e) => (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes e cs)); KayoBody.err __k_tr_0); pure (KAttr.Decreases __k_ca_1)) | other => (pure other)); (let a2 := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_desugar_attrs_pipes rest cs)); KayoBody.err __k_tr_3); (let r2 := __k_lv_4; (pure (Except.ok ([a2] ++ r2)))))))) : KayoBody kayo_desugar_attrs_pipesIn kayo_desugar_attrs_pipesOut String (Except String (List KAttr))) Except.error
def kayo_desugar_attrs_pipes_body : kayo_desugar_attrs_pipesIn → KayoBody kayo_desugar_attrs_pipesIn kayo_desugar_attrs_pipesOut Empty kayo_desugar_attrs_pipesOut
  | .call_desugar_attrs_pipes attrs cs => do let v ← __kayo_body_desugar_attrs_pipes attrs cs; pure (.ret_desugar_attrs_pipes v)
def kayo_desugar_attrs_pipes_step (r : kayo_desugar_attrs_pipesIn → Outcome kayo_desugar_attrs_pipesOut) (s : kayo_desugar_attrs_pipesIn) := (kayo_desugar_attrs_pipes_body s).run r
theorem kayo_desugar_attrs_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_attrs_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_attrs_pipes_body)
def __kayo_fn_desugar_attrs_pipes_fuel (fuel : Nat) (attrs : (List KAttr)) (cs : NatScope) : Outcome (Except String (List KAttr)) := do
  match ← runFuel kayo_desugar_attrs_pipes_step fuel (.call_desugar_attrs_pipes attrs cs) with
  | .ret_desugar_attrs_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_attrs_pipes := @__kayo_fn_desugar_attrs_pipes_fuel
def __kayo_fn_desugar_attrs_pipes (attrs : (List KAttr)) (cs : NatScope) : Outcome (Except String (List KAttr)) := __kayo_fn_desugar_attrs_pipes_fuel defaultFuel attrs cs
end
@[expose] section
inductive kayo_desugar_stmts_pipesIn where
  | call_desugar_stmts_pipes (stmts : (List KStmt)) (cs : NatScope)
inductive kayo_desugar_stmts_pipesOut where
  | ret_desugar_stmts_pipes : (Except String (List KStmt)) → kayo_desugar_stmts_pipesOut
abbrev __kayo_req_desugar_stmts_pipes {ε : Type} (stmts : (List KStmt)) (cs : NatScope) : KayoBody kayo_desugar_stmts_pipesIn kayo_desugar_stmts_pipesOut ε (Except String (List KStmt)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_stmts_pipes stmts cs)) fun
    | .ret_desugar_stmts_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_stmts_pipes (stmts : (List KStmt)) (cs : NatScope) : KayoBody kayo_desugar_stmts_pipesIn kayo_desugar_stmts_pipesOut Empty (Except String (List KStmt)) :=
  KayoBody.finish ((match stmts with | [] => (pure (Except.ok ([] : List KStmt))) | (s :: rest) => (do let __k_lv_12 ← (match s with | (KStmt.Let p ty val) => (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_opt_type ty cs)); KayoBody.err __k_tr_0); let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes val cs)); KayoBody.err __k_tr_2); pure (KStmt.Let p __k_ca_1 __k_ca_3)) | (KStmt.Requires e) => (do let __k_ca_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes e cs)); KayoBody.err __k_tr_4); pure (KStmt.Requires __k_ca_5)) | (KStmt.Emit e) => (do let __k_ca_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes e cs)); KayoBody.err __k_tr_6); pure (KStmt.Emit __k_ca_7)) | (KStmt.Discard e) => (do let __k_ca_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes e cs)); KayoBody.err __k_tr_8); pure (KStmt.Discard __k_ca_9)) | (KStmt.Expr e) => (do let __k_ca_11 ← (do let __k_tr_10 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes e cs)); KayoBody.err __k_tr_10); pure (KStmt.Expr __k_ca_11))); (let s2 := __k_lv_12; (do let __k_lv_14 ← (do let __k_tr_13 ← ((__kayo_req_desugar_stmts_pipes rest cs)); KayoBody.err __k_tr_13); (let r2 := __k_lv_14; (pure (Except.ok ([s2] ++ r2)))))))) : KayoBody kayo_desugar_stmts_pipesIn kayo_desugar_stmts_pipesOut String (Except String (List KStmt))) Except.error
def kayo_desugar_stmts_pipes_body : kayo_desugar_stmts_pipesIn → KayoBody kayo_desugar_stmts_pipesIn kayo_desugar_stmts_pipesOut Empty kayo_desugar_stmts_pipesOut
  | .call_desugar_stmts_pipes stmts cs => do let v ← __kayo_body_desugar_stmts_pipes stmts cs; pure (.ret_desugar_stmts_pipes v)
def kayo_desugar_stmts_pipes_step (r : kayo_desugar_stmts_pipesIn → Outcome kayo_desugar_stmts_pipesOut) (s : kayo_desugar_stmts_pipesIn) := (kayo_desugar_stmts_pipes_body s).run r
theorem kayo_desugar_stmts_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_stmts_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_stmts_pipes_body)
def __kayo_fn_desugar_stmts_pipes_fuel (fuel : Nat) (stmts : (List KStmt)) (cs : NatScope) : Outcome (Except String (List KStmt)) := do
  match ← runFuel kayo_desugar_stmts_pipes_step fuel (.call_desugar_stmts_pipes stmts cs) with
  | .ret_desugar_stmts_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_stmts_pipes := @__kayo_fn_desugar_stmts_pipes_fuel
def __kayo_fn_desugar_stmts_pipes (stmts : (List KStmt)) (cs : NatScope) : Outcome (Except String (List KStmt)) := __kayo_fn_desugar_stmts_pipes_fuel defaultFuel stmts cs
end
@[expose] section
inductive kayo_desugar_grammar_rhs_pipesIn where
  | call_desugar_grammar_rhs_pipes (rhs : KGrammarRhs) (cs : NatScope)
inductive kayo_desugar_grammar_rhs_pipesOut where
  | ret_desugar_grammar_rhs_pipes : (Except String KGrammarRhs) → kayo_desugar_grammar_rhs_pipesOut
abbrev __kayo_req_desugar_grammar_rhs_pipes {ε : Type} (rhs : KGrammarRhs) (cs : NatScope) : KayoBody kayo_desugar_grammar_rhs_pipesIn kayo_desugar_grammar_rhs_pipesOut ε (Except String KGrammarRhs) :=
  KayoBody.bind (KayoBody.request (.call_desugar_grammar_rhs_pipes rhs cs)) fun
    | .ret_desugar_grammar_rhs_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_grammar_rhs_pipes (rhs : KGrammarRhs) (cs : NatScope) : KayoBody kayo_desugar_grammar_rhs_pipesIn kayo_desugar_grammar_rhs_pipesOut Empty (Except String KGrammarRhs) :=
  KayoBody.finish ((match rhs with | (KGrammarRhs.Guarded inner stmts) => (do let __k_arg_4 ← (do let __k_ca_1 ← (do let __k_tr_0 ← ((__kayo_req_desugar_grammar_rhs_pipes inner cs)); KayoBody.err __k_tr_0); let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_desugar_stmts_pipes stmts cs)); KayoBody.err __k_tr_2); pure (KGrammarRhs.Guarded __k_ca_1 __k_ca_3)); pure (Except.ok __k_arg_4)) | other => (pure (Except.ok other))) : KayoBody kayo_desugar_grammar_rhs_pipesIn kayo_desugar_grammar_rhs_pipesOut String (Except String KGrammarRhs)) Except.error
def kayo_desugar_grammar_rhs_pipes_body : kayo_desugar_grammar_rhs_pipesIn → KayoBody kayo_desugar_grammar_rhs_pipesIn kayo_desugar_grammar_rhs_pipesOut Empty kayo_desugar_grammar_rhs_pipesOut
  | .call_desugar_grammar_rhs_pipes rhs cs => do let v ← __kayo_body_desugar_grammar_rhs_pipes rhs cs; pure (.ret_desugar_grammar_rhs_pipes v)
def kayo_desugar_grammar_rhs_pipes_step (r : kayo_desugar_grammar_rhs_pipesIn → Outcome kayo_desugar_grammar_rhs_pipesOut) (s : kayo_desugar_grammar_rhs_pipesIn) := (kayo_desugar_grammar_rhs_pipes_body s).run r
theorem kayo_desugar_grammar_rhs_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_grammar_rhs_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_grammar_rhs_pipes_body)
def __kayo_fn_desugar_grammar_rhs_pipes_fuel (fuel : Nat) (rhs : KGrammarRhs) (cs : NatScope) : Outcome (Except String KGrammarRhs) := do
  match ← runFuel kayo_desugar_grammar_rhs_pipes_step fuel (.call_desugar_grammar_rhs_pipes rhs cs) with
  | .ret_desugar_grammar_rhs_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_grammar_rhs_pipes := @__kayo_fn_desugar_grammar_rhs_pipes_fuel
def __kayo_fn_desugar_grammar_rhs_pipes (rhs : KGrammarRhs) (cs : NatScope) : Outcome (Except String KGrammarRhs) := __kayo_fn_desugar_grammar_rhs_pipes_fuel defaultFuel rhs cs
end
@[expose] section
inductive kayo_desugar_opt_call_args_pipesIn where
  | call_desugar_opt_call_args_pipes (oa : KOptCallArgs) (cs : NatScope)
inductive kayo_desugar_opt_call_args_pipesOut where
  | ret_desugar_opt_call_args_pipes : (Except String KOptCallArgs) → kayo_desugar_opt_call_args_pipesOut
abbrev __kayo_req_desugar_opt_call_args_pipes {ε : Type} (oa : KOptCallArgs) (cs : NatScope) : KayoBody kayo_desugar_opt_call_args_pipesIn kayo_desugar_opt_call_args_pipesOut ε (Except String KOptCallArgs) :=
  KayoBody.bind (KayoBody.request (.call_desugar_opt_call_args_pipes oa cs)) fun
    | .ret_desugar_opt_call_args_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_opt_call_args_pipes (oa : KOptCallArgs) (cs : NatScope) : KayoBody kayo_desugar_opt_call_args_pipesIn kayo_desugar_opt_call_args_pipesOut Empty (Except String KOptCallArgs) :=
  KayoBody.finish ((match oa with | (KOptCallArgs.None ) => (pure (Except.ok KOptCallArgs.None)) | (KOptCallArgs.Some es) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_expr_list_pipes es cs)); KayoBody.err __k_tr_0); pure (KOptCallArgs.Some __k_ca_1)); pure (Except.ok __k_arg_2))) : KayoBody kayo_desugar_opt_call_args_pipesIn kayo_desugar_opt_call_args_pipesOut String (Except String KOptCallArgs)) Except.error
def kayo_desugar_opt_call_args_pipes_body : kayo_desugar_opt_call_args_pipesIn → KayoBody kayo_desugar_opt_call_args_pipesIn kayo_desugar_opt_call_args_pipesOut Empty kayo_desugar_opt_call_args_pipesOut
  | .call_desugar_opt_call_args_pipes oa cs => do let v ← __kayo_body_desugar_opt_call_args_pipes oa cs; pure (.ret_desugar_opt_call_args_pipes v)
def kayo_desugar_opt_call_args_pipes_step (r : kayo_desugar_opt_call_args_pipesIn → Outcome kayo_desugar_opt_call_args_pipesOut) (s : kayo_desugar_opt_call_args_pipesIn) := (kayo_desugar_opt_call_args_pipes_body s).run r
theorem kayo_desugar_opt_call_args_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_opt_call_args_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_opt_call_args_pipes_body)
def __kayo_fn_desugar_opt_call_args_pipes_fuel (fuel : Nat) (oa : KOptCallArgs) (cs : NatScope) : Outcome (Except String KOptCallArgs) := do
  match ← runFuel kayo_desugar_opt_call_args_pipes_step fuel (.call_desugar_opt_call_args_pipes oa cs) with
  | .ret_desugar_opt_call_args_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_opt_call_args_pipes := @__kayo_fn_desugar_opt_call_args_pipes_fuel
def __kayo_fn_desugar_opt_call_args_pipes (oa : KOptCallArgs) (cs : NatScope) : Outcome (Except String KOptCallArgs) := __kayo_fn_desugar_opt_call_args_pipes_fuel defaultFuel oa cs
end
@[expose] section
inductive kayo_desugar_grammar_sym_pipesIn where
  | call_desugar_grammar_sym_pipes (sym : KGrammarSym) (cs : NatScope)
inductive kayo_desugar_grammar_sym_pipesOut where
  | ret_desugar_grammar_sym_pipes : (Except String KGrammarSym) → kayo_desugar_grammar_sym_pipesOut
abbrev __kayo_req_desugar_grammar_sym_pipes {ε : Type} (sym : KGrammarSym) (cs : NatScope) : KayoBody kayo_desugar_grammar_sym_pipesIn kayo_desugar_grammar_sym_pipesOut ε (Except String KGrammarSym) :=
  KayoBody.bind (KayoBody.request (.call_desugar_grammar_sym_pipes sym cs)) fun
    | .ret_desugar_grammar_sym_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_grammar_sym_pipes (sym : KGrammarSym) (cs : NatScope) : KayoBody kayo_desugar_grammar_sym_pipesIn kayo_desugar_grammar_sym_pipesOut Empty (Except String KGrammarSym) :=
  KayoBody.finish ((match sym with | (KGrammarSym.TypedCall a b args) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_expr_list_pipes args cs)); KayoBody.err __k_tr_0); pure (KGrammarSym.TypedCall a b __k_ca_1)); pure (Except.ok __k_arg_2)) | (KGrammarSym.ByteRead a b c oa) => (do let __k_arg_5 ← (do let __k_ca_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_desugar_opt_call_args_pipes oa cs)); KayoBody.err __k_tr_3); pure (KGrammarSym.ByteRead a b c __k_ca_4)); pure (Except.ok __k_arg_5)) | other => (pure (Except.ok other))) : KayoBody kayo_desugar_grammar_sym_pipesIn kayo_desugar_grammar_sym_pipesOut String (Except String KGrammarSym)) Except.error
def kayo_desugar_grammar_sym_pipes_body : kayo_desugar_grammar_sym_pipesIn → KayoBody kayo_desugar_grammar_sym_pipesIn kayo_desugar_grammar_sym_pipesOut Empty kayo_desugar_grammar_sym_pipesOut
  | .call_desugar_grammar_sym_pipes sym cs => do let v ← __kayo_body_desugar_grammar_sym_pipes sym cs; pure (.ret_desugar_grammar_sym_pipes v)
def kayo_desugar_grammar_sym_pipes_step (r : kayo_desugar_grammar_sym_pipesIn → Outcome kayo_desugar_grammar_sym_pipesOut) (s : kayo_desugar_grammar_sym_pipesIn) := (kayo_desugar_grammar_sym_pipes_body s).run r
theorem kayo_desugar_grammar_sym_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_grammar_sym_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_grammar_sym_pipes_body)
def __kayo_fn_desugar_grammar_sym_pipes_fuel (fuel : Nat) (sym : KGrammarSym) (cs : NatScope) : Outcome (Except String KGrammarSym) := do
  match ← runFuel kayo_desugar_grammar_sym_pipes_step fuel (.call_desugar_grammar_sym_pipes sym cs) with
  | .ret_desugar_grammar_sym_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_grammar_sym_pipes := @__kayo_fn_desugar_grammar_sym_pipes_fuel
def __kayo_fn_desugar_grammar_sym_pipes (sym : KGrammarSym) (cs : NatScope) : Outcome (Except String KGrammarSym) := __kayo_fn_desugar_grammar_sym_pipes_fuel defaultFuel sym cs
end
@[expose] section
inductive kayo_desugar_grammar_syms_pipesIn where
  | call_desugar_grammar_syms_pipes (syms : (List KGrammarSym)) (cs : NatScope)
inductive kayo_desugar_grammar_syms_pipesOut where
  | ret_desugar_grammar_syms_pipes : (Except String (List KGrammarSym)) → kayo_desugar_grammar_syms_pipesOut
abbrev __kayo_req_desugar_grammar_syms_pipes {ε : Type} (syms : (List KGrammarSym)) (cs : NatScope) : KayoBody kayo_desugar_grammar_syms_pipesIn kayo_desugar_grammar_syms_pipesOut ε (Except String (List KGrammarSym)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_grammar_syms_pipes syms cs)) fun
    | .ret_desugar_grammar_syms_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_grammar_syms_pipes (syms : (List KGrammarSym)) (cs : NatScope) : KayoBody kayo_desugar_grammar_syms_pipesIn kayo_desugar_grammar_syms_pipesOut Empty (Except String (List KGrammarSym)) :=
  KayoBody.finish ((match syms with | [] => (pure (Except.ok ([] : List KGrammarSym))) | (s :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_grammar_sym_pipes s cs)); KayoBody.err __k_tr_0); (let s2 := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_desugar_grammar_syms_pipes rest cs)); KayoBody.err __k_tr_2); (let r2 := __k_lv_3; (pure (Except.ok ([s2] ++ r2)))))))) : KayoBody kayo_desugar_grammar_syms_pipesIn kayo_desugar_grammar_syms_pipesOut String (Except String (List KGrammarSym))) Except.error
def kayo_desugar_grammar_syms_pipes_body : kayo_desugar_grammar_syms_pipesIn → KayoBody kayo_desugar_grammar_syms_pipesIn kayo_desugar_grammar_syms_pipesOut Empty kayo_desugar_grammar_syms_pipesOut
  | .call_desugar_grammar_syms_pipes syms cs => do let v ← __kayo_body_desugar_grammar_syms_pipes syms cs; pure (.ret_desugar_grammar_syms_pipes v)
def kayo_desugar_grammar_syms_pipes_step (r : kayo_desugar_grammar_syms_pipesIn → Outcome kayo_desugar_grammar_syms_pipesOut) (s : kayo_desugar_grammar_syms_pipesIn) := (kayo_desugar_grammar_syms_pipes_body s).run r
theorem kayo_desugar_grammar_syms_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_grammar_syms_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_grammar_syms_pipes_body)
def __kayo_fn_desugar_grammar_syms_pipes_fuel (fuel : Nat) (syms : (List KGrammarSym)) (cs : NatScope) : Outcome (Except String (List KGrammarSym)) := do
  match ← runFuel kayo_desugar_grammar_syms_pipes_step fuel (.call_desugar_grammar_syms_pipes syms cs) with
  | .ret_desugar_grammar_syms_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_grammar_syms_pipes := @__kayo_fn_desugar_grammar_syms_pipes_fuel
def __kayo_fn_desugar_grammar_syms_pipes (syms : (List KGrammarSym)) (cs : NatScope) : Outcome (Except String (List KGrammarSym)) := __kayo_fn_desugar_grammar_syms_pipes_fuel defaultFuel syms cs
end
@[expose] section
inductive kayo_desugar_grammar_items_pipesIn where
  | call_desugar_grammar_items_pipes (items : (List KGrammarItemDecl)) (cs : NatScope)
inductive kayo_desugar_grammar_items_pipesOut where
  | ret_desugar_grammar_items_pipes : (Except String (List KGrammarItemDecl)) → kayo_desugar_grammar_items_pipesOut
abbrev __kayo_req_desugar_grammar_items_pipes {ε : Type} (items : (List KGrammarItemDecl)) (cs : NatScope) : KayoBody kayo_desugar_grammar_items_pipesIn kayo_desugar_grammar_items_pipesOut ε (Except String (List KGrammarItemDecl)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_grammar_items_pipes items cs)) fun
    | .ret_desugar_grammar_items_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_grammar_items_pipes (items : (List KGrammarItemDecl)) (cs : NatScope) : KayoBody kayo_desugar_grammar_items_pipesIn kayo_desugar_grammar_items_pipesOut Empty (Except String (List KGrammarItemDecl)) :=
  KayoBody.finish ((match items with | [] => (pure (Except.ok ([] : List KGrammarItemDecl))) | (item :: rest) => (do let __k_lv_71 ← (match item with | (KGrammarItemDecl.RuleEmpty rhs) => (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_0); pure (KGrammarItemDecl.RuleEmpty __k_ca_1)) | (KGrammarItemDecl.RuleLead s syms rhs) => (do let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_desugar_grammar_sym_pipes s cs)); KayoBody.err __k_tr_2); let __k_ca_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_4); let __k_ca_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_6); pure (KGrammarItemDecl.RuleLead __k_ca_3 __k_ca_5 __k_ca_7)) | (KGrammarItemDecl.IdentRule n tail) => (do let __k_ca_70 ← (match tail with | (KGrammarIdentTail.NonTermBlock t sub) => (do let __k_ca_9 ← (do let __k_tr_8 ← ((__kayo_req_desugar_grammar_items_pipes sub cs)); KayoBody.err __k_tr_8); pure (KGrammarIdentTail.NonTermBlock t __k_ca_9)) | (KGrammarIdentTail.NonTermBlockSelf sub) => (do let __k_ca_11 ← (do let __k_tr_10 ← ((__kayo_req_desugar_grammar_items_pipes sub cs)); KayoBody.err __k_tr_10); pure (KGrammarIdentTail.NonTermBlockSelf __k_ca_11)) | (KGrammarIdentTail.ParamNonTermBlock ps t sub) => (do let __k_ca_13 ← (do let __k_tr_12 ← ((__kayo_req_desugar_grammar_items_pipes sub cs)); KayoBody.err __k_tr_12); pure (KGrammarIdentTail.ParamNonTermBlock ps t __k_ca_13)) | (KGrammarIdentTail.TokCapRule a syms rhs) => (do let __k_ca_15 ← (do let __k_tr_14 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_14); let __k_ca_17 ← (do let __k_tr_16 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_16); pure (KGrammarIdentTail.TokCapRule a __k_ca_15 __k_ca_17)) | (KGrammarIdentTail.TokVariantRule a ids syms rhs) => (do let __k_ca_19 ← (do let __k_tr_18 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_18); let __k_ca_21 ← (do let __k_tr_20 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_20); pure (KGrammarIdentTail.TokVariantRule a ids __k_ca_19 __k_ca_21)) | (KGrammarIdentTail.TypedOneRule a syms rhs) => (do let __k_ca_23 ← (do let __k_tr_22 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_22); let __k_ca_25 ← (do let __k_tr_24 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_24); pure (KGrammarIdentTail.TypedOneRule a __k_ca_23 __k_ca_25)) | (KGrammarIdentTail.TypedOptRule a syms rhs) => (do let __k_ca_27 ← (do let __k_tr_26 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_26); let __k_ca_29 ← (do let __k_tr_28 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_28); pure (KGrammarIdentTail.TypedOptRule a __k_ca_27 __k_ca_29)) | (KGrammarIdentTail.TypedMany0Rule a syms rhs) => (do let __k_ca_31 ← (do let __k_tr_30 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_30); let __k_ca_33 ← (do let __k_tr_32 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_32); pure (KGrammarIdentTail.TypedMany0Rule a __k_ca_31 __k_ca_33)) | (KGrammarIdentTail.TypedMany1Rule a syms rhs) => (do let __k_ca_35 ← (do let __k_tr_34 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_34); let __k_ca_37 ← (do let __k_tr_36 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_36); pure (KGrammarIdentTail.TypedMany1Rule a __k_ca_35 __k_ca_37)) | (KGrammarIdentTail.TypedSep0Rule a b syms rhs) => (do let __k_ca_39 ← (do let __k_tr_38 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_38); let __k_ca_41 ← (do let __k_tr_40 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_40); pure (KGrammarIdentTail.TypedSep0Rule a b __k_ca_39 __k_ca_41)) | (KGrammarIdentTail.TypedSep1Rule a b syms rhs) => (do let __k_ca_43 ← (do let __k_tr_42 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_42); let __k_ca_45 ← (do let __k_tr_44 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_44); pure (KGrammarIdentTail.TypedSep1Rule a b __k_ca_43 __k_ca_45)) | (KGrammarIdentTail.TypedSep0TrailingRule a b syms rhs) => (do let __k_ca_47 ← (do let __k_tr_46 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_46); let __k_ca_49 ← (do let __k_tr_48 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_48); pure (KGrammarIdentTail.TypedSep0TrailingRule a b __k_ca_47 __k_ca_49)) | (KGrammarIdentTail.TypedSep1TrailingRule a b syms rhs) => (do let __k_ca_51 ← (do let __k_tr_50 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_50); let __k_ca_53 ← (do let __k_tr_52 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_52); pure (KGrammarIdentTail.TypedSep1TrailingRule a b __k_ca_51 __k_ca_53)) | (KGrammarIdentTail.TypedCallRule a args syms rhs) => (do let __k_ca_55 ← (do let __k_tr_54 ← (KayoBody.lift (__kayo_fn_desugar_expr_list_pipes args cs)); KayoBody.err __k_tr_54); let __k_ca_57 ← (do let __k_tr_56 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_56); let __k_ca_59 ← (do let __k_tr_58 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_58); pure (KGrammarIdentTail.TypedCallRule a __k_ca_55 __k_ca_57 __k_ca_59)) | (KGrammarIdentTail.ByteReadRule a b oa syms rhs) => (do let __k_ca_61 ← (do let __k_tr_60 ← (KayoBody.lift (__kayo_fn_desugar_opt_call_args_pipes oa cs)); KayoBody.err __k_tr_60); let __k_ca_63 ← (do let __k_tr_62 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_62); let __k_ca_65 ← (do let __k_tr_64 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_64); pure (KGrammarIdentTail.ByteReadRule a b __k_ca_61 __k_ca_63 __k_ca_65)) | (KGrammarIdentTail.NonTermRule syms rhs) => (do let __k_ca_67 ← (do let __k_tr_66 ← (KayoBody.lift (__kayo_fn_desugar_grammar_syms_pipes syms cs)); KayoBody.err __k_tr_66); let __k_ca_69 ← (do let __k_tr_68 ← (KayoBody.lift (__kayo_fn_desugar_grammar_rhs_pipes rhs cs)); KayoBody.err __k_tr_68); pure (KGrammarIdentTail.NonTermRule __k_ca_67 __k_ca_69))); pure (KGrammarItemDecl.IdentRule n __k_ca_70)) | other => (pure other)); (let item2 := __k_lv_71; (do let __k_lv_73 ← (do let __k_tr_72 ← ((__kayo_req_desugar_grammar_items_pipes rest cs)); KayoBody.err __k_tr_72); (let r2 := __k_lv_73; (pure (Except.ok ([item2] ++ r2)))))))) : KayoBody kayo_desugar_grammar_items_pipesIn kayo_desugar_grammar_items_pipesOut String (Except String (List KGrammarItemDecl))) Except.error
def kayo_desugar_grammar_items_pipes_body : kayo_desugar_grammar_items_pipesIn → KayoBody kayo_desugar_grammar_items_pipesIn kayo_desugar_grammar_items_pipesOut Empty kayo_desugar_grammar_items_pipesOut
  | .call_desugar_grammar_items_pipes items cs => do let v ← __kayo_body_desugar_grammar_items_pipes items cs; pure (.ret_desugar_grammar_items_pipes v)
def kayo_desugar_grammar_items_pipes_step (r : kayo_desugar_grammar_items_pipesIn → Outcome kayo_desugar_grammar_items_pipesOut) (s : kayo_desugar_grammar_items_pipesIn) := (kayo_desugar_grammar_items_pipes_body s).run r
theorem kayo_desugar_grammar_items_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_grammar_items_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_grammar_items_pipes_body)
def __kayo_fn_desugar_grammar_items_pipes_fuel (fuel : Nat) (items : (List KGrammarItemDecl)) (cs : NatScope) : Outcome (Except String (List KGrammarItemDecl)) := do
  match ← runFuel kayo_desugar_grammar_items_pipes_step fuel (.call_desugar_grammar_items_pipes items cs) with
  | .ret_desugar_grammar_items_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_grammar_items_pipes := @__kayo_fn_desugar_grammar_items_pipes_fuel
def __kayo_fn_desugar_grammar_items_pipes (items : (List KGrammarItemDecl)) (cs : NatScope) : Outcome (Except String (List KGrammarItemDecl)) := __kayo_fn_desugar_grammar_items_pipes_fuel defaultFuel items cs
end
def __kayo_fn_hide_consts (cs : NatScope) (names : (List String)) : NatScope :=
  Id.run ((do let __k_sf_2 ← (do let __k_fl_0 ← (pure names); let __k_fi_1 ← (pure (cs).consts); __k_fl_0.foldlM (fun acc n => (pure (KayoMap.remove acc n))) __k_fi_1); let __k_sf_5 ← (do let __k_fl_3 ← (pure names); let __k_fi_4 ← (pure (cs).machine_states); __k_fl_3.foldlM (fun acc n => (pure (KayoMap.remove acc n))) __k_fi_4); pure ({ cs with consts := __k_sf_2, machine_states := __k_sf_5 } : NatScope)) : Id NatScope)
@[expose] section
inductive kayo_resolve_paramsIn where
  | call_resolve_params (ps : (List KParam)) (cs : NatScope)
inductive kayo_resolve_paramsOut where
  | ret_resolve_params : (Except String (List KParam)) → kayo_resolve_paramsOut
abbrev __kayo_req_resolve_params {ε : Type} (ps : (List KParam)) (cs : NatScope) : KayoBody kayo_resolve_paramsIn kayo_resolve_paramsOut ε (Except String (List KParam)) :=
  KayoBody.bind (KayoBody.request (.call_resolve_params ps cs)) fun
    | .ret_resolve_params v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_params (ps : (List KParam)) (cs : NatScope) : KayoBody kayo_resolve_paramsIn kayo_resolve_paramsOut Empty (Except String (List KParam)) :=
  KayoBody.finish ((match ps with | [] => (pure (Except.ok ([] : List KParam))) | ((KParam.Param n t) :: rest) => (do let __k_arg_6 ← (do let __k_a_3 ← (do let __k_el_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_type t cs)); KayoBody.err __k_tr_0); pure (KParam.Param n __k_ca_1)); pure [__k_el_2]); let __k_b_5 ← (do let __k_tr_4 ← ((__kayo_req_resolve_params rest cs)); KayoBody.err __k_tr_4); pure (__k_a_3 ++ __k_b_5)); pure (Except.ok __k_arg_6))) : KayoBody kayo_resolve_paramsIn kayo_resolve_paramsOut String (Except String (List KParam))) Except.error
def kayo_resolve_params_body : kayo_resolve_paramsIn → KayoBody kayo_resolve_paramsIn kayo_resolve_paramsOut Empty kayo_resolve_paramsOut
  | .call_resolve_params ps cs => do let v ← __kayo_body_resolve_params ps cs; pure (.ret_resolve_params v)
def kayo_resolve_params_step (r : kayo_resolve_paramsIn → Outcome kayo_resolve_paramsOut) (s : kayo_resolve_paramsIn) := (kayo_resolve_params_body s).run r
theorem kayo_resolve_params_fuel_mono : FuelMono (runFuel kayo_resolve_params_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_params_body)
def __kayo_fn_resolve_params_fuel (fuel : Nat) (ps : (List KParam)) (cs : NatScope) : Outcome (Except String (List KParam)) := do
  match ← runFuel kayo_resolve_params_step fuel (.call_resolve_params ps cs) with
  | .ret_resolve_params v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_params := @__kayo_fn_resolve_params_fuel
def __kayo_fn_resolve_params (ps : (List KParam)) (cs : NatScope) : Outcome (Except String (List KParam)) := __kayo_fn_resolve_params_fuel defaultFuel ps cs
end
@[expose] section
inductive kayo_desugar_law_body_pipesIn where
  | call_desugar_law_body_pipes (body : KLawBody) (cs : NatScope)
inductive kayo_desugar_law_body_pipesOut where
  | ret_desugar_law_body_pipes : (Except String KLawBody) → kayo_desugar_law_body_pipesOut
abbrev __kayo_req_desugar_law_body_pipes {ε : Type} (body : KLawBody) (cs : NatScope) : KayoBody kayo_desugar_law_body_pipesIn kayo_desugar_law_body_pipesOut ε (Except String KLawBody) :=
  KayoBody.bind (KayoBody.request (.call_desugar_law_body_pipes body cs)) fun
    | .ret_desugar_law_body_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_law_body_pipes (body : KLawBody) (cs : NatScope) : KayoBody kayo_desugar_law_body_pipesIn kayo_desugar_law_body_pipesOut Empty (Except String KLawBody) :=
  KayoBody.finish ((match body with | (KLawBody.Expr e) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes e cs)); KayoBody.err __k_tr_0); pure (KLawBody.Expr __k_ca_1)); pure (Except.ok __k_arg_2)) | (KLawBody.ForallSlice ps m s e) => (do let __k_arg_7 ← (do let __k_ca_6 ← (do let __k_tr_3 ← (do let __k_arg_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_v2_param_names (KayoMap.getOr (cs).types m ([] : List KGenericParam)))); pure (__kayo_fn_hide_consts cs __k_arg_4)); KayoBody.lift (__kayo_fn_desugar_expr_pipes e __k_arg_5)); KayoBody.err __k_tr_3); pure (KLawBody.ForallSlice ps m s __k_ca_6)); pure (Except.ok __k_arg_7)) | (KLawBody.ForallSliceInst ps m ts s e) => (do let __k_arg_14 ← (do let __k_ca_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_resolve_type_args ts (KayoMap.getOr (cs).types m ([] : List KGenericParam)) cs)); KayoBody.err __k_tr_8); let __k_ca_13 ← (do let __k_tr_10 ← (do let __k_arg_12 ← (do let __k_arg_11 ← (KayoLift.kLift (__kayo_fn_v2_param_names (KayoMap.getOr (cs).types m ([] : List KGenericParam)))); pure (__kayo_fn_hide_consts cs __k_arg_11)); KayoBody.lift (__kayo_fn_desugar_expr_pipes e __k_arg_12)); KayoBody.err __k_tr_10); pure (KLawBody.ForallSliceInst ps m __k_ca_9 s __k_ca_13)); pure (Except.ok __k_arg_14)) | (KLawBody.ForallVals ps e) => (do let __k_arg_19 ← (do let __k_ca_16 ← (do let __k_tr_15 ← (KayoBody.lift (__kayo_fn_resolve_params ps cs)); KayoBody.err __k_tr_15); let __k_ca_18 ← (do let __k_tr_17 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes e cs)); KayoBody.err __k_tr_17); pure (KLawBody.ForallVals __k_ca_16 __k_ca_18)); pure (Except.ok __k_arg_19))) : KayoBody kayo_desugar_law_body_pipesIn kayo_desugar_law_body_pipesOut String (Except String KLawBody)) Except.error
def kayo_desugar_law_body_pipes_body : kayo_desugar_law_body_pipesIn → KayoBody kayo_desugar_law_body_pipesIn kayo_desugar_law_body_pipesOut Empty kayo_desugar_law_body_pipesOut
  | .call_desugar_law_body_pipes body cs => do let v ← __kayo_body_desugar_law_body_pipes body cs; pure (.ret_desugar_law_body_pipes v)
def kayo_desugar_law_body_pipes_step (r : kayo_desugar_law_body_pipesIn → Outcome kayo_desugar_law_body_pipesOut) (s : kayo_desugar_law_body_pipesIn) := (kayo_desugar_law_body_pipes_body s).run r
theorem kayo_desugar_law_body_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_law_body_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_law_body_pipes_body)
def __kayo_fn_desugar_law_body_pipes_fuel (fuel : Nat) (body : KLawBody) (cs : NatScope) : Outcome (Except String KLawBody) := do
  match ← runFuel kayo_desugar_law_body_pipes_step fuel (.call_desugar_law_body_pipes body cs) with
  | .ret_desugar_law_body_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_law_body_pipes := @__kayo_fn_desugar_law_body_pipes_fuel
def __kayo_fn_desugar_law_body_pipes (body : KLawBody) (cs : NatScope) : Outcome (Except String KLawBody) := __kayo_fn_desugar_law_body_pipes_fuel defaultFuel body cs
end
@[expose] section
inductive kayo_desugar_law_pipesIn where
  | call_desugar_law_pipes (decl : KLawDecl) (cs : NatScope)
inductive kayo_desugar_law_pipesOut where
  | ret_desugar_law_pipes : (Except String KLawDecl) → kayo_desugar_law_pipesOut
abbrev __kayo_req_desugar_law_pipes {ε : Type} (decl : KLawDecl) (cs : NatScope) : KayoBody kayo_desugar_law_pipesIn kayo_desugar_law_pipesOut ε (Except String KLawDecl) :=
  KayoBody.bind (KayoBody.request (.call_desugar_law_pipes decl cs)) fun
    | .ret_desugar_law_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_law_pipes (decl : KLawDecl) (cs : NatScope) : KayoBody kayo_desugar_law_pipesIn kayo_desugar_law_pipesOut Empty (Except String KLawDecl) :=
  KayoBody.finish ((match decl with | (KLawDecl.Law n b) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_law_body_pipes b cs)); KayoBody.err __k_tr_0); pure (KLawDecl.Law n __k_ca_1)); pure (Except.ok __k_arg_2)) | (KLawDecl.LawUsing n b us) => (do let __k_arg_5 ← (do let __k_ca_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_desugar_law_body_pipes b cs)); KayoBody.err __k_tr_3); pure (KLawDecl.LawUsing n __k_ca_4 us)); pure (Except.ok __k_arg_5)) | (KLawDecl.Premise n b us) => (do let __k_arg_8 ← (do let __k_ca_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_desugar_law_body_pipes b cs)); KayoBody.err __k_tr_6); pure (KLawDecl.Premise n __k_ca_7 us)); pure (Except.ok __k_arg_8))) : KayoBody kayo_desugar_law_pipesIn kayo_desugar_law_pipesOut String (Except String KLawDecl)) Except.error
def kayo_desugar_law_pipes_body : kayo_desugar_law_pipesIn → KayoBody kayo_desugar_law_pipesIn kayo_desugar_law_pipesOut Empty kayo_desugar_law_pipesOut
  | .call_desugar_law_pipes decl cs => do let v ← __kayo_body_desugar_law_pipes decl cs; pure (.ret_desugar_law_pipes v)
def kayo_desugar_law_pipes_step (r : kayo_desugar_law_pipesIn → Outcome kayo_desugar_law_pipesOut) (s : kayo_desugar_law_pipesIn) := (kayo_desugar_law_pipes_body s).run r
theorem kayo_desugar_law_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_law_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_law_pipes_body)
def __kayo_fn_desugar_law_pipes_fuel (fuel : Nat) (decl : KLawDecl) (cs : NatScope) : Outcome (Except String KLawDecl) := do
  match ← runFuel kayo_desugar_law_pipes_step fuel (.call_desugar_law_pipes decl cs) with
  | .ret_desugar_law_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_law_pipes := @__kayo_fn_desugar_law_pipes_fuel
def __kayo_fn_desugar_law_pipes (decl : KLawDecl) (cs : NatScope) : Outcome (Except String KLawDecl) := __kayo_fn_desugar_law_pipes_fuel defaultFuel decl cs
end
@[expose] section
inductive kayo_desugar_hook_items_pipesIn where
  | call_desugar_hook_items_pipes (hs : (List KHookItem)) (cs : NatScope)
inductive kayo_desugar_hook_items_pipesOut where
  | ret_desugar_hook_items_pipes : (Except String (List KHookItem)) → kayo_desugar_hook_items_pipesOut
abbrev __kayo_req_desugar_hook_items_pipes {ε : Type} (hs : (List KHookItem)) (cs : NatScope) : KayoBody kayo_desugar_hook_items_pipesIn kayo_desugar_hook_items_pipesOut ε (Except String (List KHookItem)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_hook_items_pipes hs cs)) fun
    | .ret_desugar_hook_items_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_hook_items_pipes (hs : (List KHookItem)) (cs : NatScope) : KayoBody kayo_desugar_hook_items_pipesIn kayo_desugar_hook_items_pipesOut Empty (Except String (List KHookItem)) :=
  KayoBody.finish ((match hs with | [] => (pure (Except.ok ([] : List KHookItem))) | (h :: rest) => (do let __k_lv_4 ← (match h with | (KHookItem.FnSig attrs n ps rt) => (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_attrs_pipes attrs cs)); KayoBody.err __k_tr_0); pure (KHookItem.FnSig __k_ca_1 n ps rt)) | (KHookItem.Law l) => (do let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_desugar_law_pipes l cs)); KayoBody.err __k_tr_2); pure (KHookItem.Law __k_ca_3))); (let h2 := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_desugar_hook_items_pipes rest cs)); KayoBody.err __k_tr_5); (let r2 := __k_lv_6; (pure (Except.ok ([h2] ++ r2)))))))) : KayoBody kayo_desugar_hook_items_pipesIn kayo_desugar_hook_items_pipesOut String (Except String (List KHookItem))) Except.error
def kayo_desugar_hook_items_pipes_body : kayo_desugar_hook_items_pipesIn → KayoBody kayo_desugar_hook_items_pipesIn kayo_desugar_hook_items_pipesOut Empty kayo_desugar_hook_items_pipesOut
  | .call_desugar_hook_items_pipes hs cs => do let v ← __kayo_body_desugar_hook_items_pipes hs cs; pure (.ret_desugar_hook_items_pipes v)
def kayo_desugar_hook_items_pipes_step (r : kayo_desugar_hook_items_pipesIn → Outcome kayo_desugar_hook_items_pipesOut) (s : kayo_desugar_hook_items_pipesIn) := (kayo_desugar_hook_items_pipes_body s).run r
theorem kayo_desugar_hook_items_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_hook_items_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_hook_items_pipes_body)
def __kayo_fn_desugar_hook_items_pipes_fuel (fuel : Nat) (hs : (List KHookItem)) (cs : NatScope) : Outcome (Except String (List KHookItem)) := do
  match ← runFuel kayo_desugar_hook_items_pipes_step fuel (.call_desugar_hook_items_pipes hs cs) with
  | .ret_desugar_hook_items_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_hook_items_pipes := @__kayo_fn_desugar_hook_items_pipes_fuel
def __kayo_fn_desugar_hook_items_pipes (hs : (List KHookItem)) (cs : NatScope) : Outcome (Except String (List KHookItem)) := __kayo_fn_desugar_hook_items_pipes_fuel defaultFuel hs cs
end
@[expose] section
inductive kayo_desugar_state_expr_pipesIn where
  | call_desugar_state_expr_pipes (se : KStateExpr) (cs : NatScope)
  | call_desugar_state_match_arms_pipes (arms : (List KStateMatchArm)) (cs : NatScope)
inductive kayo_desugar_state_expr_pipesOut where
  | ret_desugar_state_expr_pipes : (Except String KStateExpr) → kayo_desugar_state_expr_pipesOut
  | ret_desugar_state_match_arms_pipes : (Except String (List KStateMatchArm)) → kayo_desugar_state_expr_pipesOut
abbrev __kayo_req_desugar_state_expr_pipes {ε : Type} (se : KStateExpr) (cs : NatScope) : KayoBody kayo_desugar_state_expr_pipesIn kayo_desugar_state_expr_pipesOut ε (Except String KStateExpr) :=
  KayoBody.bind (KayoBody.request (.call_desugar_state_expr_pipes se cs)) fun
    | .ret_desugar_state_expr_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_desugar_state_match_arms_pipes {ε : Type} (arms : (List KStateMatchArm)) (cs : NatScope) : KayoBody kayo_desugar_state_expr_pipesIn kayo_desugar_state_expr_pipesOut ε (Except String (List KStateMatchArm)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_state_match_arms_pipes arms cs)) fun
    | .ret_desugar_state_match_arms_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_state_expr_pipes (se : KStateExpr) (cs : NatScope) : KayoBody kayo_desugar_state_expr_pipesIn kayo_desugar_state_expr_pipesOut Empty (Except String KStateExpr) :=
  KayoBody.finish ((match se with | (KStateExpr.Unit n) => (pure (Except.ok (KStateExpr.Unit n))) | (KStateExpr.Tuple n args) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_expr_list_pipes args cs)); KayoBody.err __k_tr_0); pure (KStateExpr.Tuple n __k_ca_1)); pure (Except.ok __k_arg_2)) | (KStateExpr.Struct n fs) => (do let __k_arg_5 ← (do let __k_ca_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_desugar_field_inits_pipes fs cs)); KayoBody.err __k_tr_3); pure (KStateExpr.Struct n __k_ca_4)); pure (Except.ok __k_arg_5)) | (KStateExpr.If (KCondExpr.Wrap c) t e) => (do let __k_arg_13 ← (do let __k_ca_8 ← (do let __k_ca_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes c cs)); KayoBody.err __k_tr_6); pure (KCondExpr.Wrap __k_ca_7)); let __k_ca_10 ← (do let __k_tr_9 ← ((__kayo_req_desugar_state_expr_pipes t cs)); KayoBody.err __k_tr_9); let __k_ca_12 ← (do let __k_tr_11 ← ((__kayo_req_desugar_state_expr_pipes e cs)); KayoBody.err __k_tr_11); pure (KStateExpr.If __k_ca_8 __k_ca_10 __k_ca_12)); pure (Except.ok __k_arg_13)) | (KStateExpr.Match (KCondExpr.Wrap c) arms) => (do let __k_arg_19 ← (do let __k_ca_16 ← (do let __k_ca_15 ← (do let __k_tr_14 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes c cs)); KayoBody.err __k_tr_14); pure (KCondExpr.Wrap __k_ca_15)); let __k_ca_18 ← (do let __k_tr_17 ← ((__kayo_req_desugar_state_match_arms_pipes arms cs)); KayoBody.err __k_tr_17); pure (KStateExpr.Match __k_ca_16 __k_ca_18)); pure (Except.ok __k_arg_19))) : KayoBody kayo_desugar_state_expr_pipesIn kayo_desugar_state_expr_pipesOut String (Except String KStateExpr)) Except.error
def __kayo_body_desugar_state_match_arms_pipes (arms : (List KStateMatchArm)) (cs : NatScope) : KayoBody kayo_desugar_state_expr_pipesIn kayo_desugar_state_expr_pipesOut Empty (Except String (List KStateMatchArm)) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok ([] : List KStateMatchArm))) | ((KStateMatchArm.Arm p se) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_desugar_state_expr_pipes se cs)); KayoBody.err __k_tr_0); (let se2 := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_desugar_state_match_arms_pipes rest cs)); KayoBody.err __k_tr_2); (let r2 := __k_lv_3; (pure (Except.ok ([(KStateMatchArm.Arm p se2)] ++ r2)))))))) : KayoBody kayo_desugar_state_expr_pipesIn kayo_desugar_state_expr_pipesOut String (Except String (List KStateMatchArm))) Except.error
def kayo_desugar_state_expr_pipes_body : kayo_desugar_state_expr_pipesIn → KayoBody kayo_desugar_state_expr_pipesIn kayo_desugar_state_expr_pipesOut Empty kayo_desugar_state_expr_pipesOut
  | .call_desugar_state_expr_pipes se cs => do let v ← __kayo_body_desugar_state_expr_pipes se cs; pure (.ret_desugar_state_expr_pipes v)
  | .call_desugar_state_match_arms_pipes arms cs => do let v ← __kayo_body_desugar_state_match_arms_pipes arms cs; pure (.ret_desugar_state_match_arms_pipes v)
def kayo_desugar_state_expr_pipes_step (r : kayo_desugar_state_expr_pipesIn → Outcome kayo_desugar_state_expr_pipesOut) (s : kayo_desugar_state_expr_pipesIn) := (kayo_desugar_state_expr_pipes_body s).run r
theorem kayo_desugar_state_expr_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_state_expr_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_state_expr_pipes_body)
theorem kayo_desugar_state_expr_pipes_step_eq (__r : kayo_desugar_state_expr_pipesIn → Outcome kayo_desugar_state_expr_pipesOut) (se : KStateExpr) (cs : NatScope) :
    kayo_desugar_state_expr_pipes_step __r (.call_desugar_state_expr_pipes se cs) =
      KayoProg.run (do let v ← __kayo_body_desugar_state_expr_pipes se cs; pure (.ret_desugar_state_expr_pipes v)) __r := rfl
abbrev kayo_desugar_state_match_arms_pipesIn := kayo_desugar_state_expr_pipesIn
abbrev kayo_desugar_state_match_arms_pipesOut := kayo_desugar_state_expr_pipesOut
abbrev kayo_desugar_state_match_arms_pipes_step := kayo_desugar_state_expr_pipes_step
theorem kayo_desugar_state_match_arms_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_state_match_arms_pipes_step) := kayo_desugar_state_expr_pipes_fuel_mono
theorem kayo_desugar_state_match_arms_pipes_step_eq (__r : kayo_desugar_state_expr_pipesIn → Outcome kayo_desugar_state_expr_pipesOut) (arms : (List KStateMatchArm)) (cs : NatScope) :
    kayo_desugar_state_match_arms_pipes_step __r (.call_desugar_state_match_arms_pipes arms cs) =
      KayoProg.run (do let v ← __kayo_body_desugar_state_match_arms_pipes arms cs; pure (.ret_desugar_state_match_arms_pipes v)) __r := rfl
def __kayo_fn_desugar_state_expr_pipes_fuel (fuel : Nat) (se : KStateExpr) (cs : NatScope) : Outcome (Except String KStateExpr) := do
  match ← runFuel kayo_desugar_state_expr_pipes_step fuel (.call_desugar_state_expr_pipes se cs) with
  | .ret_desugar_state_expr_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_state_expr_pipes := @__kayo_fn_desugar_state_expr_pipes_fuel
def __kayo_fn_desugar_state_expr_pipes (se : KStateExpr) (cs : NatScope) : Outcome (Except String KStateExpr) := __kayo_fn_desugar_state_expr_pipes_fuel defaultFuel se cs
def __kayo_fn_desugar_state_match_arms_pipes_fuel (fuel : Nat) (arms : (List KStateMatchArm)) (cs : NatScope) : Outcome (Except String (List KStateMatchArm)) := do
  match ← runFuel kayo_desugar_state_expr_pipes_step fuel (.call_desugar_state_match_arms_pipes arms cs) with
  | .ret_desugar_state_match_arms_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_state_match_arms_pipes := @__kayo_fn_desugar_state_match_arms_pipes_fuel
def __kayo_fn_desugar_state_match_arms_pipes (arms : (List KStateMatchArm)) (cs : NatScope) : Outcome (Except String (List KStateMatchArm)) := __kayo_fn_desugar_state_match_arms_pipes_fuel defaultFuel arms cs
end
@[expose] section
inductive kayo_desugar_tape_diffs_pipesIn where
  | call_desugar_tape_diffs_pipes (ds : (List KTapeDiff)) (cs : NatScope)
inductive kayo_desugar_tape_diffs_pipesOut where
  | ret_desugar_tape_diffs_pipes : (Except String (List KTapeDiff)) → kayo_desugar_tape_diffs_pipesOut
abbrev __kayo_req_desugar_tape_diffs_pipes {ε : Type} (ds : (List KTapeDiff)) (cs : NatScope) : KayoBody kayo_desugar_tape_diffs_pipesIn kayo_desugar_tape_diffs_pipesOut ε (Except String (List KTapeDiff)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_tape_diffs_pipes ds cs)) fun
    | .ret_desugar_tape_diffs_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_tape_diffs_pipes (ds : (List KTapeDiff)) (cs : NatScope) : KayoBody kayo_desugar_tape_diffs_pipesIn kayo_desugar_tape_diffs_pipesOut Empty (Except String (List KTapeDiff)) :=
  KayoBody.finish ((match ds with | [] => (pure (Except.ok ([] : List KTapeDiff))) | (d :: rest) => (do let __k_lv_2 ← (match d with | (KTapeDiff.Read n p) => (pure (KTapeDiff.Read n p)) | (KTapeDiff.Write n p e) => (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes e cs)); KayoBody.err __k_tr_0); pure (KTapeDiff.Write n p __k_ca_1))); (let d2 := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_desugar_tape_diffs_pipes rest cs)); KayoBody.err __k_tr_3); (let r2 := __k_lv_4; (pure (Except.ok ([d2] ++ r2)))))))) : KayoBody kayo_desugar_tape_diffs_pipesIn kayo_desugar_tape_diffs_pipesOut String (Except String (List KTapeDiff))) Except.error
def kayo_desugar_tape_diffs_pipes_body : kayo_desugar_tape_diffs_pipesIn → KayoBody kayo_desugar_tape_diffs_pipesIn kayo_desugar_tape_diffs_pipesOut Empty kayo_desugar_tape_diffs_pipesOut
  | .call_desugar_tape_diffs_pipes ds cs => do let v ← __kayo_body_desugar_tape_diffs_pipes ds cs; pure (.ret_desugar_tape_diffs_pipes v)
def kayo_desugar_tape_diffs_pipes_step (r : kayo_desugar_tape_diffs_pipesIn → Outcome kayo_desugar_tape_diffs_pipesOut) (s : kayo_desugar_tape_diffs_pipesIn) := (kayo_desugar_tape_diffs_pipes_body s).run r
theorem kayo_desugar_tape_diffs_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_tape_diffs_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_tape_diffs_pipes_body)
def __kayo_fn_desugar_tape_diffs_pipes_fuel (fuel : Nat) (ds : (List KTapeDiff)) (cs : NatScope) : Outcome (Except String (List KTapeDiff)) := do
  match ← runFuel kayo_desugar_tape_diffs_pipes_step fuel (.call_desugar_tape_diffs_pipes ds cs) with
  | .ret_desugar_tape_diffs_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_tape_diffs_pipes := @__kayo_fn_desugar_tape_diffs_pipes_fuel
def __kayo_fn_desugar_tape_diffs_pipes (ds : (List KTapeDiff)) (cs : NatScope) : Outcome (Except String (List KTapeDiff)) := __kayo_fn_desugar_tape_diffs_pipes_fuel defaultFuel ds cs
end
@[expose] section
inductive kayo_desugar_tape_or_inits_pipesIn where
  | call_desugar_tape_or_inits_pipes (xs : (List KTapeOrInit)) (cs : NatScope)
inductive kayo_desugar_tape_or_inits_pipesOut where
  | ret_desugar_tape_or_inits_pipes : (Except String (List KTapeOrInit)) → kayo_desugar_tape_or_inits_pipesOut
abbrev __kayo_req_desugar_tape_or_inits_pipes {ε : Type} (xs : (List KTapeOrInit)) (cs : NatScope) : KayoBody kayo_desugar_tape_or_inits_pipesIn kayo_desugar_tape_or_inits_pipesOut ε (Except String (List KTapeOrInit)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_tape_or_inits_pipes xs cs)) fun
    | .ret_desugar_tape_or_inits_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_tape_or_inits_pipes (xs : (List KTapeOrInit)) (cs : NatScope) : KayoBody kayo_desugar_tape_or_inits_pipesIn kayo_desugar_tape_or_inits_pipesOut Empty (Except String (List KTapeOrInit)) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok ([] : List KTapeOrInit))) | (x :: rest) => (do let __k_lv_8 ← (match x with | (KTapeOrInit.ReadOrInit n e) => (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes e cs)); KayoBody.err __k_tr_0); pure (KTapeOrInit.ReadOrInit n __k_ca_1)) | (KTapeOrInit.ReadWild n) => (pure (KTapeOrInit.ReadWild n)) | (KTapeOrInit.WriteExpr n a b) => (do let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes a cs)); KayoBody.err __k_tr_2); let __k_ca_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes b cs)); KayoBody.err __k_tr_4); pure (KTapeOrInit.WriteExpr n __k_ca_3 __k_ca_5)) | (KTapeOrInit.WriteWild n b) => (do let __k_ca_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes b cs)); KayoBody.err __k_tr_6); pure (KTapeOrInit.WriteWild n __k_ca_7))); (let x2 := __k_lv_8; (do let __k_lv_10 ← (do let __k_tr_9 ← ((__kayo_req_desugar_tape_or_inits_pipes rest cs)); KayoBody.err __k_tr_9); (let r2 := __k_lv_10; (pure (Except.ok ([x2] ++ r2)))))))) : KayoBody kayo_desugar_tape_or_inits_pipesIn kayo_desugar_tape_or_inits_pipesOut String (Except String (List KTapeOrInit))) Except.error
def kayo_desugar_tape_or_inits_pipes_body : kayo_desugar_tape_or_inits_pipesIn → KayoBody kayo_desugar_tape_or_inits_pipesIn kayo_desugar_tape_or_inits_pipesOut Empty kayo_desugar_tape_or_inits_pipesOut
  | .call_desugar_tape_or_inits_pipes xs cs => do let v ← __kayo_body_desugar_tape_or_inits_pipes xs cs; pure (.ret_desugar_tape_or_inits_pipes v)
def kayo_desugar_tape_or_inits_pipes_step (r : kayo_desugar_tape_or_inits_pipesIn → Outcome kayo_desugar_tape_or_inits_pipesOut) (s : kayo_desugar_tape_or_inits_pipesIn) := (kayo_desugar_tape_or_inits_pipes_body s).run r
theorem kayo_desugar_tape_or_inits_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_tape_or_inits_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_tape_or_inits_pipes_body)
def __kayo_fn_desugar_tape_or_inits_pipes_fuel (fuel : Nat) (xs : (List KTapeOrInit)) (cs : NatScope) : Outcome (Except String (List KTapeOrInit)) := do
  match ← runFuel kayo_desugar_tape_or_inits_pipes_step fuel (.call_desugar_tape_or_inits_pipes xs cs) with
  | .ret_desugar_tape_or_inits_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_tape_or_inits_pipes := @__kayo_fn_desugar_tape_or_inits_pipes_fuel
def __kayo_fn_desugar_tape_or_inits_pipes (xs : (List KTapeOrInit)) (cs : NatScope) : Outcome (Except String (List KTapeOrInit)) := __kayo_fn_desugar_tape_or_inits_pipes_fuel defaultFuel xs cs
end
@[expose] section
inductive kayo_desugar_rule_body_pipesIn where
  | call_desugar_rule_body_pipes (body : KRuleBody) (cs : NatScope)
inductive kayo_desugar_rule_body_pipesOut where
  | ret_desugar_rule_body_pipes : (Except String KRuleBody) → kayo_desugar_rule_body_pipesOut
abbrev __kayo_req_desugar_rule_body_pipes {ε : Type} (body : KRuleBody) (cs : NatScope) : KayoBody kayo_desugar_rule_body_pipesIn kayo_desugar_rule_body_pipesOut ε (Except String KRuleBody) :=
  KayoBody.bind (KayoBody.request (.call_desugar_rule_body_pipes body cs)) fun
    | .ret_desugar_rule_body_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_rule_body_pipes (body : KRuleBody) (cs : NatScope) : KayoBody kayo_desugar_rule_body_pipesIn kayo_desugar_rule_body_pipesOut Empty (Except String KRuleBody) :=
  KayoBody.finish ((match body with | (KRuleBody.Plain ds) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_tape_diffs_pipes ds cs)); KayoBody.err __k_tr_0); pure (KRuleBody.Plain __k_ca_1)); pure (Except.ok __k_arg_2)) | (KRuleBody.TransTuple sp st args ds) => (do let __k_arg_7 ← (do let __k_ca_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_desugar_expr_list_pipes args cs)); KayoBody.err __k_tr_3); let __k_ca_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_desugar_tape_diffs_pipes ds cs)); KayoBody.err __k_tr_5); pure (KRuleBody.TransTuple sp st __k_ca_4 __k_ca_6)); pure (Except.ok __k_arg_7)) | (KRuleBody.TransIf sp (KCondExpr.Wrap c) s1 s2 ds) => (do let __k_arg_17 ← (do let __k_ca_10 ← (do let __k_ca_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes c cs)); KayoBody.err __k_tr_8); pure (KCondExpr.Wrap __k_ca_9)); let __k_ca_12 ← (do let __k_tr_11 ← (KayoBody.lift (__kayo_fn_desugar_state_expr_pipes s1 cs)); KayoBody.err __k_tr_11); let __k_ca_14 ← (do let __k_tr_13 ← (KayoBody.lift (__kayo_fn_desugar_state_expr_pipes s2 cs)); KayoBody.err __k_tr_13); let __k_ca_16 ← (do let __k_tr_15 ← (KayoBody.lift (__kayo_fn_desugar_tape_diffs_pipes ds cs)); KayoBody.err __k_tr_15); pure (KRuleBody.TransIf sp __k_ca_10 __k_ca_12 __k_ca_14 __k_ca_16)); pure (Except.ok __k_arg_17)) | (KRuleBody.TransMatch sp (KCondExpr.Wrap c) arms ds) => (do let __k_arg_25 ← (do let __k_ca_20 ← (do let __k_ca_19 ← (do let __k_tr_18 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes c cs)); KayoBody.err __k_tr_18); pure (KCondExpr.Wrap __k_ca_19)); let __k_ca_22 ← (do let __k_tr_21 ← (KayoBody.lift (__kayo_fn_desugar_state_match_arms_pipes arms cs)); KayoBody.err __k_tr_21); let __k_ca_24 ← (do let __k_tr_23 ← (KayoBody.lift (__kayo_fn_desugar_tape_diffs_pipes ds cs)); KayoBody.err __k_tr_23); pure (KRuleBody.TransMatch sp __k_ca_20 __k_ca_22 __k_ca_24)); pure (Except.ok __k_arg_25)) | (KRuleBody.TransBrace sp st xs second) => (do let __k_lv_27 ← (do let __k_tr_26 ← (KayoBody.lift (__kayo_fn_desugar_tape_or_inits_pipes xs cs)); KayoBody.err __k_tr_26); (let xs2 := __k_lv_27; (do let __k_lv_30 ← (match second with | (KRuleSecondBrace.None ) => (pure KRuleSecondBrace.None) | (KRuleSecondBrace.Diffs ds) => (do let __k_ca_29 ← (do let __k_tr_28 ← (KayoBody.lift (__kayo_fn_desugar_tape_diffs_pipes ds cs)); KayoBody.err __k_tr_28); pure (KRuleSecondBrace.Diffs __k_ca_29))); (let sec2 := __k_lv_30; (pure (Except.ok (KRuleBody.TransBrace sp st xs2 sec2)))))))) : KayoBody kayo_desugar_rule_body_pipesIn kayo_desugar_rule_body_pipesOut String (Except String KRuleBody)) Except.error
def kayo_desugar_rule_body_pipes_body : kayo_desugar_rule_body_pipesIn → KayoBody kayo_desugar_rule_body_pipesIn kayo_desugar_rule_body_pipesOut Empty kayo_desugar_rule_body_pipesOut
  | .call_desugar_rule_body_pipes body cs => do let v ← __kayo_body_desugar_rule_body_pipes body cs; pure (.ret_desugar_rule_body_pipes v)
def kayo_desugar_rule_body_pipes_step (r : kayo_desugar_rule_body_pipesIn → Outcome kayo_desugar_rule_body_pipesOut) (s : kayo_desugar_rule_body_pipesIn) := (kayo_desugar_rule_body_pipes_body s).run r
theorem kayo_desugar_rule_body_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_rule_body_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_rule_body_pipes_body)
def __kayo_fn_desugar_rule_body_pipes_fuel (fuel : Nat) (body : KRuleBody) (cs : NatScope) : Outcome (Except String KRuleBody) := do
  match ← runFuel kayo_desugar_rule_body_pipes_step fuel (.call_desugar_rule_body_pipes body cs) with
  | .ret_desugar_rule_body_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_rule_body_pipes := @__kayo_fn_desugar_rule_body_pipes_fuel
def __kayo_fn_desugar_rule_body_pipes (body : KRuleBody) (cs : NatScope) : Outcome (Except String KRuleBody) := __kayo_fn_desugar_rule_body_pipes_fuel defaultFuel body cs
end
@[expose] section
inductive kayo_desugar_machine_items_pipesIn where
  | call_desugar_machine_items_pipes (items : (List KMachineItem)) (cs : NatScope)
inductive kayo_desugar_machine_items_pipesOut where
  | ret_desugar_machine_items_pipes : (Except String (List KMachineItem)) → kayo_desugar_machine_items_pipesOut
abbrev __kayo_req_desugar_machine_items_pipes {ε : Type} (items : (List KMachineItem)) (cs : NatScope) : KayoBody kayo_desugar_machine_items_pipesIn kayo_desugar_machine_items_pipesOut ε (Except String (List KMachineItem)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_machine_items_pipes items cs)) fun
    | .ret_desugar_machine_items_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_machine_items_pipes (items : (List KMachineItem)) (cs : NatScope) : KayoBody kayo_desugar_machine_items_pipesIn kayo_desugar_machine_items_pipesOut Empty (Except String (List KMachineItem)) :=
  KayoBody.finish ((match items with | [] => (pure (Except.ok ([] : List KMachineItem))) | (item :: rest) => (do let __k_lv_8 ← (match item with | (KMachineItem.Rule (KRuleDecl.Rule n ps rt body guard)) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_rule_body_pipes body cs)); KayoBody.err __k_tr_0); (let body2 := __k_lv_1; (do let __k_lv_4 ← (match guard with | (Option.some b) => (do let __k_arg_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_desugar_block_pipes b cs)); KayoBody.err __k_tr_2); pure (Option.some __k_arg_3)) | Option.none => (pure Option.none)); (let g2 := __k_lv_4; (pure (KMachineItem.Rule (KRuleDecl.Rule n ps rt body2 g2))))))) | (KMachineItem.Rule (KRuleDecl.Pure n ps rt expr)) => (do let __k_ca_7 ← (do let __k_ca_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes expr cs)); KayoBody.err __k_tr_5); pure (KRuleDecl.Pure n ps rt __k_ca_6)); pure (KMachineItem.Rule __k_ca_7)) | other => (pure other)); (let item2 := __k_lv_8; (do let __k_lv_10 ← (do let __k_tr_9 ← ((__kayo_req_desugar_machine_items_pipes rest cs)); KayoBody.err __k_tr_9); (let r2 := __k_lv_10; (pure (Except.ok ([item2] ++ r2)))))))) : KayoBody kayo_desugar_machine_items_pipesIn kayo_desugar_machine_items_pipesOut String (Except String (List KMachineItem))) Except.error
def kayo_desugar_machine_items_pipes_body : kayo_desugar_machine_items_pipesIn → KayoBody kayo_desugar_machine_items_pipesIn kayo_desugar_machine_items_pipesOut Empty kayo_desugar_machine_items_pipesOut
  | .call_desugar_machine_items_pipes items cs => do let v ← __kayo_body_desugar_machine_items_pipes items cs; pure (.ret_desugar_machine_items_pipes v)
def kayo_desugar_machine_items_pipes_step (r : kayo_desugar_machine_items_pipesIn → Outcome kayo_desugar_machine_items_pipesOut) (s : kayo_desugar_machine_items_pipesIn) := (kayo_desugar_machine_items_pipes_body s).run r
theorem kayo_desugar_machine_items_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_machine_items_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_machine_items_pipes_body)
def __kayo_fn_desugar_machine_items_pipes_fuel (fuel : Nat) (items : (List KMachineItem)) (cs : NatScope) : Outcome (Except String (List KMachineItem)) := do
  match ← runFuel kayo_desugar_machine_items_pipes_step fuel (.call_desugar_machine_items_pipes items cs) with
  | .ret_desugar_machine_items_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_machine_items_pipes := @__kayo_fn_desugar_machine_items_pipes_fuel
def __kayo_fn_desugar_machine_items_pipes (items : (List KMachineItem)) (cs : NatScope) : Outcome (Except String (List KMachineItem)) := __kayo_fn_desugar_machine_items_pipes_fuel defaultFuel items cs
end
def __kayo_fn_shown_as (cs : NatScope) (private_ref : (Option String)) : NatScope :=
  Id.run ((pure ({ cs with private_ref := private_ref } : NatScope)) : Id NatScope)
@[expose] section
inductive kayo_desugar_top_item_pipesIn where
  | call_desugar_top_item_pipes (item : KTopItem) (cs : NatScope)
inductive kayo_desugar_top_item_pipesOut where
  | ret_desugar_top_item_pipes : (Except String KTopItem) → kayo_desugar_top_item_pipesOut
abbrev __kayo_req_desugar_top_item_pipes {ε : Type} (item : KTopItem) (cs : NatScope) : KayoBody kayo_desugar_top_item_pipesIn kayo_desugar_top_item_pipesOut ε (Except String KTopItem) :=
  KayoBody.bind (KayoBody.request (.call_desugar_top_item_pipes item cs)) fun
    | .ret_desugar_top_item_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_top_item_pipes (item : KTopItem) (cs : NatScope) : KayoBody kayo_desugar_top_item_pipesIn kayo_desugar_top_item_pipesOut Empty (Except String KTopItem) :=
  KayoBody.finish ((match item with | (KTopItem.Pub inner) => (do let __k_arg_4 ← (do let __k_ca_3 ← (do let __k_tr_0 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (match inner with | (KTopItem.Fn (KFnDecl.TransparentFn _ _ _ _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ _ _ _ _ _ _)) => (pure (Option.some "transparent-private-ref")) | _ => (pure Option.none)); pure (__kayo_fn_shown_as cs __k_arg_1)); (__kayo_req_desugar_top_item_pipes inner __k_arg_2)); KayoBody.err __k_tr_0); pure (KTopItem.Pub __k_ca_3)); pure (Except.ok __k_arg_4)) | (KTopItem.Const n ty e) => (do let __k_arg_7 ← (do let __k_ca_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes e cs)); KayoBody.err __k_tr_5); pure (KTopItem.Const n ty __k_ca_6)); pure (Except.ok __k_arg_7)) | (KTopItem.Fn (KFnDecl.Fn attrs n tps ps rt req body)) => (do let __k_lv_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_desugar_attrs_pipes attrs cs)); KayoBody.err __k_tr_8); (let attrs2 := __k_lv_9; (do let __k_lv_12 ← (match req with | (Option.some r) => (do let __k_arg_11 ← (do let __k_tr_10 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes r cs)); KayoBody.err __k_tr_10); pure (Option.some __k_arg_11)) | Option.none => (pure Option.none)); (let req2 := __k_lv_12; (do let __k_arg_16 ← (do let __k_ca_15 ← (do let __k_ca_14 ← (do let __k_tr_13 ← (KayoBody.lift (__kayo_fn_desugar_block_pipes body cs)); KayoBody.err __k_tr_13); pure (KFnDecl.Fn attrs2 n tps ps rt req2 __k_ca_14)); pure (KTopItem.Fn __k_ca_15)); pure (Except.ok __k_arg_16)))))) | (KTopItem.Fn (KFnDecl.PartialFn attrs n tps ps rt req body)) => (do let __k_lv_18 ← (do let __k_tr_17 ← (KayoBody.lift (__kayo_fn_desugar_attrs_pipes attrs cs)); KayoBody.err __k_tr_17); (let attrs2 := __k_lv_18; (do let __k_lv_21 ← (match req with | (Option.some r) => (do let __k_arg_20 ← (do let __k_tr_19 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes r cs)); KayoBody.err __k_tr_19); pure (Option.some __k_arg_20)) | Option.none => (pure Option.none)); (let req2 := __k_lv_21; (do let __k_arg_25 ← (do let __k_ca_24 ← (do let __k_ca_23 ← (do let __k_tr_22 ← (KayoBody.lift (__kayo_fn_desugar_block_pipes body cs)); KayoBody.err __k_tr_22); pure (KFnDecl.PartialFn attrs2 n tps ps rt req2 __k_ca_23)); pure (KTopItem.Fn __k_ca_24)); pure (Except.ok __k_arg_25)))))) | (KTopItem.Fn (KFnDecl.TransparentFn attrs n tps ps rt req body)) => (do let __k_lv_27 ← (do let __k_tr_26 ← (KayoBody.lift (__kayo_fn_desugar_attrs_pipes attrs cs)); KayoBody.err __k_tr_26); (let attrs2 := __k_lv_27; (do let __k_lv_30 ← (match req with | (Option.some r) => (do let __k_arg_29 ← (do let __k_tr_28 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes r cs)); KayoBody.err __k_tr_28); pure (Option.some __k_arg_29)) | Option.none => (pure Option.none)); (let req2 := __k_lv_30; (do let __k_arg_34 ← (do let __k_ca_33 ← (do let __k_ca_32 ← (do let __k_tr_31 ← (KayoBody.lift (__kayo_fn_desugar_block_pipes body cs)); KayoBody.err __k_tr_31); pure (KFnDecl.TransparentFn attrs2 n tps ps rt req2 __k_ca_32)); pure (KTopItem.Fn __k_ca_33)); pure (Except.ok __k_arg_34)))))) | (KTopItem.Fn (KFnDecl.TransparentPartialFn attrs n tps ps rt req body)) => (do let __k_lv_36 ← (do let __k_tr_35 ← (KayoBody.lift (__kayo_fn_desugar_attrs_pipes attrs cs)); KayoBody.err __k_tr_35); (let attrs2 := __k_lv_36; (do let __k_lv_39 ← (match req with | (Option.some r) => (do let __k_arg_38 ← (do let __k_tr_37 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes r cs)); KayoBody.err __k_tr_37); pure (Option.some __k_arg_38)) | Option.none => (pure Option.none)); (let req2 := __k_lv_39; (do let __k_arg_43 ← (do let __k_ca_42 ← (do let __k_ca_41 ← (do let __k_tr_40 ← (KayoBody.lift (__kayo_fn_desugar_block_pipes body cs)); KayoBody.err __k_tr_40); pure (KFnDecl.TransparentPartialFn attrs2 n tps ps rt req2 __k_ca_41)); pure (KTopItem.Fn __k_ca_42)); pure (Except.ok __k_arg_43)))))) | (KTopItem.Machine (KMachineDecl.Machine attrs n tps uses items)) => (do let __k_arg_49 ← (do let __k_ca_48 ← (do let __k_ca_45 ← (do let __k_tr_44 ← (KayoBody.lift (__kayo_fn_desugar_attrs_pipes attrs cs)); KayoBody.err __k_tr_44); let __k_ca_47 ← (do let __k_tr_46 ← (KayoBody.lift (__kayo_fn_desugar_machine_items_pipes items cs)); KayoBody.err __k_tr_46); pure (KMachineDecl.Machine __k_ca_45 n tps uses __k_ca_47)); pure (KTopItem.Machine __k_ca_48)); pure (Except.ok __k_arg_49)) | (KTopItem.Machine (KMachineDecl.Typed attrs n sig tps uses items)) => (do let __k_arg_55 ← (do let __k_ca_54 ← (do let __k_ca_51 ← (do let __k_tr_50 ← (KayoBody.lift (__kayo_fn_desugar_attrs_pipes attrs cs)); KayoBody.err __k_tr_50); let __k_ca_53 ← (do let __k_tr_52 ← (KayoBody.lift (__kayo_fn_desugar_machine_items_pipes items cs)); KayoBody.err __k_tr_52); pure (KMachineDecl.Typed __k_ca_51 n sig tps uses __k_ca_53)); pure (KTopItem.Machine __k_ca_54)); pure (Except.ok __k_arg_55)) | (KTopItem.Effect n g hs) => (do let __k_arg_58 ← (do let __k_ca_57 ← (do let __k_tr_56 ← (KayoBody.lift (__kayo_fn_desugar_hook_items_pipes hs cs)); KayoBody.err __k_tr_56); pure (KTopItem.Effect n g __k_ca_57)); pure (Except.ok __k_arg_58)) | (KTopItem.Law l) => (do let __k_arg_61 ← (do let __k_ca_60 ← (do let __k_tr_59 ← (KayoBody.lift (__kayo_fn_desugar_law_pipes l cs)); KayoBody.err __k_tr_59); pure (KTopItem.Law __k_ca_60)); pure (Except.ok __k_arg_61)) | (KTopItem.Grammar n s t items) => (do let __k_arg_64 ← (do let __k_ca_63 ← (do let __k_tr_62 ← (KayoBody.lift (__kayo_fn_desugar_grammar_items_pipes items cs)); KayoBody.err __k_tr_62); pure (KTopItem.Grammar n s t __k_ca_63)); pure (Except.ok __k_arg_64)) | (KTopItem.Query n ps rt b) => (do let __k_arg_67 ← (do let __k_ca_66 ← (do let __k_tr_65 ← (KayoBody.lift (__kayo_fn_desugar_block_pipes b cs)); KayoBody.err __k_tr_65); pure (KTopItem.Query n ps rt __k_ca_66)); pure (Except.ok __k_arg_67)) | (KTopItem.LawGroup n v ls) => (do let __k_arg_77 ← (do let __k_ca_76 ← (do let __k_tr_68 ← (do let __k_fl_69 ← (pure ls); let __k_fi_70 ← (pure (Except.ok ([] : List KLawDecl))); __k_fl_69.foldlM (fun acc l => (do let __k_arg_75 ← (do let __k_l_72 ← (do let __k_tr_71 ← (pure acc); KayoBody.err __k_tr_71); let __k_e_74 ← (do let __k_tr_73 ← (KayoBody.lift (__kayo_fn_desugar_law_pipes l cs)); KayoBody.err __k_tr_73); pure (__k_l_72 ++ [__k_e_74])); pure (Except.ok __k_arg_75))) __k_fi_70); KayoBody.err __k_tr_68); pure (KTopItem.LawGroup n v __k_ca_76)); pure (Except.ok __k_arg_77)) | (KTopItem.Abi n g its) => (do let __k_arg_88 ← (do let __k_ca_87 ← (do let __k_tr_78 ← (do let __k_fl_79 ← (pure its); let __k_fi_80 ← (pure (Except.ok ([] : List KAbiItem))); __k_fl_79.foldlM (fun acc it => (do let __k_arg_86 ← (do let __k_l_82 ← (do let __k_tr_81 ← (pure acc); KayoBody.err __k_tr_81); let __k_e_85 ← (match it with | (KAbiItem.Law l) => (do let __k_ca_84 ← (do let __k_tr_83 ← (KayoBody.lift (__kayo_fn_desugar_law_pipes l cs)); KayoBody.err __k_tr_83); pure (KAbiItem.Law __k_ca_84)) | _ => (pure it)); pure (__k_l_82 ++ [__k_e_85])); pure (Except.ok __k_arg_86))) __k_fi_80); KayoBody.err __k_tr_78); pure (KTopItem.Abi n g __k_ca_87)); pure (Except.ok __k_arg_88)) | (KTopItem.Refinement n g imp spec fs us) => (do let __k_arg_99 ← (do let __k_ca_98 ← (do let __k_tr_89 ← (do let __k_fl_90 ← (pure fs); let __k_fi_91 ← (pure (Except.ok ([] : List KRefineField))); __k_fl_90.foldlM (fun acc f => (do let __k_arg_97 ← (do let __k_l_93 ← (do let __k_tr_92 ← (pure acc); KayoBody.err __k_tr_92); let __k_e_96 ← (match f with | (KRefineField.Map e) => (do let __k_ca_95 ← (do let __k_tr_94 ← (KayoBody.lift (__kayo_fn_desugar_expr_pipes e cs)); KayoBody.err __k_tr_94); pure (KRefineField.Map __k_ca_95)) | _ => (pure f)); pure (__k_l_93 ++ [__k_e_96])); pure (Except.ok __k_arg_97))) __k_fi_91); KayoBody.err __k_tr_89); pure (KTopItem.Refinement n g imp spec __k_ca_98 us)); pure (Except.ok __k_arg_99)) | other => (pure (Except.ok other))) : KayoBody kayo_desugar_top_item_pipesIn kayo_desugar_top_item_pipesOut String (Except String KTopItem)) Except.error
def kayo_desugar_top_item_pipes_body : kayo_desugar_top_item_pipesIn → KayoBody kayo_desugar_top_item_pipesIn kayo_desugar_top_item_pipesOut Empty kayo_desugar_top_item_pipesOut
  | .call_desugar_top_item_pipes item cs => do let v ← __kayo_body_desugar_top_item_pipes item cs; pure (.ret_desugar_top_item_pipes v)
def kayo_desugar_top_item_pipes_step (r : kayo_desugar_top_item_pipesIn → Outcome kayo_desugar_top_item_pipesOut) (s : kayo_desugar_top_item_pipesIn) := (kayo_desugar_top_item_pipes_body s).run r
theorem kayo_desugar_top_item_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_top_item_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_top_item_pipes_body)
def __kayo_fn_desugar_top_item_pipes_fuel (fuel : Nat) (item : KTopItem) (cs : NatScope) : Outcome (Except String KTopItem) := do
  match ← runFuel kayo_desugar_top_item_pipes_step fuel (.call_desugar_top_item_pipes item cs) with
  | .ret_desugar_top_item_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_top_item_pipes := @__kayo_fn_desugar_top_item_pipes_fuel
def __kayo_fn_desugar_top_item_pipes (item : KTopItem) (cs : NatScope) : Outcome (Except String KTopItem) := __kayo_fn_desugar_top_item_pipes_fuel defaultFuel item cs
end
@[expose] section
inductive kayo_resolve_tapesIn where
  | call_resolve_tapes (ts : (List KTapeDecl)) (cs : NatScope)
inductive kayo_resolve_tapesOut where
  | ret_resolve_tapes : (Except String (List KTapeDecl)) → kayo_resolve_tapesOut
abbrev __kayo_req_resolve_tapes {ε : Type} (ts : (List KTapeDecl)) (cs : NatScope) : KayoBody kayo_resolve_tapesIn kayo_resolve_tapesOut ε (Except String (List KTapeDecl)) :=
  KayoBody.bind (KayoBody.request (.call_resolve_tapes ts cs)) fun
    | .ret_resolve_tapes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_tapes (ts : (List KTapeDecl)) (cs : NatScope) : KayoBody kayo_resolve_tapesIn kayo_resolve_tapesOut Empty (Except String (List KTapeDecl)) :=
  KayoBody.finish ((match ts with | [] => (pure (Except.ok ([] : List KTapeDecl))) | (t :: rest) => (do let __k_lv_6 ← (match t with | (KTapeDecl.Rw n ty) => (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_type ty cs)); KayoBody.err __k_tr_0); pure (KTapeDecl.Rw n __k_ca_1)) | (KTapeDecl.Ro n ty) => (do let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_resolve_type ty cs)); KayoBody.err __k_tr_2); pure (KTapeDecl.Ro n __k_ca_3)) | (KTapeDecl.Spread g) => (do let __k_lv_5 ← (do let __k_tr_4 ← (if (KayoSet.contains (cs).leaky g) then (pure (__kayo_fn_refuse_private_ref cs)) else (pure (Except.ok ()))); KayoBody.err __k_tr_4); (pure t))); (let t2 := __k_lv_6; (do let __k_arg_9 ← (do let __k_b_8 ← (do let __k_tr_7 ← ((__kayo_req_resolve_tapes rest cs)); KayoBody.err __k_tr_7); pure ([t2] ++ __k_b_8)); pure (Except.ok __k_arg_9))))) : KayoBody kayo_resolve_tapesIn kayo_resolve_tapesOut String (Except String (List KTapeDecl))) Except.error
def kayo_resolve_tapes_body : kayo_resolve_tapesIn → KayoBody kayo_resolve_tapesIn kayo_resolve_tapesOut Empty kayo_resolve_tapesOut
  | .call_resolve_tapes ts cs => do let v ← __kayo_body_resolve_tapes ts cs; pure (.ret_resolve_tapes v)
def kayo_resolve_tapes_step (r : kayo_resolve_tapesIn → Outcome kayo_resolve_tapesOut) (s : kayo_resolve_tapesIn) := (kayo_resolve_tapes_body s).run r
theorem kayo_resolve_tapes_fuel_mono : FuelMono (runFuel kayo_resolve_tapes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_tapes_body)
def __kayo_fn_resolve_tapes_fuel (fuel : Nat) (ts : (List KTapeDecl)) (cs : NatScope) : Outcome (Except String (List KTapeDecl)) := do
  match ← runFuel kayo_resolve_tapes_step fuel (.call_resolve_tapes ts cs) with
  | .ret_resolve_tapes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_tapes := @__kayo_fn_resolve_tapes_fuel
def __kayo_fn_resolve_tapes (ts : (List KTapeDecl)) (cs : NatScope) : Outcome (Except String (List KTapeDecl)) := __kayo_fn_resolve_tapes_fuel defaultFuel ts cs
end
@[expose] section
inductive kayo_note_tapes_groupIn where
  | call_note_tapes_group (cs : NatScope) (it : KTopItem)
inductive kayo_note_tapes_groupOut where
  | ret_note_tapes_group : NatScope → kayo_note_tapes_groupOut
abbrev __kayo_req_note_tapes_group {ε : Type} (cs : NatScope) (it : KTopItem) : KayoBody kayo_note_tapes_groupIn kayo_note_tapes_groupOut ε NatScope :=
  KayoBody.bind (KayoBody.request (.call_note_tapes_group cs it)) fun
    | .ret_note_tapes_group v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_note_tapes_group (cs : NatScope) (it : KTopItem) : KayoBody kayo_note_tapes_groupIn kayo_note_tapes_groupOut Empty NatScope :=
  (match it with | (KTopItem.Pub inner) => ((__kayo_req_note_tapes_group cs inner)) | (KTopItem.TapesGroup n ts) => (let shown := (__kayo_fn_shown_as cs (Option.some "private-in-public")); (do let __k_if_4 ← (do let __k_fl_1 ← (pure ts); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun leaks t => (if leaks then pure true else (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_resolve_tapes [t] shown)); pure (__k_cmp_3 == (Except.error "private-in-public"))))) __k_fi_2); if __k_if_4 then (pure ({ cs with leaky := (KayoSet.insert (cs).leaky n) } : NatScope)) else (pure cs))) | _ => (pure cs))
def kayo_note_tapes_group_body : kayo_note_tapes_groupIn → KayoBody kayo_note_tapes_groupIn kayo_note_tapes_groupOut Empty kayo_note_tapes_groupOut
  | .call_note_tapes_group cs it => do let v ← __kayo_body_note_tapes_group cs it; pure (.ret_note_tapes_group v)
def kayo_note_tapes_group_step (r : kayo_note_tapes_groupIn → Outcome kayo_note_tapes_groupOut) (s : kayo_note_tapes_groupIn) := (kayo_note_tapes_group_body s).run r
theorem kayo_note_tapes_group_fuel_mono : FuelMono (runFuel kayo_note_tapes_group_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_note_tapes_group_body)
def __kayo_fn_note_tapes_group_fuel (fuel : Nat) (cs : NatScope) (it : KTopItem) : Outcome NatScope := do
  match ← runFuel kayo_note_tapes_group_step fuel (.call_note_tapes_group cs it) with
  | .ret_note_tapes_group v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_note_tapes_group := @__kayo_fn_note_tapes_group_fuel
def __kayo_fn_note_tapes_group (cs : NatScope) (it : KTopItem) : Outcome NatScope := __kayo_fn_note_tapes_group_fuel defaultFuel cs it
end
@[expose] section
inductive kayo_resolve_fieldsIn where
  | call_resolve_fields (fs : (List KFieldDecl)) (cs : NatScope)
inductive kayo_resolve_fieldsOut where
  | ret_resolve_fields : (Except String (List KFieldDecl)) → kayo_resolve_fieldsOut
abbrev __kayo_req_resolve_fields {ε : Type} (fs : (List KFieldDecl)) (cs : NatScope) : KayoBody kayo_resolve_fieldsIn kayo_resolve_fieldsOut ε (Except String (List KFieldDecl)) :=
  KayoBody.bind (KayoBody.request (.call_resolve_fields fs cs)) fun
    | .ret_resolve_fields v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_fields (fs : (List KFieldDecl)) (cs : NatScope) : KayoBody kayo_resolve_fieldsIn kayo_resolve_fieldsOut Empty (Except String (List KFieldDecl)) :=
  KayoBody.finish ((match fs with | [] => (pure (Except.ok ([] : List KFieldDecl))) | ((KFieldDecl.Field n t) :: rest) => (do let __k_arg_6 ← (do let __k_a_3 ← (do let __k_el_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_type t cs)); KayoBody.err __k_tr_0); pure (KFieldDecl.Field n __k_ca_1)); pure [__k_el_2]); let __k_b_5 ← (do let __k_tr_4 ← ((__kayo_req_resolve_fields rest cs)); KayoBody.err __k_tr_4); pure (__k_a_3 ++ __k_b_5)); pure (Except.ok __k_arg_6))) : KayoBody kayo_resolve_fieldsIn kayo_resolve_fieldsOut String (Except String (List KFieldDecl))) Except.error
def kayo_resolve_fields_body : kayo_resolve_fieldsIn → KayoBody kayo_resolve_fieldsIn kayo_resolve_fieldsOut Empty kayo_resolve_fieldsOut
  | .call_resolve_fields fs cs => do let v ← __kayo_body_resolve_fields fs cs; pure (.ret_resolve_fields v)
def kayo_resolve_fields_step (r : kayo_resolve_fieldsIn → Outcome kayo_resolve_fieldsOut) (s : kayo_resolve_fieldsIn) := (kayo_resolve_fields_body s).run r
theorem kayo_resolve_fields_fuel_mono : FuelMono (runFuel kayo_resolve_fields_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_fields_body)
def __kayo_fn_resolve_fields_fuel (fuel : Nat) (fs : (List KFieldDecl)) (cs : NatScope) : Outcome (Except String (List KFieldDecl)) := do
  match ← runFuel kayo_resolve_fields_step fuel (.call_resolve_fields fs cs) with
  | .ret_resolve_fields v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_fields := @__kayo_fn_resolve_fields_fuel
def __kayo_fn_resolve_fields (fs : (List KFieldDecl)) (cs : NatScope) : Outcome (Except String (List KFieldDecl)) := __kayo_fn_resolve_fields_fuel defaultFuel fs cs
end
@[expose] section
inductive kayo_resolve_headIn where
  | call_resolve_head (t : KType) (cs : NatScope)
inductive kayo_resolve_headOut where
  | ret_resolve_head : (Except String KType) → kayo_resolve_headOut
abbrev __kayo_req_resolve_head {ε : Type} (t : KType) (cs : NatScope) : KayoBody kayo_resolve_headIn kayo_resolve_headOut ε (Except String KType) :=
  KayoBody.bind (KayoBody.request (.call_resolve_head t cs)) fun
    | .ret_resolve_head v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_head (t : KType) (cs : NatScope) : KayoBody kayo_resolve_headIn kayo_resolve_headOut Empty (Except String KType) :=
  (match t with | (KType.MachineStates _ _) => (pure (Except.ok t)) | _ => (KayoBody.lift (__kayo_fn_resolve_type t cs)))
def kayo_resolve_head_body : kayo_resolve_headIn → KayoBody kayo_resolve_headIn kayo_resolve_headOut Empty kayo_resolve_headOut
  | .call_resolve_head t cs => do let v ← __kayo_body_resolve_head t cs; pure (.ret_resolve_head v)
def kayo_resolve_head_step (r : kayo_resolve_headIn → Outcome kayo_resolve_headOut) (s : kayo_resolve_headIn) := (kayo_resolve_head_body s).run r
theorem kayo_resolve_head_fuel_mono : FuelMono (runFuel kayo_resolve_head_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_head_body)
def __kayo_fn_resolve_head_fuel (fuel : Nat) (t : KType) (cs : NatScope) : Outcome (Except String KType) := do
  match ← runFuel kayo_resolve_head_step fuel (.call_resolve_head t cs) with
  | .ret_resolve_head v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_head := @__kayo_fn_resolve_head_fuel
def __kayo_fn_resolve_head (t : KType) (cs : NatScope) : Outcome (Except String KType) := __kayo_fn_resolve_head_fuel defaultFuel t cs
end
@[expose] section
inductive kayo_resolve_boundIn where
  | call_resolve_bound (p : KGenericParam) (cs : NatScope)
inductive kayo_resolve_boundOut where
  | ret_resolve_bound : (Except String KGenericParam) → kayo_resolve_boundOut
abbrev __kayo_req_resolve_bound {ε : Type} (p : KGenericParam) (cs : NatScope) : KayoBody kayo_resolve_boundIn kayo_resolve_boundOut ε (Except String KGenericParam) :=
  KayoBody.bind (KayoBody.request (.call_resolve_bound p cs)) fun
    | .ret_resolve_bound v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_bound (p : KGenericParam) (cs : NatScope) : KayoBody kayo_resolve_boundIn kayo_resolve_boundOut Empty (Except String KGenericParam) :=
  KayoBody.finish ((match p with | (KGenericParam.Bound n b) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_head b cs)); KayoBody.err __k_tr_0); pure (KGenericParam.Bound n __k_ca_1)); pure (Except.ok __k_arg_2)) | (KGenericParam.RefBound n i s) => (do let __k_arg_7 ← (do let __k_ca_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_resolve_head i cs)); KayoBody.err __k_tr_3); let __k_ca_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_resolve_head s cs)); KayoBody.err __k_tr_5); pure (KGenericParam.RefBound n __k_ca_4 __k_ca_6)); pure (Except.ok __k_arg_7)) | (KGenericParam.Type _) | (KGenericParam.ConstNat _) | (KGenericParam.ConstNatGe _ _) => (pure (Except.ok p))) : KayoBody kayo_resolve_boundIn kayo_resolve_boundOut String (Except String KGenericParam)) Except.error
def kayo_resolve_bound_body : kayo_resolve_boundIn → KayoBody kayo_resolve_boundIn kayo_resolve_boundOut Empty kayo_resolve_boundOut
  | .call_resolve_bound p cs => do let v ← __kayo_body_resolve_bound p cs; pure (.ret_resolve_bound v)
def kayo_resolve_bound_step (r : kayo_resolve_boundIn → Outcome kayo_resolve_boundOut) (s : kayo_resolve_boundIn) := (kayo_resolve_bound_body s).run r
theorem kayo_resolve_bound_fuel_mono : FuelMono (runFuel kayo_resolve_bound_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_bound_body)
def __kayo_fn_resolve_bound_fuel (fuel : Nat) (p : KGenericParam) (cs : NatScope) : Outcome (Except String KGenericParam) := do
  match ← runFuel kayo_resolve_bound_step fuel (.call_resolve_bound p cs) with
  | .ret_resolve_bound v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_bound := @__kayo_fn_resolve_bound_fuel
def __kayo_fn_resolve_bound (p : KGenericParam) (cs : NatScope) : Outcome (Except String KGenericParam) := __kayo_fn_resolve_bound_fuel defaultFuel p cs
end
@[expose] section
inductive kayo_resolve_param_listIn where
  | call_resolve_param_list (ps : KGenericParamList) (cs : NatScope)
inductive kayo_resolve_param_listOut where
  | ret_resolve_param_list : (Except String KGenericParamList) → kayo_resolve_param_listOut
abbrev __kayo_req_resolve_param_list {ε : Type} (ps : KGenericParamList) (cs : NatScope) : KayoBody kayo_resolve_param_listIn kayo_resolve_param_listOut ε (Except String KGenericParamList) :=
  KayoBody.bind (KayoBody.request (.call_resolve_param_list ps cs)) fun
    | .ret_resolve_param_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_param_list (ps : KGenericParamList) (cs : NatScope) : KayoBody kayo_resolve_param_listIn kayo_resolve_param_listOut Empty (Except String KGenericParamList) :=
  KayoBody.finish ((match ps with | (KGenericParamList.Single p) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_bound p cs)); KayoBody.err __k_tr_0); pure (KGenericParamList.Single __k_ca_1)); pure (Except.ok __k_arg_2)) | (KGenericParamList.Cons p rest) => (do let __k_arg_7 ← (do let __k_ca_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_resolve_bound p cs)); KayoBody.err __k_tr_3); let __k_ca_6 ← (do let __k_tr_5 ← ((__kayo_req_resolve_param_list rest cs)); KayoBody.err __k_tr_5); pure (KGenericParamList.Cons __k_ca_4 __k_ca_6)); pure (Except.ok __k_arg_7))) : KayoBody kayo_resolve_param_listIn kayo_resolve_param_listOut String (Except String KGenericParamList)) Except.error
def kayo_resolve_param_list_body : kayo_resolve_param_listIn → KayoBody kayo_resolve_param_listIn kayo_resolve_param_listOut Empty kayo_resolve_param_listOut
  | .call_resolve_param_list ps cs => do let v ← __kayo_body_resolve_param_list ps cs; pure (.ret_resolve_param_list v)
def kayo_resolve_param_list_step (r : kayo_resolve_param_listIn → Outcome kayo_resolve_param_listOut) (s : kayo_resolve_param_listIn) := (kayo_resolve_param_list_body s).run r
theorem kayo_resolve_param_list_fuel_mono : FuelMono (runFuel kayo_resolve_param_list_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_param_list_body)
def __kayo_fn_resolve_param_list_fuel (fuel : Nat) (ps : KGenericParamList) (cs : NatScope) : Outcome (Except String KGenericParamList) := do
  match ← runFuel kayo_resolve_param_list_step fuel (.call_resolve_param_list ps cs) with
  | .ret_resolve_param_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_param_list := @__kayo_fn_resolve_param_list_fuel
def __kayo_fn_resolve_param_list (ps : KGenericParamList) (cs : NatScope) : Outcome (Except String KGenericParamList) := __kayo_fn_resolve_param_list_fuel defaultFuel ps cs
end
@[expose] section
inductive kayo_resolve_headerIn where
  | call_resolve_header (g : KGenericParams) (cs : NatScope)
inductive kayo_resolve_headerOut where
  | ret_resolve_header : (Except String KGenericParams) → kayo_resolve_headerOut
abbrev __kayo_req_resolve_header {ε : Type} (g : KGenericParams) (cs : NatScope) : KayoBody kayo_resolve_headerIn kayo_resolve_headerOut ε (Except String KGenericParams) :=
  KayoBody.bind (KayoBody.request (.call_resolve_header g cs)) fun
    | .ret_resolve_header v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_header (g : KGenericParams) (cs : NatScope) : KayoBody kayo_resolve_headerIn kayo_resolve_headerOut Empty (Except String KGenericParams) :=
  KayoBody.finish ((match g with | (KGenericParams.None ) => (pure (Except.ok g)) | (KGenericParams.Some ps) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_param_list ps cs)); KayoBody.err __k_tr_0); pure (KGenericParams.Some __k_ca_1)); pure (Except.ok __k_arg_2))) : KayoBody kayo_resolve_headerIn kayo_resolve_headerOut String (Except String KGenericParams)) Except.error
def kayo_resolve_header_body : kayo_resolve_headerIn → KayoBody kayo_resolve_headerIn kayo_resolve_headerOut Empty kayo_resolve_headerOut
  | .call_resolve_header g cs => do let v ← __kayo_body_resolve_header g cs; pure (.ret_resolve_header v)
def kayo_resolve_header_step (r : kayo_resolve_headerIn → Outcome kayo_resolve_headerOut) (s : kayo_resolve_headerIn) := (kayo_resolve_header_body s).run r
theorem kayo_resolve_header_fuel_mono : FuelMono (runFuel kayo_resolve_header_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_header_body)
def __kayo_fn_resolve_header_fuel (fuel : Nat) (g : KGenericParams) (cs : NatScope) : Outcome (Except String KGenericParams) := do
  match ← runFuel kayo_resolve_header_step fuel (.call_resolve_header g cs) with
  | .ret_resolve_header v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_header := @__kayo_fn_resolve_header_fuel
def __kayo_fn_resolve_header (g : KGenericParams) (cs : NatScope) : Outcome (Except String KGenericParams) := __kayo_fn_resolve_header_fuel defaultFuel g cs
end
@[expose] section
inductive kayo_resolve_variantsIn where
  | call_resolve_variants (vs : (List KVariantDecl)) (cs : NatScope)
inductive kayo_resolve_variantsOut where
  | ret_resolve_variants : (Except String (List KVariantDecl)) → kayo_resolve_variantsOut
abbrev __kayo_req_resolve_variants {ε : Type} (vs : (List KVariantDecl)) (cs : NatScope) : KayoBody kayo_resolve_variantsIn kayo_resolve_variantsOut ε (Except String (List KVariantDecl)) :=
  KayoBody.bind (KayoBody.request (.call_resolve_variants vs cs)) fun
    | .ret_resolve_variants v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_variants (vs : (List KVariantDecl)) (cs : NatScope) : KayoBody kayo_resolve_variantsIn kayo_resolve_variantsOut Empty (Except String (List KVariantDecl)) :=
  KayoBody.finish ((match vs with | [] => (pure (Except.ok ([] : List KVariantDecl))) | (v :: rest) => (do let __k_lv_8 ← (match v with | (KVariantDecl.Tuple n ts) => (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_type_args ts ([] : List KGenericParam) cs)); KayoBody.err __k_tr_0); pure (KVariantDecl.Tuple n __k_ca_1)) | (KVariantDecl.TermTuple n ts) => (do let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_resolve_type_args ts ([] : List KGenericParam) cs)); KayoBody.err __k_tr_2); pure (KVariantDecl.TermTuple n __k_ca_3)) | (KVariantDecl.Struct n fs) => (do let __k_ca_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_resolve_fields fs cs)); KayoBody.err __k_tr_4); pure (KVariantDecl.Struct n __k_ca_5)) | (KVariantDecl.TermStruct n fs) => (do let __k_ca_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_resolve_fields fs cs)); KayoBody.err __k_tr_6); pure (KVariantDecl.TermStruct n __k_ca_7)) | (KVariantDecl.Unit _) | (KVariantDecl.TermUnit _) => (pure v)); (let v2 := __k_lv_8; (do let __k_arg_11 ← (do let __k_b_10 ← (do let __k_tr_9 ← ((__kayo_req_resolve_variants rest cs)); KayoBody.err __k_tr_9); pure ([v2] ++ __k_b_10)); pure (Except.ok __k_arg_11))))) : KayoBody kayo_resolve_variantsIn kayo_resolve_variantsOut String (Except String (List KVariantDecl))) Except.error
def kayo_resolve_variants_body : kayo_resolve_variantsIn → KayoBody kayo_resolve_variantsIn kayo_resolve_variantsOut Empty kayo_resolve_variantsOut
  | .call_resolve_variants vs cs => do let v ← __kayo_body_resolve_variants vs cs; pure (.ret_resolve_variants v)
def kayo_resolve_variants_step (r : kayo_resolve_variantsIn → Outcome kayo_resolve_variantsOut) (s : kayo_resolve_variantsIn) := (kayo_resolve_variants_body s).run r
theorem kayo_resolve_variants_fuel_mono : FuelMono (runFuel kayo_resolve_variants_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_variants_body)
def __kayo_fn_resolve_variants_fuel (fuel : Nat) (vs : (List KVariantDecl)) (cs : NatScope) : Outcome (Except String (List KVariantDecl)) := do
  match ← runFuel kayo_resolve_variants_step fuel (.call_resolve_variants vs cs) with
  | .ret_resolve_variants v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_variants := @__kayo_fn_resolve_variants_fuel
def __kayo_fn_resolve_variants (vs : (List KVariantDecl)) (cs : NatScope) : Outcome (Except String (List KVariantDecl)) := __kayo_fn_resolve_variants_fuel defaultFuel vs cs
end
@[expose] section
inductive kayo_resolve_machine_typesIn where
  | call_resolve_machine_types (mitems : (List KMachineItem)) (cs : NatScope)
inductive kayo_resolve_machine_typesOut where
  | ret_resolve_machine_types : (Except String (List KMachineItem)) → kayo_resolve_machine_typesOut
abbrev __kayo_req_resolve_machine_types {ε : Type} (mitems : (List KMachineItem)) (cs : NatScope) : KayoBody kayo_resolve_machine_typesIn kayo_resolve_machine_typesOut ε (Except String (List KMachineItem)) :=
  KayoBody.bind (KayoBody.request (.call_resolve_machine_types mitems cs)) fun
    | .ret_resolve_machine_types v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_machine_types (mitems : (List KMachineItem)) (cs : NatScope) : KayoBody kayo_resolve_machine_typesIn kayo_resolve_machine_typesOut Empty (Except String (List KMachineItem)) :=
  KayoBody.finish ((match mitems with | [] => (pure (Except.ok ([] : List KMachineItem))) | (mi :: rest) => (do let __k_lv_18 ← (match mi with | (KMachineItem.Tapes ts) => (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_tapes ts cs)); KayoBody.err __k_tr_0); pure (KMachineItem.Tapes __k_ca_1)) | (KMachineItem.States vs) => (do let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_resolve_variants vs cs)); KayoBody.err __k_tr_2); pure (KMachineItem.States __k_ca_3)) | (KMachineItem.Rule (KRuleDecl.Rule n ops oret body wh)) => (do let __k_lv_7 ← (match ops with | (Option.some (KOptRuleParams.Params xs)) => (do let __k_arg_6 ← (do let __k_ca_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_resolve_params xs cs)); KayoBody.err __k_tr_4); pure (KOptRuleParams.Params __k_ca_5)); pure (Option.some __k_arg_6)) | Option.none => (pure Option.none)); (let ps := __k_lv_7; (do let __k_ca_10 ← (do let __k_ca_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_resolve_opt_type oret cs)); KayoBody.err __k_tr_8); pure (KRuleDecl.Rule n ps __k_ca_9 body wh)); pure (KMachineItem.Rule __k_ca_10)))) | (KMachineItem.Rule (KRuleDecl.Pure n ops oret expr)) => (do let __k_lv_14 ← (match ops with | (Option.some (KOptRuleParams.Params xs)) => (do let __k_arg_13 ← (do let __k_ca_12 ← (do let __k_tr_11 ← (KayoBody.lift (__kayo_fn_resolve_params xs cs)); KayoBody.err __k_tr_11); pure (KOptRuleParams.Params __k_ca_12)); pure (Option.some __k_arg_13)) | Option.none => (pure Option.none)); (let ps := __k_lv_14; (do let __k_ca_17 ← (do let __k_ca_16 ← (do let __k_tr_15 ← (KayoBody.lift (__kayo_fn_resolve_opt_type oret cs)); KayoBody.err __k_tr_15); pure (KRuleDecl.Pure n ps __k_ca_16 expr)); pure (KMachineItem.Rule __k_ca_17))))); (let mi2 := __k_lv_18; (do let __k_arg_21 ← (do let __k_b_20 ← (do let __k_tr_19 ← ((__kayo_req_resolve_machine_types rest cs)); KayoBody.err __k_tr_19); pure ([mi2] ++ __k_b_20)); pure (Except.ok __k_arg_21))))) : KayoBody kayo_resolve_machine_typesIn kayo_resolve_machine_typesOut String (Except String (List KMachineItem))) Except.error
def kayo_resolve_machine_types_body : kayo_resolve_machine_typesIn → KayoBody kayo_resolve_machine_typesIn kayo_resolve_machine_typesOut Empty kayo_resolve_machine_typesOut
  | .call_resolve_machine_types mitems cs => do let v ← __kayo_body_resolve_machine_types mitems cs; pure (.ret_resolve_machine_types v)
def kayo_resolve_machine_types_step (r : kayo_resolve_machine_typesIn → Outcome kayo_resolve_machine_typesOut) (s : kayo_resolve_machine_typesIn) := (kayo_resolve_machine_types_body s).run r
theorem kayo_resolve_machine_types_fuel_mono : FuelMono (runFuel kayo_resolve_machine_types_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_machine_types_body)
def __kayo_fn_resolve_machine_types_fuel (fuel : Nat) (mitems : (List KMachineItem)) (cs : NatScope) : Outcome (Except String (List KMachineItem)) := do
  match ← runFuel kayo_resolve_machine_types_step fuel (.call_resolve_machine_types mitems cs) with
  | .ret_resolve_machine_types v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_machine_types := @__kayo_fn_resolve_machine_types_fuel
def __kayo_fn_resolve_machine_types (mitems : (List KMachineItem)) (cs : NatScope) : Outcome (Except String (List KMachineItem)) := __kayo_fn_resolve_machine_types_fuel defaultFuel mitems cs
end
@[expose] section
inductive kayo_resolve_token_typesIn where
  | call_resolve_token_types (ds : (List KGrammarItemDecl)) (cs : NatScope)
inductive kayo_resolve_token_typesOut where
  | ret_resolve_token_types : (Except String (List KGrammarItemDecl)) → kayo_resolve_token_typesOut
abbrev __kayo_req_resolve_token_types {ε : Type} (ds : (List KGrammarItemDecl)) (cs : NatScope) : KayoBody kayo_resolve_token_typesIn kayo_resolve_token_typesOut ε (Except String (List KGrammarItemDecl)) :=
  KayoBody.bind (KayoBody.request (.call_resolve_token_types ds cs)) fun
    | .ret_resolve_token_types v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_token_types (ds : (List KGrammarItemDecl)) (cs : NatScope) : KayoBody kayo_resolve_token_typesIn kayo_resolve_token_typesOut Empty (Except String (List KGrammarItemDecl)) :=
  KayoBody.finish ((match ds with | [] => (pure (Except.ok ([] : List KGrammarItemDecl))) | (d :: rest) => (do let __k_lv_5 ← (match d with | (KGrammarItemDecl.InlineToken attrs n ty re) => (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolve_opt_type ty cs)); KayoBody.err __k_tr_0); pure (KGrammarItemDecl.InlineToken attrs n __k_ca_1 re)) | (KGrammarItemDecl.IdentRule n (KGrammarIdentTail.ParamNonTermBlock ps ty sub)) => (do let __k_ca_4 ← (do let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_resolve_params ps (__kayo_fn_shown_as cs Option.none))); KayoBody.err __k_tr_2); pure (KGrammarIdentTail.ParamNonTermBlock __k_ca_3 ty sub)); pure (KGrammarItemDecl.IdentRule n __k_ca_4)) | _ => (pure d)); (let d2 := __k_lv_5; (do let __k_arg_8 ← (do let __k_b_7 ← (do let __k_tr_6 ← ((__kayo_req_resolve_token_types rest cs)); KayoBody.err __k_tr_6); pure ([d2] ++ __k_b_7)); pure (Except.ok __k_arg_8))))) : KayoBody kayo_resolve_token_typesIn kayo_resolve_token_typesOut String (Except String (List KGrammarItemDecl))) Except.error
def kayo_resolve_token_types_body : kayo_resolve_token_typesIn → KayoBody kayo_resolve_token_typesIn kayo_resolve_token_typesOut Empty kayo_resolve_token_typesOut
  | .call_resolve_token_types ds cs => do let v ← __kayo_body_resolve_token_types ds cs; pure (.ret_resolve_token_types v)
def kayo_resolve_token_types_step (r : kayo_resolve_token_typesIn → Outcome kayo_resolve_token_typesOut) (s : kayo_resolve_token_typesIn) := (kayo_resolve_token_types_body s).run r
theorem kayo_resolve_token_types_fuel_mono : FuelMono (runFuel kayo_resolve_token_types_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_token_types_body)
def __kayo_fn_resolve_token_types_fuel (fuel : Nat) (ds : (List KGrammarItemDecl)) (cs : NatScope) : Outcome (Except String (List KGrammarItemDecl)) := do
  match ← runFuel kayo_resolve_token_types_step fuel (.call_resolve_token_types ds cs) with
  | .ret_resolve_token_types v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_token_types := @__kayo_fn_resolve_token_types_fuel
def __kayo_fn_resolve_token_types (ds : (List KGrammarItemDecl)) (cs : NatScope) : Outcome (Except String (List KGrammarItemDecl)) := __kayo_fn_resolve_token_types_fuel defaultFuel ds cs
end
@[expose] section
inductive kayo_resolve_item_typesIn where
  | call_resolve_item_types (it : KTopItem) (cs : NatScope)
inductive kayo_resolve_item_typesOut where
  | ret_resolve_item_types : (Except String KTopItem) → kayo_resolve_item_typesOut
abbrev __kayo_req_resolve_item_types {ε : Type} (it : KTopItem) (cs : NatScope) : KayoBody kayo_resolve_item_typesIn kayo_resolve_item_typesOut ε (Except String KTopItem) :=
  KayoBody.bind (KayoBody.request (.call_resolve_item_types it cs)) fun
    | .ret_resolve_item_types v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_item_types (it : KTopItem) (cs : NatScope) : KayoBody kayo_resolve_item_typesIn kayo_resolve_item_typesOut Empty (Except String KTopItem) :=
  KayoBody.finish ((match it with | (KTopItem.Pub inner) => (do let __k_arg_4 ← (do let __k_ca_3 ← (do let __k_tr_0 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (match inner with | (KTopItem.TapesGroup _ _) | (KTopItem.TokensGroup _ _) => (pure Option.none) | _ => (pure (Option.some "private-in-public"))); pure (__kayo_fn_shown_as cs __k_arg_1)); (__kayo_req_resolve_item_types inner __k_arg_2)); KayoBody.err __k_tr_0); pure (KTopItem.Pub __k_ca_3)); pure (Except.ok __k_arg_4)) | (KTopItem.Const n t e) => (do let __k_arg_7 ← (do let __k_ca_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_resolve_type t cs)); KayoBody.err __k_tr_5); pure (KTopItem.Const n __k_ca_6 e)); pure (Except.ok __k_arg_7)) | (KTopItem.Struct n g fs) => (do let __k_arg_12 ← (do let __k_ca_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_resolve_header g cs)); KayoBody.err __k_tr_8); let __k_ca_11 ← (do let __k_tr_10 ← (KayoBody.lift (__kayo_fn_resolve_fields fs cs)); KayoBody.err __k_tr_10); pure (KTopItem.Struct n __k_ca_9 __k_ca_11)); pure (Except.ok __k_arg_12)) | (KTopItem.LinearStruct n g fs) => (do let __k_arg_17 ← (do let __k_ca_14 ← (do let __k_tr_13 ← (KayoBody.lift (__kayo_fn_resolve_header g cs)); KayoBody.err __k_tr_13); let __k_ca_16 ← (do let __k_tr_15 ← (KayoBody.lift (__kayo_fn_resolve_fields fs cs)); KayoBody.err __k_tr_15); pure (KTopItem.LinearStruct n __k_ca_14 __k_ca_16)); pure (Except.ok __k_arg_17)) | (KTopItem.AffineStruct n g fs) => (do let __k_arg_22 ← (do let __k_ca_19 ← (do let __k_tr_18 ← (KayoBody.lift (__kayo_fn_resolve_header g cs)); KayoBody.err __k_tr_18); let __k_ca_21 ← (do let __k_tr_20 ← (KayoBody.lift (__kayo_fn_resolve_fields fs cs)); KayoBody.err __k_tr_20); pure (KTopItem.AffineStruct n __k_ca_19 __k_ca_21)); pure (Except.ok __k_arg_22)) | (KTopItem.Enum n g vs) => (do let __k_arg_27 ← (do let __k_ca_24 ← (do let __k_tr_23 ← (KayoBody.lift (__kayo_fn_resolve_header g cs)); KayoBody.err __k_tr_23); let __k_ca_26 ← (do let __k_tr_25 ← (KayoBody.lift (__kayo_fn_resolve_variants vs cs)); KayoBody.err __k_tr_25); pure (KTopItem.Enum n __k_ca_24 __k_ca_26)); pure (Except.ok __k_arg_27)) | (KTopItem.Fn (KFnDecl.Fn a n g ps rt req b)) => (do let __k_arg_35 ← (do let __k_ca_34 ← (do let __k_ca_29 ← (do let __k_tr_28 ← (KayoBody.lift (__kayo_fn_resolve_header g cs)); KayoBody.err __k_tr_28); let __k_ca_31 ← (do let __k_tr_30 ← (KayoBody.lift (__kayo_fn_resolve_params ps cs)); KayoBody.err __k_tr_30); let __k_ca_33 ← (do let __k_tr_32 ← (KayoBody.lift (__kayo_fn_resolve_type rt cs)); KayoBody.err __k_tr_32); pure (KFnDecl.Fn a n __k_ca_29 __k_ca_31 __k_ca_33 req b)); pure (KTopItem.Fn __k_ca_34)); pure (Except.ok __k_arg_35)) | (KTopItem.Fn (KFnDecl.PartialFn a n g ps rt req b)) => (do let __k_arg_43 ← (do let __k_ca_42 ← (do let __k_ca_37 ← (do let __k_tr_36 ← (KayoBody.lift (__kayo_fn_resolve_header g cs)); KayoBody.err __k_tr_36); let __k_ca_39 ← (do let __k_tr_38 ← (KayoBody.lift (__kayo_fn_resolve_params ps cs)); KayoBody.err __k_tr_38); let __k_ca_41 ← (do let __k_tr_40 ← (KayoBody.lift (__kayo_fn_resolve_type rt cs)); KayoBody.err __k_tr_40); pure (KFnDecl.PartialFn a n __k_ca_37 __k_ca_39 __k_ca_41 req b)); pure (KTopItem.Fn __k_ca_42)); pure (Except.ok __k_arg_43)) | (KTopItem.Fn (KFnDecl.TransparentFn a n g ps rt req b)) => (do let __k_arg_51 ← (do let __k_ca_50 ← (do let __k_ca_45 ← (do let __k_tr_44 ← (KayoBody.lift (__kayo_fn_resolve_header g cs)); KayoBody.err __k_tr_44); let __k_ca_47 ← (do let __k_tr_46 ← (KayoBody.lift (__kayo_fn_resolve_params ps cs)); KayoBody.err __k_tr_46); let __k_ca_49 ← (do let __k_tr_48 ← (KayoBody.lift (__kayo_fn_resolve_type rt cs)); KayoBody.err __k_tr_48); pure (KFnDecl.TransparentFn a n __k_ca_45 __k_ca_47 __k_ca_49 req b)); pure (KTopItem.Fn __k_ca_50)); pure (Except.ok __k_arg_51)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn a n g ps rt req b)) => (do let __k_arg_59 ← (do let __k_ca_58 ← (do let __k_ca_53 ← (do let __k_tr_52 ← (KayoBody.lift (__kayo_fn_resolve_header g cs)); KayoBody.err __k_tr_52); let __k_ca_55 ← (do let __k_tr_54 ← (KayoBody.lift (__kayo_fn_resolve_params ps cs)); KayoBody.err __k_tr_54); let __k_ca_57 ← (do let __k_tr_56 ← (KayoBody.lift (__kayo_fn_resolve_type rt cs)); KayoBody.err __k_tr_56); pure (KFnDecl.TransparentPartialFn a n __k_ca_53 __k_ca_55 __k_ca_57 req b)); pure (KTopItem.Fn __k_ca_58)); pure (Except.ok __k_arg_59)) | (KTopItem.TapesGroup n ts) => (do let __k_arg_62 ← (do let __k_ca_61 ← (do let __k_tr_60 ← (KayoBody.lift (__kayo_fn_resolve_tapes ts cs)); KayoBody.err __k_tr_60); pure (KTopItem.TapesGroup n __k_ca_61)); pure (Except.ok __k_arg_62)) | (KTopItem.Machine (KMachineDecl.Machine a n h e mitems)) => (do let __k_arg_68 ← (do let __k_ca_67 ← (do let __k_ca_64 ← (do let __k_tr_63 ← (KayoBody.lift (__kayo_fn_resolve_opt_type e cs)); KayoBody.err __k_tr_63); let __k_ca_66 ← (do let __k_tr_65 ← (KayoBody.lift (__kayo_fn_resolve_machine_types mitems cs)); KayoBody.err __k_tr_65); pure (KMachineDecl.Machine a n h __k_ca_64 __k_ca_66)); pure (KTopItem.Machine __k_ca_67)); pure (Except.ok __k_arg_68)) | (KTopItem.Machine (KMachineDecl.Typed a n sig h e mitems)) => (do let __k_lv_91 ← (match sig with | (KMachineSig.Generic ps) => (do let __k_ca_70 ← (do let __k_tr_69 ← (KayoBody.lift (__kayo_fn_resolve_param_list ps cs)); KayoBody.err __k_tr_69); pure (KMachineSig.Generic __k_ca_70)) | (KMachineSig.GenericAbi ps ts) => (do let __k_ca_72 ← (do let __k_tr_71 ← (KayoBody.lift (__kayo_fn_resolve_param_list ps cs)); KayoBody.err __k_tr_71); let __k_ca_81 ← (do let __k_tr_73 ← (do let __k_fl_74 ← (pure ts); let __k_fi_75 ← (pure (Except.ok ([] : List KType))); __k_fl_74.foldlM (fun acc t => (do let __k_arg_80 ← (do let __k_l_77 ← (do let __k_tr_76 ← (pure acc); KayoBody.err __k_tr_76); let __k_e_79 ← (do let __k_tr_78 ← (KayoBody.lift (__kayo_fn_resolve_head t cs)); KayoBody.err __k_tr_78); pure (__k_l_77 ++ [__k_e_79])); pure (Except.ok __k_arg_80))) __k_fi_75); KayoBody.err __k_tr_73); pure (KMachineSig.GenericAbi __k_ca_72 __k_ca_81)) | (KMachineSig.Abi ts) => (do let __k_ca_90 ← (do let __k_tr_82 ← (do let __k_fl_83 ← (pure ts); let __k_fi_84 ← (pure (Except.ok ([] : List KType))); __k_fl_83.foldlM (fun acc t => (do let __k_arg_89 ← (do let __k_l_86 ← (do let __k_tr_85 ← (pure acc); KayoBody.err __k_tr_85); let __k_e_88 ← (do let __k_tr_87 ← (KayoBody.lift (__kayo_fn_resolve_head t cs)); KayoBody.err __k_tr_87); pure (__k_l_86 ++ [__k_e_88])); pure (Except.ok __k_arg_89))) __k_fi_84); KayoBody.err __k_tr_82); pure (KMachineSig.Abi __k_ca_90))); (let sig2 := __k_lv_91; (do let __k_arg_97 ← (do let __k_ca_96 ← (do let __k_ca_93 ← (do let __k_tr_92 ← (KayoBody.lift (__kayo_fn_resolve_opt_type e cs)); KayoBody.err __k_tr_92); let __k_ca_95 ← (do let __k_tr_94 ← (KayoBody.lift (__kayo_fn_resolve_machine_types mitems cs)); KayoBody.err __k_tr_94); pure (KMachineDecl.Typed a n sig2 h __k_ca_93 __k_ca_95)); pure (KTopItem.Machine __k_ca_96)); pure (Except.ok __k_arg_97)))) | (KTopItem.Effect n g hs) => (do let __k_arg_112 ← (do let __k_ca_99 ← (do let __k_tr_98 ← (KayoBody.lift (__kayo_fn_resolve_header g cs)); KayoBody.err __k_tr_98); let __k_ca_111 ← (do let __k_tr_100 ← (do let __k_fl_101 ← (pure hs); let __k_fi_102 ← (pure (Except.ok ([] : List KHookItem))); __k_fl_101.foldlM (fun acc h => (do let __k_arg_110 ← (do let __k_l_104 ← (do let __k_tr_103 ← (pure acc); KayoBody.err __k_tr_103); let __k_e_109 ← (match h with | (KHookItem.FnSig a op ps rt) => (do let __k_ca_106 ← (do let __k_tr_105 ← (KayoBody.lift (__kayo_fn_resolve_params ps cs)); KayoBody.err __k_tr_105); let __k_ca_108 ← (do let __k_tr_107 ← (KayoBody.lift (__kayo_fn_resolve_type rt cs)); KayoBody.err __k_tr_107); pure (KHookItem.FnSig a op __k_ca_106 __k_ca_108)) | (KHookItem.Law _) => (pure h)); pure (__k_l_104 ++ [__k_e_109])); pure (Except.ok __k_arg_110))) __k_fi_102); KayoBody.err __k_tr_100); pure (KTopItem.Effect n __k_ca_99 __k_ca_111)); pure (Except.ok __k_arg_112)) | (KTopItem.Mapping n x y arms) => (do let __k_arg_117 ← (do let __k_ca_114 ← (do let __k_tr_113 ← (KayoBody.lift (__kayo_fn_resolve_type x cs)); KayoBody.err __k_tr_113); let __k_ca_116 ← (do let __k_tr_115 ← (KayoBody.lift (__kayo_fn_resolve_type y cs)); KayoBody.err __k_tr_115); pure (KTopItem.Mapping n __k_ca_114 __k_ca_116 arms)); pure (Except.ok __k_arg_117)) | (KTopItem.TokensGroup n ts) => (do let __k_arg_128 ← (do let __k_ca_127 ← (do let __k_tr_118 ← (do let __k_fl_119 ← (pure ts); let __k_fi_120 ← (pure (Except.ok ([] : List KTokenDecl))); __k_fl_119.foldlM (fun acc t => (do let __k_arg_126 ← (do let __k_l_122 ← (do let __k_tr_121 ← (pure acc); KayoBody.err __k_tr_121); let __k_e_125 ← (match t with | (KTokenDecl.Token a tok ty re) => (do let __k_ca_124 ← (do let __k_tr_123 ← (KayoBody.lift (__kayo_fn_resolve_opt_type ty cs)); KayoBody.err __k_tr_123); pure (KTokenDecl.Token a tok __k_ca_124 re)) | (KTokenDecl.Spread _) => (pure t)); pure (__k_l_122 ++ [__k_e_125])); pure (Except.ok __k_arg_126))) __k_fi_120); KayoBody.err __k_tr_118); pure (KTopItem.TokensGroup n __k_ca_127)); pure (Except.ok __k_arg_128)) | (KTopItem.Grammar n s t ds) => (do let __k_arg_131 ← (do let __k_ca_130 ← (do let __k_tr_129 ← (KayoBody.lift (__kayo_fn_resolve_token_types ds cs)); KayoBody.err __k_tr_129); pure (KTopItem.Grammar n s t __k_ca_130)); pure (Except.ok __k_arg_131)) | (KTopItem.Query n ps rt b) => (do let __k_arg_136 ← (do let __k_ca_133 ← (do let __k_tr_132 ← (KayoBody.lift (__kayo_fn_resolve_params ps cs)); KayoBody.err __k_tr_132); let __k_ca_135 ← (do let __k_tr_134 ← (KayoBody.lift (__kayo_fn_resolve_type rt cs)); KayoBody.err __k_tr_134); pure (KTopItem.Query n __k_ca_133 __k_ca_135 b)); pure (Except.ok __k_arg_136)) | (KTopItem.Abi n g its) => (do let __k_arg_155 ← (do let __k_ca_138 ← (do let __k_tr_137 ← (KayoBody.lift (__kayo_fn_resolve_header g cs)); KayoBody.err __k_tr_137); let __k_ca_154 ← (do let __k_tr_139 ← (do let __k_fl_140 ← (pure its); let __k_fi_141 ← (pure (Except.ok ([] : List KAbiItem))); __k_fl_140.foldlM (fun acc ai => (do let __k_arg_153 ← (do let __k_l_143 ← (do let __k_tr_142 ← (pure acc); KayoBody.err __k_tr_142); let __k_e_152 ← (match ai with | (KAbiItem.FnSig f ps rt) => (do let __k_ca_145 ← (do let __k_tr_144 ← (KayoBody.lift (__kayo_fn_resolve_params ps cs)); KayoBody.err __k_tr_144); let __k_ca_147 ← (do let __k_tr_146 ← (KayoBody.lift (__kayo_fn_resolve_type rt cs)); KayoBody.err __k_tr_146); pure (KAbiItem.FnSig f __k_ca_145 __k_ca_147)) | (KAbiItem.RuleSig r ps rt) => (do let __k_ca_149 ← (do let __k_tr_148 ← (KayoBody.lift (__kayo_fn_resolve_params ps cs)); KayoBody.err __k_tr_148); let __k_ca_151 ← (do let __k_tr_150 ← (KayoBody.lift (__kayo_fn_resolve_opt_type rt cs)); KayoBody.err __k_tr_150); pure (KAbiItem.RuleSig r __k_ca_149 __k_ca_151)) | (KAbiItem.Law _) => (pure ai)); pure (__k_l_143 ++ [__k_e_152])); pure (Except.ok __k_arg_153))) __k_fi_141); KayoBody.err __k_tr_139); pure (KTopItem.Abi n __k_ca_138 __k_ca_154)); pure (Except.ok __k_arg_155)) | (KTopItem.Refinement n g imp spec fs us) => (do let __k_arg_162 ← (do let __k_ca_157 ← (do let __k_tr_156 ← (KayoBody.lift (__kayo_fn_resolve_header g cs)); KayoBody.err __k_tr_156); let __k_ca_159 ← (do let __k_tr_158 ← (KayoBody.lift (__kayo_fn_resolve_head imp cs)); KayoBody.err __k_tr_158); let __k_ca_161 ← (do let __k_tr_160 ← (KayoBody.lift (__kayo_fn_resolve_head spec cs)); KayoBody.err __k_tr_160); pure (KTopItem.Refinement n __k_ca_157 __k_ca_159 __k_ca_161 fs us)); pure (Except.ok __k_arg_162)) | (KTopItem.Relation a n ps) => (do let __k_arg_165 ← (do let __k_ca_164 ← (do let __k_tr_163 ← (KayoBody.lift (__kayo_fn_resolve_params ps cs)); KayoBody.err __k_tr_163); pure (KTopItem.Relation a n __k_ca_164)); pure (Except.ok __k_arg_165)) | (KTopItem.Import _ _) | (KTopItem.ImportPkg _ _ _) | (KTopItem.UseLawGroup _ _) | (KTopItem.Law _) | (KTopItem.LawGroup _ _ _) => (pure (Except.ok it))) : KayoBody kayo_resolve_item_typesIn kayo_resolve_item_typesOut String (Except String KTopItem)) Except.error
def kayo_resolve_item_types_body : kayo_resolve_item_typesIn → KayoBody kayo_resolve_item_typesIn kayo_resolve_item_typesOut Empty kayo_resolve_item_typesOut
  | .call_resolve_item_types it cs => do let v ← __kayo_body_resolve_item_types it cs; pure (.ret_resolve_item_types v)
def kayo_resolve_item_types_step (r : kayo_resolve_item_typesIn → Outcome kayo_resolve_item_typesOut) (s : kayo_resolve_item_typesIn) := (kayo_resolve_item_types_body s).run r
theorem kayo_resolve_item_types_fuel_mono : FuelMono (runFuel kayo_resolve_item_types_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_item_types_body)
def __kayo_fn_resolve_item_types_fuel (fuel : Nat) (it : KTopItem) (cs : NatScope) : Outcome (Except String KTopItem) := do
  match ← runFuel kayo_resolve_item_types_step fuel (.call_resolve_item_types it cs) with
  | .ret_resolve_item_types v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_item_types := @__kayo_fn_resolve_item_types_fuel
def __kayo_fn_resolve_item_types (it : KTopItem) (cs : NatScope) : Outcome (Except String KTopItem) := __kayo_fn_resolve_item_types_fuel defaultFuel it cs
end
@[expose] section
inductive kayo_desugar_top_items_pipesIn where
  | call_desugar_top_items_pipes (items : (List KTopItem)) (cs : NatScope)
inductive kayo_desugar_top_items_pipesOut where
  | ret_desugar_top_items_pipes : (Except String (List KTopItem)) → kayo_desugar_top_items_pipesOut
abbrev __kayo_req_desugar_top_items_pipes {ε : Type} (items : (List KTopItem)) (cs : NatScope) : KayoBody kayo_desugar_top_items_pipesIn kayo_desugar_top_items_pipesOut ε (Except String (List KTopItem)) :=
  KayoBody.bind (KayoBody.request (.call_desugar_top_items_pipes items cs)) fun
    | .ret_desugar_top_items_pipes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_desugar_top_items_pipes (items : (List KTopItem)) (cs : NatScope) : KayoBody kayo_desugar_top_items_pipesIn kayo_desugar_top_items_pipesOut Empty (Except String (List KTopItem)) :=
  KayoBody.finish ((match items with | [] => (pure (Except.ok ([] : List KTopItem))) | (it :: rest) => (do let __k_lv_2 ← (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_top_item_generics it)); KayoLift.kLift (__kayo_fn_v2_param_names __k_arg_0)); pure (__kayo_fn_hide_consts cs __k_arg_1)); (let own := __k_lv_2; (do let __k_lv_6 ← (do let __k_tr_3 ← (do let __k_arg_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_resolve_item_types it own)); KayoBody.err __k_tr_4); KayoBody.lift (__kayo_fn_desugar_top_item_pipes __k_arg_5 own)); KayoBody.err __k_tr_3); (let it2 := __k_lv_6; (do let __k_lv_9 ← (do let __k_tr_7 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_note_tapes_group cs it)); (__kayo_req_desugar_top_items_pipes rest __k_arg_8)); KayoBody.err __k_tr_7); (let r2 := __k_lv_9; (pure (Except.ok ([it2] ++ r2)))))))))) : KayoBody kayo_desugar_top_items_pipesIn kayo_desugar_top_items_pipesOut String (Except String (List KTopItem))) Except.error
def kayo_desugar_top_items_pipes_body : kayo_desugar_top_items_pipesIn → KayoBody kayo_desugar_top_items_pipesIn kayo_desugar_top_items_pipesOut Empty kayo_desugar_top_items_pipesOut
  | .call_desugar_top_items_pipes items cs => do let v ← __kayo_body_desugar_top_items_pipes items cs; pure (.ret_desugar_top_items_pipes v)
def kayo_desugar_top_items_pipes_step (r : kayo_desugar_top_items_pipesIn → Outcome kayo_desugar_top_items_pipesOut) (s : kayo_desugar_top_items_pipesIn) := (kayo_desugar_top_items_pipes_body s).run r
theorem kayo_desugar_top_items_pipes_fuel_mono : FuelMono (runFuel kayo_desugar_top_items_pipes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_desugar_top_items_pipes_body)
def __kayo_fn_desugar_top_items_pipes_fuel (fuel : Nat) (items : (List KTopItem)) (cs : NatScope) : Outcome (Except String (List KTopItem)) := do
  match ← runFuel kayo_desugar_top_items_pipes_step fuel (.call_desugar_top_items_pipes items cs) with
  | .ret_desugar_top_items_pipes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_desugar_top_items_pipes := @__kayo_fn_desugar_top_items_pipes_fuel
def __kayo_fn_desugar_top_items_pipes (items : (List KTopItem)) (cs : NatScope) : Outcome (Except String (List KTopItem)) := __kayo_fn_desugar_top_items_pipes_fuel defaultFuel items cs
end
def __kayo_fn_desugar_program_pipes (prog : KProgram) (cs : NatScope) : Outcome (Except String KProgram) :=
  (KayoBody.finish ((match prog with | (KProgram.Program items tests) => (do let __k_arg_4 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_top_items_pipes items cs)); KayoBody.err __k_tr_0); let __k_ca_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_desugar_tests_pipes tests cs)); KayoBody.err __k_tr_2); pure (KProgram.Program __k_ca_1 __k_ca_3)); pure (Except.ok __k_arg_4))) : KayoBody Unit Unit String (Except String KProgram)) Except.error : KayoBody Unit Unit Empty (Except String KProgram)).run (fun _ => .timeout)
def __kayo_fn_fresh_param_name_loop (cand : String) (target : String) (seen : (KayoSet String)) (fuel : Int) : KayoRes String :=
  (do let __raw ← (pure fuel); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (do let __k_if_0 ← (if (decide (fuel <= (0 : Int))) then pure true else (if (cand != target) then (pure (!(KayoSet.contains seen cand))) else pure false)); if __k_if_0 then (pure cand) else (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); (if __lt : 0 ≤ KayoMeasure.kMeasure __k_arg_1 ∧ KayoMeasure.kMeasure __k_arg_1 < KayoMeasure.kMeasure fuel then KayoLift.kLift (__kayo_fn_fresh_param_name_loop (KayoConcat.kConcat cand "_") target seen __k_arg_1) else KayoLift.kRefuse (if KayoMeasure.kMeasure __k_arg_1 < 0 then "decreases-negative" else "decreases-not-decreasing")))))
termination_by (KayoMeasure.kMeasure fuel).toNat
decreasing_by all_goals first | omega | simp [KayoMeasure.kMeasure]
def __kayo_fn_fresh_param_name (base : String) (target : String) (seen : (KayoSet String)) : KayoRes String :=
  (do let __k_if_0 ← (if (base != target) then (pure (!(KayoSet.contains seen base))) else pure false); if __k_if_0 then (pure base) else (KayoLift.kLift (__kayo_fn_fresh_param_name_loop (KayoConcat.kConcat base "_") target seen (32 : Int))))
def __kayo_fn_dedup_delegate_params (raw : (List KParam)) (target : String) (idx : Int) (seen : (KayoSet String)) (acc : (List KParam)) : KayoRes (List KParam) :=
  (match raw with | [] => (pure acc) | ((KParam.Param orig ty) :: rest) => (do let __k_lv_3 ← (do let __k_if_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (orig != "") then (pure (orig != "_")) else pure false); if __k_sc_0 then (pure (orig != target)) else pure false); if __k_sc_1 then (pure (!(KayoSet.contains seen orig))) else pure false); if __k_if_2 then (pure orig) else (KayoLift.kLift (__kayo_fn_fresh_param_name (KayoConcat.kConcat "__p" (toString (idx : Int))) target seen))); (let pname := __k_lv_3; (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : Int))); KayoLift.kLift (__kayo_fn_dedup_delegate_params rest target __k_arg_4 (KayoSet.insert seen pname) (acc ++ [(KParam.Param pname ty)]))))))
@[expose] section
inductive kayo_v2_bindIn where
  | call_v2_bind (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType))
inductive kayo_v2_bindOut where
  | ret_v2_bind : (KayoMap String KType) → kayo_v2_bindOut
abbrev __kayo_req_v2_bind {ε : Type} (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) : KayoBody kayo_v2_bindIn kayo_v2_bindOut ε (KayoMap String KType) :=
  KayoBody.bind (KayoBody.request (.call_v2_bind names args acc)) fun
    | .ret_v2_bind v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_bind (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) : KayoBody kayo_v2_bindIn kayo_v2_bindOut Empty (KayoMap String KType) :=
  (let __k_scrut_0 := (names, args); (match __k_scrut_0 with | ((n :: nr), (a :: ar)) => ((__kayo_req_v2_bind nr ar (KayoMap.insert acc n a))) | _ => (pure acc)))
def kayo_v2_bind_body : kayo_v2_bindIn → KayoBody kayo_v2_bindIn kayo_v2_bindOut Empty kayo_v2_bindOut
  | .call_v2_bind names args acc => do let v ← __kayo_body_v2_bind names args acc; pure (.ret_v2_bind v)
def kayo_v2_bind_step (r : kayo_v2_bindIn → Outcome kayo_v2_bindOut) (s : kayo_v2_bindIn) := (kayo_v2_bind_body s).run r
theorem kayo_v2_bind_fuel_mono : FuelMono (runFuel kayo_v2_bind_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_bind_body)
def __kayo_fn_v2_bind_fuel (fuel : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) : Outcome (KayoMap String KType) := do
  match ← runFuel kayo_v2_bind_step fuel (.call_v2_bind names args acc) with
  | .ret_v2_bind v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_bind := @__kayo_fn_v2_bind_fuel
def __kayo_fn_v2_bind (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) : Outcome (KayoMap String KType) := __kayo_fn_v2_bind_fuel defaultFuel names args acc
end
def __kayo_fn_pure_iface_sig (m_ifaces : (List KType)) (rname : String) (ifaces : (KayoMap String ((List String) × (KayoMap String ((List KParam) × KType))))) : Outcome (Except String (Option ((List KParam) × KType))) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure m_ifaces); let __k_fi_1 ← (pure (Except.ok Option.none)); __k_fl_0.foldlM (fun prev iface_ty => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (let found := __k_lv_3; (let __k_scrut_4 := (__kayo_fn_v2_type_head iface_ty); (match __k_scrut_4 with | Option.none => (pure (Except.ok found)) | (Option.some (iname, iargs)) => (let __k_scrut_5 := (KayoMap.get ifaces iname); (match __k_scrut_5 with | Option.none => (pure (Except.ok found)) | (Option.some (gparams, members)) => (if ((UInt64.ofNat (gparams).length) != (UInt64.ofNat (iargs).length)) then (pure (Except.ok found)) else (let __k_scrut_6 := (KayoMap.get members rname); (match __k_scrut_6 with | Option.none => (pure (Except.ok found)) | (Option.some (mparams, mret)) => (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_v2_bind gparams iargs (KayoMap.empty : KayoMap String KType))); (let m := __k_lv_7; (do let __k_lv_14 ← (do let __k_fl_8 ← (pure mparams); let __k_fi_9 ← (pure ([] : List KParam)); __k_fl_8.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_13 ← (match p with | (KParam.Param pn pt) => (do let __k_ca_12 ← (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_v2_subst pt m)); KayoBody.lift (__kayo_fn_v2_normal_type __k_arg_11)); pure (KParam.Param pn __k_ca_12))); pure (__fold_acc_0 ++ [__k_e_13])))) __k_fi_9); (let sub_ps := __k_lv_14; (do let __k_lv_16 ← (do let __k_arg_15 ← (KayoBody.lift (__kayo_fn_v2_subst mret m)); KayoBody.lift (__kayo_fn_v2_normal_type __k_arg_15)); (let sub_ret := __k_lv_16; (match found with | Option.none => (pure (Except.ok (Option.some (sub_ps, sub_ret)))) | (Option.some (prev_ps, prev_ret)) => (do let __k_if_17 ← (if ((__kayo_fn_all_params prev_ps) == (__kayo_fn_all_params sub_ps)) then (pure (prev_ret == sub_ret)) else pure false); if __k_if_17 then (pure (Except.ok (Option.some (prev_ps, prev_ret)))) else (pure (Except.error "iface-member-collision")))))))))))))))))))) __k_fi_1) : KayoBody Unit Unit String (Except String (Option ((List KParam) × KType)))) Except.error : KayoBody Unit Unit Empty (Except String (Option ((List KParam) × KType)))).run (fun _ => .timeout)
def __kayo_fn_desugar_pure_rule_decl (rd : KRuleDecl) (m_ifaces : (List KType)) (ifaces : (KayoMap String ((List String) × (KayoMap String ((List KParam) × KType))))) (fns : (KayoMap String ((List KParam) × KType))) : Outcome (Except String KRuleDecl) :=
  (KayoBody.finish ((match rd with | (KRuleDecl.Rule _ _ _ _ _) => (pure (Except.ok rd)) | (KRuleDecl.Pure rname Option.none Option.none (KExpr.Var target)) => (do let __k_lv_2 ← (do let __k_scrut_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_pure_iface_sig m_ifaces rname ifaces)); KayoBody.err __k_tr_0); (match __k_scrut_1 with | (Option.some sig) => (pure sig) | Option.none => (pure (KayoMap.getOr fns target (([] : List KParam), KType.Unit))))); (let __k_p1_9 := (__k_lv_2).1; let __k_p2_10 := (__k_lv_2).2; (let raw_ps := __k_p1_9; (let ret_ty := __k_p2_10; (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_dedup_delegate_params raw_ps target (0 : Int) (KayoSet.empty : KayoSet String) ([] : List KParam))); (let params := __k_lv_3; (do let __k_lv_8 ← (do let __k_fl_4 ← (pure params); let __k_fi_5 ← (pure ([] : List KExpr)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_7 ← (match p with | (KParam.Param pn _) => (pure (KExpr.Var pn))); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_5); (let args := __k_lv_8; (pure (Except.ok (KRuleDecl.Rule rname (Option.some (KOptRuleParams.Params params)) (Option.some ret_ty) (KRuleBody.Plain ([] : List KTapeDiff)) (Option.some (KBlock.Tail (KExpr.Call target args)))))))))))))) | (KRuleDecl.Pure _ Option.none _ _) => (pure (Except.error "parse-error")) | (KRuleDecl.Pure rname (Option.some ps) (Option.some rt) expr) => (pure (Except.ok (KRuleDecl.Rule rname (Option.some ps) (Option.some rt) (KRuleBody.Plain ([] : List KTapeDiff)) (Option.some (KBlock.Tail expr))))) | (KRuleDecl.Pure rname (Option.some ps) Option.none expr) => (do let __k_lv_13 ← (do let __k_scrut_12 ← (do let __k_tr_11 ← (KayoBody.lift (__kayo_fn_pure_iface_sig m_ifaces rname ifaces)); KayoBody.err __k_tr_11); (match __k_scrut_12 with | (Option.some (_, rt)) => (pure rt) | Option.none => (pure KType.Unit))); (let ret_ty := __k_lv_13; (pure (Except.ok (KRuleDecl.Rule rname (Option.some ps) (Option.some ret_ty) (KRuleBody.Plain ([] : List KTapeDiff)) (Option.some (KBlock.Tail expr)))))))) : KayoBody Unit Unit String (Except String KRuleDecl)) Except.error : KayoBody Unit Unit Empty (Except String KRuleDecl)).run (fun _ => .timeout)
def __kayo_fn_desugar_pure_machine_items (mitems : (List KMachineItem)) (m_ifaces : (List KType)) (ifaces : (KayoMap String ((List String) × (KayoMap String ((List KParam) × KType))))) (fns : (KayoMap String ((List KParam) × KType))) : Outcome (Except String (List KMachineItem)) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure mitems); let __k_fi_1 ← (pure (Except.ok ([] : List KMachineItem))); __k_fl_0.foldlM (fun acc mi => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure acc); KayoBody.err __k_tr_2); (let out := __k_lv_3; (match mi with | (KMachineItem.Rule rd) => (do let __k_arg_7 ← (do let __k_e_6 ← (do let __k_ca_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_desugar_pure_rule_decl rd m_ifaces ifaces fns)); KayoBody.err __k_tr_4); pure (KMachineItem.Rule __k_ca_5)); pure (out ++ [__k_e_6])); pure (Except.ok __k_arg_7)) | _ => (pure (Except.ok (out ++ [mi]))))))) __k_fi_1) : KayoBody Unit Unit String (Except String (List KMachineItem))) Except.error : KayoBody Unit Unit Empty (Except String (List KMachineItem))).run (fun _ => .timeout)
def __kayo_fn_desugar_pure_top_item (it : KTopItem) (ifaces : (KayoMap String ((List String) × (KayoMap String ((List KParam) × KType))))) (fns : (KayoMap String ((List KParam) × KType))) : Outcome (Except String KTopItem) :=
  (KayoBody.finish ((match it with | (KTopItem.Pub inner) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_desugar_pure_top_item inner ifaces fns)); KayoBody.err __k_tr_0); pure (KTopItem.Pub __k_ca_1)); pure (Except.ok __k_arg_2)) | (KTopItem.Machine md) => (do let __k_lv_4 ← (do let __k_fb_3 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); pure (__k_fb_3).snd); (let m_ifaces := __k_lv_4; (do let __k_arg_10 ← (do let __k_ca_9 ← (match md with | (KMachineDecl.Machine a n h e mitems) => (do let __k_ca_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_desugar_pure_machine_items mitems m_ifaces ifaces fns)); KayoBody.err __k_tr_5); pure (KMachineDecl.Machine a n h e __k_ca_6)) | (KMachineDecl.Typed a n sig h e mitems) => (do let __k_ca_8 ← (do let __k_tr_7 ← (KayoBody.lift (__kayo_fn_desugar_pure_machine_items mitems m_ifaces ifaces fns)); KayoBody.err __k_tr_7); pure (KMachineDecl.Typed a n sig h e __k_ca_8))); pure (KTopItem.Machine __k_ca_9)); pure (Except.ok __k_arg_10)))) | _ => (pure (Except.ok it))) : KayoBody Unit Unit String (Except String KTopItem)) Except.error : KayoBody Unit Unit Empty (Except String KTopItem)).run (fun _ => .timeout)
termination_by structural it
def __kayo_fn_has_pure_rules_in_items (items : (List KTopItem)) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found it => (if found then pure true else (do let __k_scrut_2 ← (match it with | (KTopItem.Pub inner) => (pure inner) | _ => (pure it)); (match __k_scrut_2 with | (KTopItem.Machine md) => (do let __k_fl_3 ← (do let __k_fb_5 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); pure (__k_fb_5).snd); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun f2 mi => (if f2 then pure true else (match mi with | (KMachineItem.Rule (KRuleDecl.Pure _ _ _ _)) => (pure true) | _ => (pure false)))) __k_fi_4) | _ => (pure false))))) __k_fi_1)
def __kayo_fn_v2_unit_if_none (t : (Option KType)) : KType :=
  (match t with | (Option.some x) => x | Option.none => (KType.Unit ))
def __kayo_fn_desugar_pure_rules_in_modules (mods : (List (String × KProgram))) : Outcome (Except String (List (String × KProgram))) :=
  (KayoBody.finish ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found m => (if found then pure true else (KayoLift.kLift (__kayo_fn_has_pure_rules_in_items (__kayo_fn_program_items (m).snd))))) __k_fi_1); (let pending := __k_lv_2; (if (!pending) then (pure (Except.ok mods)) else (do let __k_lv_6 ← (do let __k_fl_3 ← (pure mods); let __k_fi_4 ← (pure ([] : List KTopItem)); __k_fl_3.foldlM (fun acc m => (do let __k_b_5 ← (KayoLift.kLift (__kayo_fn_strip_pub (__kayo_fn_program_items (m).snd))); pure (acc ++ __k_b_5))) __k_fi_4); (let all_items := __k_lv_6; (do let __k_lv_19 ← (do let __k_fl_7 ← (pure all_items); let __k_fi_8 ← (pure (KayoMap.empty : KayoMap String ((List String) × (KayoMap String ((List KParam) × KType))))); __k_fl_7.foldlM (fun acc it => (match it with | (KTopItem.Abi n g its) => (do let __k_lv_11 ← (do let __k_fl_9 ← (pure its); let __k_fi_10 ← (pure (KayoMap.empty : KayoMap String ((List KParam) × KType))); __k_fl_9.foldlM (fun ms ai => (match ai with | (KAbiItem.FnSig f ps rt) => (pure (KayoMap.insert ms f (ps, rt))) | (KAbiItem.RuleSig r ps ort) => (pure (KayoMap.insert ms r (ps, (__kayo_fn_v2_unit_if_none ort)))) | (KAbiItem.Law _) => (pure ms))) __k_fi_10); (let members := __k_lv_11; (do let __k_v_13 ← (do let __k_t1_12 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params g))); pure (__k_t1_12, members)); pure (KayoMap.insert acc n __k_v_13)))) | (KTopItem.Effect n g hs) => (do let __k_lv_16 ← (do let __k_fl_14 ← (pure hs); let __k_fi_15 ← (pure (KayoMap.empty : KayoMap String ((List KParam) × KType))); __k_fl_14.foldlM (fun ms h => (match h with | (KHookItem.FnSig _ f ps rt) => (pure (KayoMap.insert ms f (ps, rt))) | (KHookItem.Law _) => (pure ms))) __k_fi_15); (let members := __k_lv_16; (do let __k_v_18 ← (do let __k_t1_17 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params g))); pure (__k_t1_17, members)); pure (KayoMap.insert acc n __k_v_18)))) | _ => (pure acc))) __k_fi_8); (let ifaces := __k_lv_19; (do let __k_lv_22 ← (do let __k_fl_20 ← (pure all_items); let __k_fi_21 ← (pure (KayoMap.empty : KayoMap String ((List KParam) × KType))); __k_fl_20.foldlM (fun acc it => (match it with | (KTopItem.Fn (KFnDecl.Fn _ n _ ps rt _ _)) | (KTopItem.Fn (KFnDecl.TransparentFn _ n _ ps rt _ _)) | (KTopItem.Fn (KFnDecl.PartialFn _ n _ ps rt _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ n _ ps rt _ _)) => (pure (KayoMap.insert acc n (ps, rt))) | (KTopItem.Mapping n src dst _) => (pure (KayoMap.insert (KayoMap.insert acc (KayoConcat.kConcat n "_decode") ([(KParam.Param "v" src)], (KType.Generic "Option" (KTypeList.Single dst)))) (KayoConcat.kConcat n "_encode") ([(KParam.Param "v" dst)], src))) | _ => (pure acc))) __k_fi_21); (let fns := __k_lv_22; (do let __k_fl_23 ← (pure mods); let __k_fi_24 ← (pure (Except.ok ([] : List (String × KProgram)))); __k_fl_23.foldlM (fun acc m => (do let __k_lv_26 ← (do let __k_tr_25 ← (pure acc); KayoBody.err __k_tr_25); (let done := __k_lv_26; (do let __k_lv_27 ← (pure (m).snd); (match __k_lv_27 with | KProgram.Program __k_cv_37 __k_cv_38 => (let items := __k_cv_37; (let tests := __k_cv_38; (do let __k_lv_36 ← (do let __k_tr_28 ← (do let __k_fl_29 ← (pure items); let __k_fi_30 ← (pure (Except.ok ([] : List KTopItem))); __k_fl_29.foldlM (fun ia it => (do let __k_arg_35 ← (do let __k_l_32 ← (do let __k_tr_31 ← (pure ia); KayoBody.err __k_tr_31); let __k_e_34 ← (do let __k_tr_33 ← (KayoBody.lift (__kayo_fn_desugar_pure_top_item it ifaces fns)); KayoBody.err __k_tr_33); pure (__k_l_32 ++ [__k_e_34])); pure (Except.ok __k_arg_35))) __k_fi_30); KayoBody.err __k_tr_28); (let items2 := __k_lv_36; (pure (Except.ok (done ++ [((m).fst, (KProgram.Program items2 tests))])))))))))))) __k_fi_24)))))))))) : KayoBody Unit Unit String (Except String (List (String × KProgram)))) Except.error : KayoBody Unit Unit Empty (Except String (List (String × KProgram)))).run (fun _ => .timeout)
def __kayo_fn_v2_items_of (name : String) (mods : (List (String × (List KTopItem)))) : (List KTopItem) :=
  Id.run ((do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure ([] : List KTopItem)); __k_fl_0.foldlM (fun acc m => (if ((m).fst == name) then (pure (m).snd) else (pure acc))) __k_fi_1) : Id (List KTopItem))
def __kayo_fn_v2_imported (items : (List KTopItem)) (mods : (List (String × (List KTopItem)))) : KayoRes (List KTopItem) :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ([] : List KTopItem)); __k_fl_0.foldlM (fun acc it => (match it with | (KTopItem.Import m ids) => (do let __k_b_7 ← (do let __k_fl_2 ← (pure (__kayo_fn_v2_items_of m mods)); let __k_fi_3 ← (pure ([] : List KTopItem)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_if_6 ← (do let __k_scrut_5 ← (KayoLift.kLift (__kayo_fn_top_item_name d)); (match __k_scrut_5 with | (Option.some n) => (KayoLift.kLift (__kayo_fn_list_contains_str (__kayo_fn_id_list_vec ids) n)) | Option.none => (pure false))); if __k_if_6 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_3); pure (acc ++ __k_b_7)) | _ => (pure acc))) __k_fi_1)
@[expose] section
inductive kayo_import_scopeIn where
  | call_import_scope (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String))
inductive kayo_import_scopeOut where
  | ret_import_scope : (Option NatScope) → kayo_import_scopeOut
abbrev __kayo_req_import_scope {ε : Type} (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String)) : KayoBody kayo_import_scopeIn kayo_import_scopeOut ε (Option NatScope) :=
  KayoBody.bind (KayoBody.request (.call_import_scope name scopes mods path)) fun
    | .ret_import_scope v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_import_scope (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String)) : KayoBody kayo_import_scopeIn kayo_import_scopeOut Empty (Option NatScope) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (pure (KayoMap.get scopes name)); KayoBody.opt __k_tr_0); (let cs := __k_lv_1; (do let __k_arg_21 ← (do let __k_fl_2 ← (pure (__kayo_fn_v2_items_of name mods)); let __k_fi_3 ← (pure cs); __k_fl_2.foldlM (fun acc it => (match it with | (KTopItem.Import m _) => (do let __k_lv_8 ← (do let __k_fl_4 ← (KayoLift.kLift (__kayo_fn_v2_imported [it] mods)); let __k_fi_5 ← (pure ([] : List String)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_scrut_7 ← (match d with | (KTopItem.TapesGroup g _) => (pure (Option.some g)) | _ => (pure Option.none)); (match __k_scrut_7 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_5); (let groups := __k_lv_8; (do let __k_if_9 ← (if ((UInt64.ofNat (groups).length) == (0 : UInt64)) then pure true else (pure (KayoSet.contains path m))); if __k_if_9 then (pure acc) else (do let __k_scrut_10 ← ((__kayo_req_import_scope m scopes mods (KayoSet.insert path name))); (match __k_scrut_10 with | (Option.some source) => (do let __k_lv_14 ← (do let __k_fb_13 ← (do let __k_fl_11 ← (pure (__kayo_fn_v2_items_of m mods)); let __k_fi_12 ← (pure source); __k_fl_11.foldlM (fun s d => (KayoBody.lift (__kayo_fn_note_tapes_group s d))) __k_fi_12); pure (__k_fb_13).leaky); (let leaky := __k_lv_14; (do let __k_sf_20 ← (do let __k_fl_15 ← (do let __k_fl_17 ← (pure groups); let __k_fi_18 ← (pure ([] : List String)); __k_fl_17.foldlM (fun __fold_acc_3 __fold_el_4 => (let g := __fold_el_4; (if (KayoSet.contains leaky g) then (pure (__fold_acc_3 ++ [__fold_el_4])) else (pure __fold_acc_3)))) __k_fi_18); let __k_fi_16 ← (pure (acc).leaky); __k_fl_15.foldlM (fun s g => (pure (KayoSet.insert s g))) __k_fi_16); pure ({ acc with leaky := __k_sf_20 } : NatScope)))) | Option.none => (pure acc)))))) | _ => (pure acc))) __k_fi_3); pure (Option.some __k_arg_21)))) : KayoBody kayo_import_scopeIn kayo_import_scopeOut Unit (Option NatScope)) (fun _ => Option.none)
def kayo_import_scope_body : kayo_import_scopeIn → KayoBody kayo_import_scopeIn kayo_import_scopeOut Empty kayo_import_scopeOut
  | .call_import_scope name scopes mods path => do let v ← __kayo_body_import_scope name scopes mods path; pure (.ret_import_scope v)
def kayo_import_scope_step (r : kayo_import_scopeIn → Outcome kayo_import_scopeOut) (s : kayo_import_scopeIn) := (kayo_import_scope_body s).run r
theorem kayo_import_scope_fuel_mono : FuelMono (runFuel kayo_import_scope_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_import_scope_body)
def __kayo_fn_import_scope_fuel (fuel : Nat) (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String)) : Outcome (Option NatScope) := do
  match ← runFuel kayo_import_scope_step fuel (.call_import_scope name scopes mods path) with
  | .ret_import_scope v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_import_scope := @__kayo_fn_import_scope_fuel
def __kayo_fn_import_scope (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String)) : Outcome (Option NatScope) := __kayo_fn_import_scope_fuel defaultFuel name scopes mods path
end
def __kayo_fn_const_scope (name : String) (items : (List KTopItem)) (mods : (List (String × (List KTopItem)))) : KayoRes (KayoMap String String) :=
  (do let __k_lv_6 ← (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String String)); __k_fl_0.foldlM (fun acc it => (match it with | (KTopItem.Import m ids) => (do let __k_fl_2 ← (KayoLift.kLift (__kayo_fn_v2_imported [it] mods)); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun a d => (do let __k_fl_4 ← (KayoLift.kLift (__kayo_fn_private_keys d)); let __k_fi_5 ← (pure a); __k_fl_4.foldlM (fun b k => (pure (KayoMap.insert b k (KayoConcat.kConcat (KayoConcat.kConcat m "::") k)))) __k_fi_5)) __k_fi_3) | _ => (pure acc))) __k_fi_1); (let imported := __k_lv_6; (do let __k_fl_7 ← (pure items); let __k_fi_8 ← (pure imported); __k_fl_7.foldlM (fun acc it => (do let __k_fl_9 ← (KayoLift.kLift (__kayo_fn_private_keys it)); let __k_fi_10 ← (pure acc); __k_fl_9.foldlM (fun a k => (pure (KayoMap.insert a k (KayoConcat.kConcat (KayoConcat.kConcat name "::") k)))) __k_fi_10)) __k_fi_8)))
def __kayo_fn_const_decls (mods : (List (String × (List KTopItem)))) : KayoRes (List (String × (KTopItem × (KayoMap String String)))) :=
  (do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure ([] : List (String × (KTopItem × (KayoMap String String))))); __k_fl_0.foldlM (fun acc m => (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_const_scope (m).fst (m).snd mods)); (let scope := __k_lv_2; (do let __k_b_7 ← (do let __k_fl_3 ← (pure (m).snd); let __k_fi_4 ← (pure ([] : List (String × (KTopItem × (KayoMap String String))))); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_6 ← (match it with | (KTopItem.Const n _ _) => (pure (Option.some ((KayoConcat.kConcat (KayoConcat.kConcat (m).fst "::const:") n), (it, scope)))) | _ => (pure Option.none)); (match __k_scrut_6 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_4); pure (acc ++ __k_b_7))))) __k_fi_1)
@[expose] section
inductive kayo_visit_constIn where
  | call_visit_const (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String))
inductive kayo_visit_constOut where
  | ret_visit_const : (Except String (List String)) → kayo_visit_constOut
abbrev __kayo_req_visit_const {ε : Type} (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String)) : KayoBody kayo_visit_constIn kayo_visit_constOut ε (Except String (List String)) :=
  KayoBody.bind (KayoBody.request (.call_visit_const key reads path order)) fun
    | .ret_visit_const v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_visit_const (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String)) : KayoBody kayo_visit_constIn kayo_visit_constOut Empty (Except String (List String)) :=
  KayoBody.finish ((do let __k_if_0 ← (KayoLift.kLift (__kayo_fn_list_contains_str order key)); if __k_if_0 then (pure (Except.ok order)) else (if (KayoSet.contains path key) then (pure (Except.error "cyclic-const")) else (let inner := (KayoSet.insert path key); (do let __k_lv_7 ← (do let __k_tr_2 ← (do let __k_fl_3 ← (pure (KayoMap.getOr reads key ([] : List String))); let __k_fi_4 ← (pure (Except.ok order)); __k_fl_3.foldlM (fun acc k => (do let __k_arg_6 ← (do let __k_tr_5 ← (pure acc); KayoBody.err __k_tr_5); (__kayo_req_visit_const k reads inner __k_arg_6))) __k_fi_4); KayoBody.err __k_tr_2); (let before := __k_lv_7; (pure (Except.ok (before ++ [key])))))))) : KayoBody kayo_visit_constIn kayo_visit_constOut String (Except String (List String))) Except.error
def kayo_visit_const_body : kayo_visit_constIn → KayoBody kayo_visit_constIn kayo_visit_constOut Empty kayo_visit_constOut
  | .call_visit_const key reads path order => do let v ← __kayo_body_visit_const key reads path order; pure (.ret_visit_const v)
def kayo_visit_const_step (r : kayo_visit_constIn → Outcome kayo_visit_constOut) (s : kayo_visit_constIn) := (kayo_visit_const_body s).run r
theorem kayo_visit_const_fuel_mono : FuelMono (runFuel kayo_visit_const_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_visit_const_body)
def __kayo_fn_visit_const_fuel (fuel : Nat) (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String)) : Outcome (Except String (List String)) := do
  match ← runFuel kayo_visit_const_step fuel (.call_visit_const key reads path order) with
  | .ret_visit_const v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_visit_const := @__kayo_fn_visit_const_fuel
def __kayo_fn_visit_const (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String)) : Outcome (Except String (List String)) := __kayo_fn_visit_const_fuel defaultFuel key reads path order
end
@[expose] section
inductive kayo_consts_in_orderIn where
  | call_consts_in_order (decls : (List (String × (KTopItem × (KayoMap String String))))) (reads : (KayoMap String (List String)))
inductive kayo_consts_in_orderOut where
  | ret_consts_in_order : (Except String (List (String × (KTopItem × (KayoMap String String))))) → kayo_consts_in_orderOut
abbrev __kayo_req_consts_in_order {ε : Type} (decls : (List (String × (KTopItem × (KayoMap String String))))) (reads : (KayoMap String (List String))) : KayoBody kayo_consts_in_orderIn kayo_consts_in_orderOut ε (Except String (List (String × (KTopItem × (KayoMap String String))))) :=
  KayoBody.bind (KayoBody.request (.call_consts_in_order decls reads)) fun
    | .ret_consts_in_order v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_consts_in_order (decls : (List (String × (KTopItem × (KayoMap String String))))) (reads : (KayoMap String (List String))) : KayoBody kayo_consts_in_orderIn kayo_consts_in_orderOut Empty (Except String (List (String × (KTopItem × (KayoMap String String))))) :=
  KayoBody.finish ((do let __k_lv_5 ← (do let __k_tr_0 ← (do let __k_fl_1 ← (pure decls); let __k_fi_2 ← (pure (Except.ok ([] : List String))); __k_fl_1.foldlM (fun acc d => (do let __k_arg_4 ← (do let __k_tr_3 ← (pure acc); KayoBody.err __k_tr_3); KayoBody.lift (__kayo_fn_visit_const (d).fst reads (KayoSet.empty : KayoSet String) __k_arg_4))) __k_fi_2); KayoBody.err __k_tr_0); (let order := __k_lv_5; (do let __k_lv_8 ← (do let __k_fl_6 ← (pure decls); let __k_fi_7 ← (pure (KayoMap.empty : KayoMap String (String × (KTopItem × (KayoMap String String))))); __k_fl_6.foldlM (fun m d => (pure (KayoMap.insert m (d).fst d))) __k_fi_7); (let by_key := __k_lv_8; (do let __k_arg_13 ← (do let __k_fl_9 ← (pure order); let __k_fi_10 ← (pure ([] : List (String × (KTopItem × (KayoMap String String))))); __k_fl_9.foldlM (fun __fold_acc_0 __fold_el_1 => (let k := __fold_el_1; (let __k_scrut_12 := (KayoMap.get by_key k); (match __k_scrut_12 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_10); pure (Except.ok __k_arg_13)))))) : KayoBody kayo_consts_in_orderIn kayo_consts_in_orderOut String (Except String (List (String × (KTopItem × (KayoMap String String)))))) Except.error
def kayo_consts_in_order_body : kayo_consts_in_orderIn → KayoBody kayo_consts_in_orderIn kayo_consts_in_orderOut Empty kayo_consts_in_orderOut
  | .call_consts_in_order decls reads => do let v ← __kayo_body_consts_in_order decls reads; pure (.ret_consts_in_order v)
def kayo_consts_in_order_step (r : kayo_consts_in_orderIn → Outcome kayo_consts_in_orderOut) (s : kayo_consts_in_orderIn) := (kayo_consts_in_order_body s).run r
theorem kayo_consts_in_order_fuel_mono : FuelMono (runFuel kayo_consts_in_order_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_consts_in_order_body)
def __kayo_fn_consts_in_order_fuel (fuel : Nat) (decls : (List (String × (KTopItem × (KayoMap String String))))) (reads : (KayoMap String (List String))) : Outcome (Except String (List (String × (KTopItem × (KayoMap String String))))) := do
  match ← runFuel kayo_consts_in_order_step fuel (.call_consts_in_order decls reads) with
  | .ret_consts_in_order v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_consts_in_order := @__kayo_fn_consts_in_order_fuel
def __kayo_fn_consts_in_order (decls : (List (String × (KTopItem × (KayoMap String String))))) (reads : (KayoMap String (List String))) : Outcome (Except String (List (String × (KTopItem × (KayoMap String String))))) := __kayo_fn_consts_in_order_fuel defaultFuel decls reads
end
@[expose] section
inductive kayo_linear_valueIn where
  | call_linear_value (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int))
inductive kayo_linear_valueOut where
  | ret_linear_value : (Option Int) → kayo_linear_valueOut
abbrev __kayo_req_linear_value {ε : Type} (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int)) : KayoBody kayo_linear_valueIn kayo_linear_valueOut ε (Option Int) :=
  KayoBody.bind (KayoBody.request (.call_linear_value e scope values)) fun
    | .ret_linear_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_linear_value (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int)) : KayoBody kayo_linear_valueIn kayo_linear_valueOut Empty (Option Int) :=
  KayoBody.finish ((match e with | (KExpr.IntLit n) => (pure (Option.some n)) | (KExpr.HexLit text) => (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_hex_integer text)); pure (Option.some __k_arg_0)) | (KExpr.Var x) => (do let __k_k_2 ← (do let __k_tr_1 ← (pure (KayoMap.get scope (KayoConcat.kConcat "const:" x))); KayoBody.opt __k_tr_1); pure (KayoMap.get values __k_k_2)) | (KExpr.Neg a) => (do let __k_arg_5 ← (do let __k_b_4 ← (do let __k_tr_3 ← ((__kayo_req_linear_value a scope values)); KayoBody.opt __k_tr_3); KayoLift.kLift (KayoInt.kSub (0 : Int) __k_b_4)); pure (Option.some __k_arg_5)) | (KExpr.Add a b) => (do let __k_arg_10 ← (do let __k_a_7 ← (do let __k_tr_6 ← ((__kayo_req_linear_value a scope values)); KayoBody.opt __k_tr_6); let __k_b_9 ← (do let __k_tr_8 ← ((__kayo_req_linear_value b scope values)); KayoBody.opt __k_tr_8); KayoLift.kLift (KayoInt.kAdd __k_a_7 __k_b_9)); pure (Option.some __k_arg_10)) | (KExpr.Sub a b) => (do let __k_arg_15 ← (do let __k_a_12 ← (do let __k_tr_11 ← ((__kayo_req_linear_value a scope values)); KayoBody.opt __k_tr_11); let __k_b_14 ← (do let __k_tr_13 ← ((__kayo_req_linear_value b scope values)); KayoBody.opt __k_tr_13); KayoLift.kLift (KayoInt.kSub __k_a_12 __k_b_14)); pure (Option.some __k_arg_15)) | (KExpr.Mul a b) => (do let __k_arg_20 ← (do let __k_a_17 ← (do let __k_tr_16 ← ((__kayo_req_linear_value a scope values)); KayoBody.opt __k_tr_16); let __k_b_19 ← (do let __k_tr_18 ← ((__kayo_req_linear_value b scope values)); KayoBody.opt __k_tr_18); KayoLift.kLift (KayoInt.kMul __k_a_17 __k_b_19)); pure (Option.some __k_arg_20)) | (KExpr.Block (KBlock.Tail a)) => ((__kayo_req_linear_value a scope values)) | _ => (pure Option.none)) : KayoBody kayo_linear_valueIn kayo_linear_valueOut Unit (Option Int)) (fun _ => Option.none)
def kayo_linear_value_body : kayo_linear_valueIn → KayoBody kayo_linear_valueIn kayo_linear_valueOut Empty kayo_linear_valueOut
  | .call_linear_value e scope values => do let v ← __kayo_body_linear_value e scope values; pure (.ret_linear_value v)
def kayo_linear_value_step (r : kayo_linear_valueIn → Outcome kayo_linear_valueOut) (s : kayo_linear_valueIn) := (kayo_linear_value_body s).run r
theorem kayo_linear_value_fuel_mono : FuelMono (runFuel kayo_linear_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_linear_value_body)
def __kayo_fn_linear_value_fuel (fuel : Nat) (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int)) : Outcome (Option Int) := do
  match ← runFuel kayo_linear_value_step fuel (.call_linear_value e scope values) with
  | .ret_linear_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_linear_value := @__kayo_fn_linear_value_fuel
def __kayo_fn_linear_value (e : KExpr) (scope : (KayoMap String String)) (values : (KayoMap String Int)) : Outcome (Option Int) := __kayo_fn_linear_value_fuel defaultFuel e scope values
end
@[expose] section
inductive kayo_linear_constsIn where
  | call_linear_consts (mods : (List (String × (List KTopItem))))
inductive kayo_linear_constsOut where
  | ret_linear_consts : (Except String (KayoMap String Int)) → kayo_linear_constsOut
abbrev __kayo_req_linear_consts {ε : Type} (mods : (List (String × (List KTopItem)))) : KayoBody kayo_linear_constsIn kayo_linear_constsOut ε (Except String (KayoMap String Int)) :=
  KayoBody.bind (KayoBody.request (.call_linear_consts mods)) fun
    | .ret_linear_consts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_linear_consts (mods : (List (String × (List KTopItem)))) : KayoBody kayo_linear_constsIn kayo_linear_constsOut Empty (Except String (KayoMap String Int)) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_const_decls mods)); (let decls := __k_lv_0; (do let __k_lv_9 ← (do let __k_fl_1 ← (pure decls); let __k_fi_2 ← (pure (KayoMap.empty : KayoMap String (List String))); __k_fl_1.foldlM (fun m d => (do let __k_v_8 ← (let __k_scrut_3 := ((d).snd).fst; (match __k_scrut_3 with | (KTopItem.Const _ _ e) => (do let __k_fl_4 ← (KayoBody.lift (__kayo_fn_direct_reads e)); let __k_fi_5 ← (pure ([] : List String)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (let __k_scrut_7 := (KayoMap.get ((d).snd).snd (KayoConcat.kConcat "const:" x)); (match __k_scrut_7 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_5) | _ => (pure ([] : List String)))); pure (KayoMap.insert m (d).fst __k_v_8))) __k_fi_2); (let reads := __k_lv_9; (do let __k_arg_15 ← (do let __k_fl_10 ← (do let __k_tr_12 ← (KayoBody.lift (__kayo_fn_consts_in_order decls reads)); KayoBody.err __k_tr_12); let __k_fi_11 ← (pure (KayoMap.empty : KayoMap String Int)); __k_fl_10.foldlM (fun values d => (let __k_scrut_13 := ((d).snd).fst; (match __k_scrut_13 with | (KTopItem.Const _ (KType.Int ) e) => (do let __k_scrut_14 ← (KayoBody.lift (__kayo_fn_linear_value e ((d).snd).snd values)); (match __k_scrut_14 with | (Option.some v) => (pure (KayoMap.insert values (d).fst v)) | Option.none => (pure values))) | _ => (pure values)))) __k_fi_11); pure (Except.ok __k_arg_15)))))) : KayoBody kayo_linear_constsIn kayo_linear_constsOut String (Except String (KayoMap String Int))) Except.error
def kayo_linear_consts_body : kayo_linear_constsIn → KayoBody kayo_linear_constsIn kayo_linear_constsOut Empty kayo_linear_constsOut
  | .call_linear_consts mods => do let v ← __kayo_body_linear_consts mods; pure (.ret_linear_consts v)
def kayo_linear_consts_step (r : kayo_linear_constsIn → Outcome kayo_linear_constsOut) (s : kayo_linear_constsIn) := (kayo_linear_consts_body s).run r
theorem kayo_linear_consts_fuel_mono : FuelMono (runFuel kayo_linear_consts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_linear_consts_body)
def __kayo_fn_linear_consts_fuel (fuel : Nat) (mods : (List (String × (List KTopItem)))) : Outcome (Except String (KayoMap String Int)) := do
  match ← runFuel kayo_linear_consts_step fuel (.call_linear_consts mods) with
  | .ret_linear_consts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_linear_consts := @__kayo_fn_linear_consts_fuel
def __kayo_fn_linear_consts (mods : (List (String × (List KTopItem)))) : Outcome (Except String (KayoMap String Int)) := __kayo_fn_linear_consts_fuel defaultFuel mods
end
def __kayo_fn_declared_states (md : KMachineDecl) : KayoRes (List String) :=
  (do let __k_fl_0 ← (do let __k_fb_2 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); pure (__k_fb_2).snd); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc mi => (match mi with | (KMachineItem.States vs) => (do let __k_fl_3 ← (pure vs); let __k_fi_4 ← (pure ([] : List String)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (pure (__fold_acc_0 ++ [(__kayo_fn_variant_name v)])))) __k_fi_4) | _ => (pure acc))) __k_fi_1)
def __kayo_fn_v2_inst_node (it : KTopItem) : KayoRes (Option (String × Bool)) :=
  (match it with | (KTopItem.Machine md) => (do let __k_arg_1 ← (do let __k_t1_0 ← (KayoLift.kLift (__kayo_fn_v2_machine_name md)); pure (__k_t1_0, true)); pure (Option.some __k_arg_1)) | (KTopItem.Struct n _ _) | (KTopItem.LinearStruct n _ _) | (KTopItem.AffineStruct n _ _) | (KTopItem.Enum n _ _) | (KTopItem.Abi n _ _) => (pure (Option.some (n, false))) | _ => (pure Option.none))
def __kayo_fn_declared_generics (items : (List KTopItem)) (cs : NatScope) : KayoRes NatScope :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure cs); __k_fl_0.foldlM (fun acc it => (do let __k_scrut_5 ← (do let __k_t2_4 ← (do let __k_t1_2 ← (KayoLift.kLift (__kayo_fn_v2_inst_node it)); let __k_t2_3 ← (KayoLift.kLift (__kayo_fn_top_item_name it)); pure (__k_t1_2, __k_t2_3)); pure (it, __k_t2_4)); (match __k_scrut_5 with | (_, ((Option.some (n, _)), _)) => (do let __k_sf_7 ← (do let __k_v_6 ← (KayoLift.kLift (__kayo_fn_top_item_generics it)); pure (KayoMap.insert (acc).types n __k_v_6)); let __k_sf_9 ← (match it with | (KTopItem.Machine md) => (do let __k_v_8 ← (KayoLift.kLift (__kayo_fn_declared_states md)); pure (KayoMap.insert (acc).machine_states n __k_v_8)) | _ => (pure (KayoMap.remove (acc).machine_states n))); pure ({ acc with types := __k_sf_7, machine_states := __k_sf_9 } : NatScope)) | ((KTopItem.Fn _), (_, (Option.some n))) => (do let __k_sf_11 ← (do let __k_v_10 ← (KayoLift.kLift (__kayo_fn_top_item_generics it)); pure (KayoMap.insert (acc).fns n __k_v_10)); pure ({ acc with fns := __k_sf_11 } : NatScope)) | _ => (pure acc)))) __k_fi_1)
def __kayo_fn_foreign_consts (mods : (List (String × (List KTopItem)))) : (KayoMap String NamedConst) :=
  Id.run ((do let __k_lv_6 ← (do let __k_fl_0 ← (do let __k_fl_2 ← (pure mods); let __k_fi_3 ← (pure ([] : List KTopItem)); __k_fl_2.foldlM (fun acc m => (pure (acc ++ (m).snd))) __k_fi_3); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_5 ← (match it with | (KTopItem.Const n _ _) => (pure (Option.some n)) | _ => (pure Option.none)); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); (let names := __k_lv_6; (do let __k_lv_9 ← (do let __k_fl_7 ← (pure names); let __k_fi_8 ← (pure (KayoMap.empty : KayoMap String Int)); __k_fl_7.foldlM (fun acc n => (pure (KayoMap.insert acc n (((KayoMap.getOr acc n (0 : Int)) : Int) + (1 : Int))))) __k_fi_8); (let counts := __k_lv_9; (do let __k_fl_10 ← (pure (counts).entries); let __k_fi_11 ← (pure (KayoMap.empty : KayoMap String NamedConst)); __k_fl_10.foldlM (fun acc e => (if ((e).snd == (1 : Int)) then (pure (KayoMap.insert acc (e).fst ({ value := Option.none, «private» := true, foreign := true } : NamedConst))) else (pure acc))) __k_fi_11))))) : Id (KayoMap String NamedConst))
def __kayo_checked_foreign_consts (mods : (List (String × (List KTopItem)))) : KayoRes (KayoMap String NamedConst) :=
  (do let __k_lv_6 ← (do let __k_fl_0 ← (do let __k_fl_2 ← (pure mods); let __k_fi_3 ← (pure ([] : List KTopItem)); __k_fl_2.foldlM (fun acc m => (pure (acc ++ (m).snd))) __k_fi_3); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_5 ← (match it with | (KTopItem.Const n _ _) => (pure (Option.some n)) | _ => (pure Option.none)); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); (let names := __k_lv_6; (do let __k_lv_10 ← (do let __k_fl_7 ← (pure names); let __k_fi_8 ← (pure (KayoMap.empty : KayoMap String Int)); __k_fl_7.foldlM (fun acc n => (do let __k_v_9 ← (KayoLift.kLift (KayoInt.kAdd (KayoMap.getOr acc n (0 : Int)) (1 : Int))); pure (KayoMap.insert acc n __k_v_9))) __k_fi_8); (let counts := __k_lv_10; (do let __k_fl_11 ← (pure (counts).entries); let __k_fi_12 ← (pure (KayoMap.empty : KayoMap String NamedConst)); __k_fl_11.foldlM (fun acc e => (if ((e).snd == (1 : Int)) then (pure (KayoMap.insert acc (e).fst ({ value := Option.none, «private» := true, foreign := true } : NamedConst))) else (pure acc))) __k_fi_12)))))
def __kayo_fn_nat_scope (name : String) (pub_items : (List KTopItem)) (mods : (List (String × (List KTopItem)))) (values : (KayoMap String Int)) : KayoRes NatScope :=
  (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_strip_pub pub_items)); (let own := __k_lv_0; (do let __k_lv_5 ← (do let __k_fl_1 ← (pure pub_items); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_4 ← (match it with | (KTopItem.Const n _ _) => (pure (Option.some n)) | _ => (pure Option.none)); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_2); (let «private» := __k_lv_5; (do let __k_lv_12 ← (do let __k_fl_6 ← (do let __k_m_8 ← (KayoLift.kLift (__kayo_fn_const_scope name own mods)); pure (__k_m_8).entries); let __k_fi_7 ← (KayoLift.kLift (__kayo_checked_foreign_consts mods)); __k_fl_6.foldlM (fun acc e => (let __k_scrut_9 := (kayoStrStripPrefix (e).fst "const:"); (match __k_scrut_9 with | (Option.some n) => (do let __k_v_11 ← (do let __k_sf_10 ← (KayoLift.kLift (__kayo_fn_list_contains_str «private» n)); pure ({ value := (KayoMap.get values (e).snd), «private» := __k_sf_10, foreign := false } : NamedConst)); pure (KayoMap.insert acc n __k_v_11)) | Option.none => (pure acc)))) __k_fi_7); (let consts := __k_lv_12; (do let __k_lv_15 ← (do let __k_fl_13 ← (pure mods); let __k_fi_14 ← (pure ({ consts := consts, types := (KayoMap.empty : KayoMap String (List KGenericParam)), machine_states := (KayoMap.empty : KayoMap String (List String)), fns := (KayoMap.empty : KayoMap String (List KGenericParam)), private_ref := Option.none, leaky := (KayoSet.empty : KayoSet String) } : NatScope)); __k_fl_13.foldlM (fun acc m => (KayoLift.kLift (__kayo_fn_declared_generics (m).snd acc))) __k_fi_14); (let others := __k_lv_15; (do let __k_arg_17 ← (do let __k_arg_16 ← (KayoLift.kLift (__kayo_fn_v2_imported own mods)); KayoLift.kLift (__kayo_fn_declared_generics __k_arg_16 others)); KayoLift.kLift (__kayo_fn_declared_generics own __k_arg_17))))))))))
def __kayo_fn_v2_module_decls (mods : (List (String × KProgram))) : KayoRes (List (String × (List KTopItem))) :=
  (do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure ([] : List (String × (List KTopItem)))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let m := __fold_el_1; (do let __k_e_4 ← (do let __k_t2_3 ← (KayoLift.kLift (__kayo_fn_strip_pub (__kayo_fn_program_items (m).snd))); pure ((m).fst, __k_t2_3)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1)
@[expose] section
inductive kayo_resolve_modulesIn where
  | call_resolve_modules (mods : (List (String × KProgram)))
inductive kayo_resolve_modulesOut where
  | ret_resolve_modules : (Except String (List (String × KProgram))) → kayo_resolve_modulesOut
abbrev __kayo_req_resolve_modules {ε : Type} (mods : (List (String × KProgram))) : KayoBody kayo_resolve_modulesIn kayo_resolve_modulesOut ε (Except String (List (String × KProgram))) :=
  KayoBody.bind (KayoBody.request (.call_resolve_modules mods)) fun
    | .ret_resolve_modules v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_modules (mods : (List (String × KProgram))) : KayoBody kayo_resolve_modulesIn kayo_resolve_modulesOut Empty (Except String (List (String × KProgram))) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_v2_module_decls mods)); (let decls := __k_lv_0; (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_linear_consts decls)); KayoBody.err __k_tr_1); (let values := __k_lv_2; (do let __k_lv_6 ← (do let __k_fl_3 ← (pure mods); let __k_fi_4 ← (pure (KayoMap.empty : KayoMap String NatScope)); __k_fl_3.foldlM (fun acc m => (do let __k_v_5 ← (KayoLift.kLift (__kayo_fn_nat_scope (m).fst (__kayo_fn_program_items (m).snd) decls values)); pure (KayoMap.insert acc (m).fst __k_v_5))) __k_fi_4); (let scopes := __k_lv_6; (do let __k_lv_17 ← (do let __k_tr_7 ← (do let __k_fl_8 ← (pure mods); let __k_fi_9 ← (pure (Except.ok ([] : List (String × KProgram)))); __k_fl_8.foldlM (fun acc m => (do let __k_lv_11 ← (do let __k_tr_10 ← (pure acc); KayoBody.err __k_tr_10); (let done := __k_lv_11; (do let __k_scrut_12 ← (KayoBody.lift (__kayo_fn_import_scope (m).fst scopes decls (KayoSet.empty : KayoSet String))); (match __k_scrut_12 with | (Option.some cs) => (do let __k_arg_16 ← (do let __k_e_15 ← (do let __k_t2_14 ← (do let __k_tr_13 ← (KayoBody.lift (__kayo_fn_desugar_program_pipes (m).snd cs)); KayoBody.err __k_tr_13); pure ((m).fst, __k_t2_14)); pure (done ++ [__k_e_15])); pure (Except.ok __k_arg_16)) | Option.none => (pure (Except.ok done))))))) __k_fi_9); KayoBody.err __k_tr_7); (let piped := __k_lv_17; (KayoBody.lift (__kayo_fn_desugar_pure_rules_in_modules piped)))))))))) : KayoBody kayo_resolve_modulesIn kayo_resolve_modulesOut String (Except String (List (String × KProgram)))) Except.error
def kayo_resolve_modules_body : kayo_resolve_modulesIn → KayoBody kayo_resolve_modulesIn kayo_resolve_modulesOut Empty kayo_resolve_modulesOut
  | .call_resolve_modules mods => do let v ← __kayo_body_resolve_modules mods; pure (.ret_resolve_modules v)
def kayo_resolve_modules_step (r : kayo_resolve_modulesIn → Outcome kayo_resolve_modulesOut) (s : kayo_resolve_modulesIn) := (kayo_resolve_modules_body s).run r
theorem kayo_resolve_modules_fuel_mono : FuelMono (runFuel kayo_resolve_modules_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_modules_body)
def __kayo_fn_resolve_modules_fuel (fuel : Nat) (mods : (List (String × KProgram))) : Outcome (Except String (List (String × KProgram))) := do
  match ← runFuel kayo_resolve_modules_step fuel (.call_resolve_modules mods) with
  | .ret_resolve_modules v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_modules := @__kayo_fn_resolve_modules_fuel
def __kayo_fn_resolve_modules (mods : (List (String × KProgram))) : Outcome (Except String (List (String × KProgram))) := __kayo_fn_resolve_modules_fuel defaultFuel mods
end
def __kayo_fn_resolved_program (prog : KProgram) : Outcome (Except String KProgram) :=
  (KayoBody.finish ((do let __k_arg_5 ← (do let __k_fl_0 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_resolve_modules [("", prog)])); KayoBody.err __k_tr_2); let __k_fi_1 ← (pure prog); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_3 ← (pure __fold_acc); (let m := __fold_elem; (pure (m).snd)))) __k_fi_1); pure (Except.ok __k_arg_5)) : KayoBody Unit Unit String (Except String KProgram)) Except.error : KayoBody Unit Unit Empty (Except String KProgram)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_verified_corrupted (entries : (KayoMap String (KayoMap String (KayoMap String KType)))) («elab» : KProgram) (src : KProgram) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_resolved_program «elab»)); KayoBody.err __k_tr_0); (let «elab» := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_resolved_program src)); KayoBody.err __k_tr_2); (let src := __k_lv_3; (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_strip_pub (__kayo_fn_program_items «elab»))); KayoBody.lift (__kayo_fn_accept_elaborated __k_arg_4 entries «elab» src)))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_param_minimums (prog : KProgram) : KayoRes (Except String Unit) :=
  (do let __k_lv_0 ← (pure prog); (match __k_lv_0 with | KProgram.Program __k_cv_7 __k_cv_8 => (let items := __k_cv_7; (do let __k_lv_6 ← (do let __k_fl_1 ← (pure items); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun ok it => (do let __k_fl_3 ← (KayoLift.kLift (__kayo_fn_top_item_generics it)); let __k_fi_4 ← (pure ok); __k_fl_3.foldlM (fun acc p => (if acc then (do let __k_scrut_5 ← (KayoLift.kLift (__kayo_fn_v2_param_min p)); (match __k_scrut_5 with | (Option.some min) => (pure (decide (min <= (9223372036854775807 : Int)))) | Option.none => (pure true))) else pure false)) __k_fi_4)) __k_fi_2); (let fits := __k_lv_6; (if fits then (pure (Except.ok ())) else (pure (Except.error "parse-error"))))))))
@[expose] def __kayo_fn_check_tests_parity (tests : (List KTestDecl)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match tests with | [] => (pure (Except.ok ())) | ((KTestDecl.Test _ opt_with body) :: rest) => (do let __k_lv_7 ← (do let __k_tr_0 ← (match opt_with with | (Option.some (KOptWith.With hbs)) => (do let __k_fl_1 ← (pure hbs); let __k_fi_2 ← (pure (Except.ok ())); __k_fl_1.foldlM (fun prev hb => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure prev); KayoBody.err __k_tr_3); (match hb with | (KHookBind.Bind _ _ args ret) => (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_check_expr_list_parity args)); KayoBody.err __k_tr_5); (KayoBody.lift (__kayo_fn_check_expr_parity ret)))))) __k_fi_2) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_0); (do let __k_lv_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_check_block_parity body)); KayoBody.err __k_tr_8); (KayoBody.lift (__kayo_fn_check_tests_parity rest))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_rule_diffs_parity (diffs : (List KTapeDiff)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match diffs with | [] => (pure (Except.ok ())) | ((KTapeDiff.Write _ _ e) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_expr_parity e)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_rule_diffs_parity rest))) | ((KTapeDiff.Read _ _) :: rest) => (KayoBody.lift (__kayo_fn_check_rule_diffs_parity rest))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] section
inductive kayo_check_state_expr_parityIn where
  | call_check_state_expr_parity (se : KStateExpr)
  | call_check_state_match_arms_parity (arms : (List KStateMatchArm))
inductive kayo_check_state_expr_parityOut where
  | ret_check_state_expr_parity : (Except String Unit) → kayo_check_state_expr_parityOut
  | ret_check_state_match_arms_parity : (Except String Unit) → kayo_check_state_expr_parityOut
abbrev __kayo_req_check_state_expr_parity {ε : Type} (se : KStateExpr) : KayoBody kayo_check_state_expr_parityIn kayo_check_state_expr_parityOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_state_expr_parity se)) fun
    | .ret_check_state_expr_parity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_state_match_arms_parity {ε : Type} (arms : (List KStateMatchArm)) : KayoBody kayo_check_state_expr_parityIn kayo_check_state_expr_parityOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_check_state_match_arms_parity arms)) fun
    | .ret_check_state_match_arms_parity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_state_expr_parity (se : KStateExpr) : KayoBody kayo_check_state_expr_parityIn kayo_check_state_expr_parityOut Empty (Except String Unit) :=
  KayoBody.finish ((match se with | (KStateExpr.Unit _) => (pure (Except.ok ())) | (KStateExpr.Tuple _ args) => (KayoBody.lift (__kayo_fn_check_expr_list_parity args)) | (KStateExpr.Struct _ fs) => (KayoBody.lift (__kayo_fn_check_field_inits_parity fs)) | (KStateExpr.If (KCondExpr.Wrap c) a b) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_expr_parity c)); KayoBody.err __k_tr_0); (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_check_state_expr_parity a)); KayoBody.err __k_tr_2); ((__kayo_req_check_state_expr_parity b)))) | (KStateExpr.Match (KCondExpr.Wrap scr) arms) => (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_check_expr_parity scr)); KayoBody.err __k_tr_4); ((__kayo_req_check_state_match_arms_parity arms)))) : KayoBody kayo_check_state_expr_parityIn kayo_check_state_expr_parityOut String (Except String Unit)) Except.error
def __kayo_body_check_state_match_arms_parity (arms : (List KStateMatchArm)) : KayoBody kayo_check_state_expr_parityIn kayo_check_state_expr_parityOut Empty (Except String Unit) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok ())) | ((KStateMatchArm.Arm _ se) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_check_state_expr_parity se)); KayoBody.err __k_tr_0); ((__kayo_req_check_state_match_arms_parity rest)))) : KayoBody kayo_check_state_expr_parityIn kayo_check_state_expr_parityOut String (Except String Unit)) Except.error
def kayo_check_state_expr_parity_body : kayo_check_state_expr_parityIn → KayoBody kayo_check_state_expr_parityIn kayo_check_state_expr_parityOut Empty kayo_check_state_expr_parityOut
  | .call_check_state_expr_parity se => do let v ← __kayo_body_check_state_expr_parity se; pure (.ret_check_state_expr_parity v)
  | .call_check_state_match_arms_parity arms => do let v ← __kayo_body_check_state_match_arms_parity arms; pure (.ret_check_state_match_arms_parity v)
def kayo_check_state_expr_parity_step (r : kayo_check_state_expr_parityIn → Outcome kayo_check_state_expr_parityOut) (s : kayo_check_state_expr_parityIn) := (kayo_check_state_expr_parity_body s).run r
theorem kayo_check_state_expr_parity_fuel_mono : FuelMono (runFuel kayo_check_state_expr_parity_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_state_expr_parity_body)
theorem kayo_check_state_expr_parity_step_eq (__r : kayo_check_state_expr_parityIn → Outcome kayo_check_state_expr_parityOut) (se : KStateExpr) :
    kayo_check_state_expr_parity_step __r (.call_check_state_expr_parity se) =
      KayoProg.run (do let v ← __kayo_body_check_state_expr_parity se; pure (.ret_check_state_expr_parity v)) __r := rfl
abbrev kayo_check_state_match_arms_parityIn := kayo_check_state_expr_parityIn
abbrev kayo_check_state_match_arms_parityOut := kayo_check_state_expr_parityOut
abbrev kayo_check_state_match_arms_parity_step := kayo_check_state_expr_parity_step
theorem kayo_check_state_match_arms_parity_fuel_mono : FuelMono (runFuel kayo_check_state_match_arms_parity_step) := kayo_check_state_expr_parity_fuel_mono
theorem kayo_check_state_match_arms_parity_step_eq (__r : kayo_check_state_expr_parityIn → Outcome kayo_check_state_expr_parityOut) (arms : (List KStateMatchArm)) :
    kayo_check_state_match_arms_parity_step __r (.call_check_state_match_arms_parity arms) =
      KayoProg.run (do let v ← __kayo_body_check_state_match_arms_parity arms; pure (.ret_check_state_match_arms_parity v)) __r := rfl
def __kayo_fn_check_state_expr_parity_fuel (fuel : Nat) (se : KStateExpr) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_state_expr_parity_step fuel (.call_check_state_expr_parity se) with
  | .ret_check_state_expr_parity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_state_expr_parity := @__kayo_fn_check_state_expr_parity_fuel
def __kayo_fn_check_state_expr_parity (se : KStateExpr) : Outcome (Except String Unit) := __kayo_fn_check_state_expr_parity_fuel defaultFuel se
def __kayo_fn_check_state_match_arms_parity_fuel (fuel : Nat) (arms : (List KStateMatchArm)) : Outcome (Except String Unit) := do
  match ← runFuel kayo_check_state_expr_parity_step fuel (.call_check_state_match_arms_parity arms) with
  | .ret_check_state_match_arms_parity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_state_match_arms_parity := @__kayo_fn_check_state_match_arms_parity_fuel
def __kayo_fn_check_state_match_arms_parity (arms : (List KStateMatchArm)) : Outcome (Except String Unit) := __kayo_fn_check_state_match_arms_parity_fuel defaultFuel arms
end
def __kayo_fn_check_tapes_arity (ts : (List KTapeDecl)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match ts with | [] => (pure (Except.ok ())) | ((KTapeDecl.Rw _ t) :: rest) | ((KTapeDecl.Ro _ t) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_builtin_type_arities [t])); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_tapes_arity rest))) | ((KTapeDecl.Spread _) :: rest) => (KayoBody.lift (__kayo_fn_check_tapes_arity rest))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_variants_arity (vs : (List KVariantDecl)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match vs with | [] => (pure (Except.ok ())) | (v :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (match v with | (KVariantDecl.Unit _) | (KVariantDecl.TermUnit _) => (pure (Except.ok ())) | (KVariantDecl.Tuple _ ts) | (KVariantDecl.TermTuple _ ts) => (KayoBody.lift (__kayo_fn_check_builtin_type_arities (__kayo_fn_type_list_vec ts))) | (KVariantDecl.Struct _ fs) | (KVariantDecl.TermStruct _ fs) => (KayoBody.lift (__kayo_fn_check_fields_arity fs))); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_variants_arity rest)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_machine_items_parity (mitems : (List KMachineItem)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match mitems with | [] => (pure (Except.ok ())) | (mi :: rest) => (do let __k_lv_18 ← (do let __k_tr_0 ← (match mi with | (KMachineItem.Tapes ts) => (KayoBody.lift (__kayo_fn_check_tapes_arity ts)) | (KMachineItem.States vs) => (KayoBody.lift (__kayo_fn_check_variants_arity vs)) | (KMachineItem.Rule (KRuleDecl.Pure _ opt_ps opt_rt expr)) => (let __k_scrut_1 := (opt_ps, (opt_rt, expr)); (match __k_scrut_1 with | (Option.none, (Option.none, (KExpr.Var _))) => (pure (Except.ok ())) | (Option.none, (_, _)) => (pure (Except.error "parse-error")) | ((Option.some _), (_, _)) => (do let __k_lv_4 ← (do let __k_tr_2 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_rule_params_vec opt_ps)); KayoBody.lift (__kayo_fn_check_params_arity __k_arg_3)); KayoBody.err __k_tr_2); (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_check_opt_type_arity opt_rt)); KayoBody.err __k_tr_5); (KayoBody.lift (__kayo_fn_check_expr_parity expr)))))) | (KMachineItem.Rule (KRuleDecl.Rule _ opt_ps opt_rt rbody opt_wh)) => (do let __k_lv_9 ← (do let __k_tr_7 ← (do let __k_arg_8 ← (KayoLift.kLift (__kayo_fn_rule_params_vec opt_ps)); KayoBody.lift (__kayo_fn_check_params_arity __k_arg_8)); KayoBody.err __k_tr_7); (do let __k_lv_11 ← (do let __k_tr_10 ← (KayoBody.lift (__kayo_fn_check_opt_type_arity opt_rt)); KayoBody.err __k_tr_10); (do let __k_lv_14 ← (do let __k_tr_12 ← (do let __k_scrut_13 ← (KayoLift.kLift (__kayo_fn_rule_body_trans rbody)); (match __k_scrut_13 with | (Option.some (_, to_e)) => (KayoBody.lift (__kayo_fn_check_state_expr_parity to_e)) | Option.none => (pure (Except.ok ())))); KayoBody.err __k_tr_12); (do let __k_lv_17 ← (do let __k_tr_15 ← (do let __k_arg_16 ← (KayoLift.kLift (__kayo_fn_rule_body_diffs rbody)); KayoBody.lift (__kayo_fn_check_rule_diffs_parity __k_arg_16)); KayoBody.err __k_tr_15); (match opt_wh with | (Option.some wb) => (KayoBody.lift (__kayo_fn_check_block_parity wb)) | Option.none => (pure (Except.ok ())))))))); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_machine_items_parity rest)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_refine_field_names (fs : (List KRefineField)) : KayoRes (Except String Unit) :=
  (do let __k_lv_4 ← (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_3 ← (match f with | (KRefineField.Map _) => (pure "map") | (KRefineField.Observes _) => (pure "observes") | (KRefineField.AllowUndef _) => (pure "allow_undef") | (KRefineField.Crash _) => (pure "crash")); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); (let names := __k_lv_4; (do let __k_lv_14 ← (do let __k_fl_5 ← (pure fs); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun ok f => (if ok then (match f with | (KRefineField.Crash cs) => (do let __k_lv_11 ← (do let __k_fl_7 ← (pure (__kayo_fn_crash_fields_vec cs)); let __k_fi_8 ← (pure ([] : List String)); __k_fl_7.foldlM (fun __fold_acc_2 __fold_el_3 => (let c := __fold_el_3; (do let __k_e_10 ← (match c with | (KCrashField.Persist _) => (pure "persist") | (KCrashField.Faults _) => (pure "faults") | (KCrashField.Barrier _) => (pure "barrier") | (KCrashField.Reboot _) => (pure "reboot")); pure (__fold_acc_2 ++ [__k_e_10])))) __k_fi_8); (let keys := __k_lv_11; (do let __k_sc_12 ← (KayoLift.kLift (__kayo_fn_list_contains_str keys "persist")); if __k_sc_12 then (do let __k_nb_13 ← (KayoLift.kLift (__kayo_fn_has_dup_str keys (KayoSet.empty : KayoSet String))); pure (!__k_nb_13)) else pure false))) | _ => (pure true)) else pure false)) __k_fi_6); (let crash_ok := __k_lv_14; (do let __k_if_16 ← (if crash_ok then (do let __k_nb_15 ← (KayoLift.kLift (__kayo_fn_has_dup_str names (KayoSet.empty : KayoSet String))); pure (!__k_nb_15)) else pure false); if __k_if_16 then (pure (Except.ok ())) else (pure (Except.error "parse-error")))))))
def __kayo_fn_check_refine_fields_parity (fs : (List KRefineField)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match fs with | [] => (pure (Except.ok ())) | ((KRefineField.Map e) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_expr_parity e)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_refine_fields_parity rest))) | (_ :: rest) => (KayoBody.lift (__kayo_fn_check_refine_fields_parity rest))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_tokens_arity (ts : (List KTokenDecl)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match ts with | [] => (pure (Except.ok ())) | ((KTokenDecl.Token _ _ opt_ty _) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_opt_type_arity opt_ty)); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_tokens_arity rest))) | ((KTokenDecl.Spread _) :: rest) => (KayoBody.lift (__kayo_fn_check_tokens_arity rest))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_bound_types (gps : (List KGenericParam)) : (List KType) :=
  Id.run ((do let __k_fl_0 ← (pure gps); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun acc p => (match p with | (KGenericParam.Bound _ b) => (pure (acc ++ [b])) | (KGenericParam.RefBound _ i s) => (pure (acc ++ [i, s])) | _ => (pure acc))) __k_fi_1) : Id (List KType))
@[expose] def __kayo_fn_check_top_items_parity (items : (List KTopItem)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match items with | [] => (pure (Except.ok ())) | (it :: rest) => (do let __k_lv_3 ← (do let __k_tr_0 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_top_item_generics it)); pure (__kayo_fn_v2_bound_types __k_arg_1)); KayoBody.lift (__kayo_fn_check_builtin_type_arities __k_arg_2)); KayoBody.err __k_tr_0); (do let __k_lv_42 ← (do let __k_tr_4 ← (match it with | (KTopItem.Const _ ty val) => (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_check_builtin_type_arities [ty])); KayoBody.err __k_tr_5); (KayoBody.lift (__kayo_fn_check_expr_parity val))) | (KTopItem.Struct _ _ fs) | (KTopItem.LinearStruct _ _ fs) | (KTopItem.AffineStruct _ _ fs) => (KayoBody.lift (__kayo_fn_check_fields_arity fs)) | (KTopItem.Enum _ _ vs) => (do let __k_lv_12 ← (do let __k_tr_7 ← (do let __k_fl_8 ← (pure vs); let __k_fi_9 ← (pure (Except.ok ())); __k_fl_8.foldlM (fun prev v => (do let __k_lv_11 ← (do let __k_tr_10 ← (pure prev); KayoBody.err __k_tr_10); (match v with | (KVariantDecl.TermUnit _) | (KVariantDecl.TermTuple _ _) | (KVariantDecl.TermStruct _ _) => (pure (Except.error "parse-error")) | _ => (pure (Except.ok ()))))) __k_fi_9); KayoBody.err __k_tr_7); (KayoBody.lift (__kayo_fn_check_variants_arity vs))) | (KTopItem.Fn (KFnDecl.Fn attrs _ _ ps rt req body)) | (KTopItem.Fn (KFnDecl.PartialFn attrs _ _ ps rt req body)) | (KTopItem.Fn (KFnDecl.TransparentFn attrs _ _ ps rt req body)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn attrs _ _ ps rt req body)) => (do let __k_lv_14 ← (do let __k_tr_13 ← (match attrs with | [] => (pure (Except.ok ())) | [(KAttr.Decreases e)] => (KayoBody.lift (__kayo_fn_check_expr_parity e)) | _ => (pure (Except.error "parse-error"))); KayoBody.err __k_tr_13); (do let __k_lv_16 ← (do let __k_tr_15 ← (KayoBody.lift (__kayo_fn_check_params_arity ps)); KayoBody.err __k_tr_15); (do let __k_lv_18 ← (do let __k_tr_17 ← (KayoBody.lift (__kayo_fn_check_builtin_type_arities [rt])); KayoBody.err __k_tr_17); (do let __k_lv_20 ← (do let __k_tr_19 ← (match req with | (Option.some r) => (KayoBody.lift (__kayo_fn_check_expr_parity r)) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_19); (KayoBody.lift (__kayo_fn_check_block_parity body)))))) | (KTopItem.TapesGroup _ ts) => (KayoBody.lift (__kayo_fn_check_tapes_arity ts)) | (KTopItem.Machine md) => (do let __k_lv_24 ← (do let __k_tr_21 ← (do let __k_arg_23 ← (do let __k_fb_22 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); pure (__k_fb_22).snd); KayoBody.lift (__kayo_fn_check_builtin_type_arities __k_arg_23)); KayoBody.err __k_tr_21); (do let __k_lv_25 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); (let __k_p1_28 := (__k_lv_25).1; let __k_p2_29 := (__k_lv_25).2; (let opt_emits := __k_p1_28; (let mitems := __k_p2_29; (do let __k_lv_27 ← (do let __k_tr_26 ← (KayoBody.lift (__kayo_fn_check_opt_type_arity opt_emits)); KayoBody.err __k_tr_26); (KayoBody.lift (__kayo_fn_check_machine_items_parity mitems)))))))) | (KTopItem.Effect _ _ hs) => (KayoBody.lift (__kayo_fn_check_hook_items_parity hs)) | (KTopItem.Law ld) => (KayoBody.lift (__kayo_fn_check_law_parity ld)) | (KTopItem.Abi _ _ xs) => (KayoBody.lift (__kayo_fn_check_abi_items_parity xs)) | (KTopItem.LawGroup _ _ ls) => (do let __k_fl_30 ← (pure ls); let __k_fi_31 ← (pure (Except.ok ())); __k_fl_30.foldlM (fun prev ld => (do let __k_lv_33 ← (do let __k_tr_32 ← (pure prev); KayoBody.err __k_tr_32); (KayoBody.lift (__kayo_fn_check_law_parity ld)))) __k_fi_31) | (KTopItem.Relation _ _ ps) => (KayoBody.lift (__kayo_fn_check_params_arity ps)) | (KTopItem.Refinement _ _ impl_ty spec_ty fs _) => (do let __k_lv_35 ← (do let __k_tr_34 ← (KayoBody.lift (__kayo_fn_check_builtin_type_arities [impl_ty, spec_ty])); KayoBody.err __k_tr_34); (do let __k_lv_37 ← (do let __k_tr_36 ← (KayoLift.kLift (__kayo_fn_check_refine_field_names fs)); KayoBody.err __k_tr_36); (KayoBody.lift (__kayo_fn_check_refine_fields_parity fs)))) | (KTopItem.Mapping _ src_ty dst_ty _) => (KayoBody.lift (__kayo_fn_check_builtin_type_arities [src_ty, dst_ty])) | (KTopItem.TokensGroup _ ts) => (KayoBody.lift (__kayo_fn_check_tokens_arity ts)) | (KTopItem.Grammar _ _ _ ds) => (KayoBody.lift (__kayo_fn_check_grammar_items_parity ds false)) | (KTopItem.Query _ ps rt body) => (do let __k_lv_39 ← (do let __k_tr_38 ← (KayoBody.lift (__kayo_fn_check_params_arity ps)); KayoBody.err __k_tr_38); (do let __k_lv_41 ← (do let __k_tr_40 ← (KayoBody.lift (__kayo_fn_check_builtin_type_arities [rt])); KayoBody.err __k_tr_40); (KayoBody.lift (__kayo_fn_check_block_parity body)))) | _ => (pure (Except.ok ()))); KayoBody.err __k_tr_4); (KayoBody.lift (__kayo_fn_check_top_items_parity rest))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_parse_parity (prog : KProgram) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (pure prog); (match __k_lv_0 with | KProgram.Program __k_cv_4 __k_cv_5 => (let items := __k_cv_4; (let tests := __k_cv_5; (do let __k_lv_3 ← (do let __k_tr_1 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_strip_pub items)); KayoBody.lift (__kayo_fn_check_top_items_parity __k_arg_2)); KayoBody.err __k_tr_1); (KayoBody.lift (__kayo_fn_check_tests_parity tests))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] section
inductive kayo_check_tapes_spreads_structuralIn where
  | call_check_tapes_spreads_structural (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String))
inductive kayo_check_tapes_spreads_structuralOut where
  | ret_check_tapes_spreads_structural : (Except String (KayoSet String)) → kayo_check_tapes_spreads_structuralOut
abbrev __kayo_req_check_tapes_spreads_structural {ε : Type} (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) : KayoBody kayo_check_tapes_spreads_structuralIn kayo_check_tapes_spreads_structuralOut ε (Except String (KayoSet String)) :=
  KayoBody.bind (KayoBody.request (.call_check_tapes_spreads_structural ts env seen_tapes seen_names visiting)) fun
    | .ret_check_tapes_spreads_structural v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_check_tapes_spreads_structural (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) : KayoBody kayo_check_tapes_spreads_structuralIn kayo_check_tapes_spreads_structuralOut Empty (Except String (KayoSet String)) :=
  KayoBody.finish ((match ts with | [] => (pure (Except.ok seen_names)) | ((KTapeDecl.Spread g) :: rest) => (if (KayoMap.contains (env).private_items (KayoConcat.kConcat "tapes:" g)) then (pure (Except.error "private-import")) else (if (!(KayoSet.contains seen_tapes g)) then (pure (Except.error "unknown-tapes-group")) else (if (KayoSet.contains visiting g) then ((__kayo_req_check_tapes_spreads_structural rest env seen_tapes seen_names visiting)) else (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_check_tapes_spreads_structural (KayoMap.getOr (env).tapes_groups g ([] : List KTapeDecl)) env seen_tapes seen_names (KayoSet.insert visiting g))); KayoBody.err __k_tr_0); (let names2 := __k_lv_1; ((__kayo_req_check_tapes_spreads_structural rest env seen_tapes names2 visiting))))))) | ((KTapeDecl.Rw n _) :: rest) | ((KTapeDecl.Ro n _) :: rest) => (if (KayoSet.contains seen_names n) then (pure (Except.error "duplicate-tape")) else ((__kayo_req_check_tapes_spreads_structural rest env seen_tapes (KayoSet.insert seen_names n) visiting)))) : KayoBody kayo_check_tapes_spreads_structuralIn kayo_check_tapes_spreads_structuralOut String (Except String (KayoSet String))) Except.error
def kayo_check_tapes_spreads_structural_body : kayo_check_tapes_spreads_structuralIn → KayoBody kayo_check_tapes_spreads_structuralIn kayo_check_tapes_spreads_structuralOut Empty kayo_check_tapes_spreads_structuralOut
  | .call_check_tapes_spreads_structural ts env seen_tapes seen_names visiting => do let v ← __kayo_body_check_tapes_spreads_structural ts env seen_tapes seen_names visiting; pure (.ret_check_tapes_spreads_structural v)
def kayo_check_tapes_spreads_structural_step (r : kayo_check_tapes_spreads_structuralIn → Outcome kayo_check_tapes_spreads_structuralOut) (s : kayo_check_tapes_spreads_structuralIn) := (kayo_check_tapes_spreads_structural_body s).run r
theorem kayo_check_tapes_spreads_structural_fuel_mono : FuelMono (runFuel kayo_check_tapes_spreads_structural_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_tapes_spreads_structural_body)
def __kayo_fn_check_tapes_spreads_structural_fuel (fuel : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) : Outcome (Except String (KayoSet String)) := do
  match ← runFuel kayo_check_tapes_spreads_structural_step fuel (.call_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) with
  | .ret_check_tapes_spreads_structural v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_tapes_spreads_structural := @__kayo_fn_check_tapes_spreads_structural_fuel
def __kayo_fn_check_tapes_spreads_structural (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) : Outcome (Except String (KayoSet String)) := __kayo_fn_check_tapes_spreads_structural_fuel defaultFuel ts env seen_tapes seen_names visiting
end
def __kayo_fn_check_machine_tapes_structural (mitems : (List KMachineItem)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match mitems with | [] => (pure (Except.ok ())) | ((KMachineItem.Tapes ts) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_tapes_spreads_structural ts env seen_tapes seen_names (KayoSet.empty : KayoSet String))); KayoBody.err __k_tr_0); (let names2 := __k_lv_1; (KayoBody.lift (__kayo_fn_check_machine_tapes_structural rest env seen_tapes names2)))) | (_ :: rest) => (KayoBody.lift (__kayo_fn_check_machine_tapes_structural rest env seen_tapes seen_names))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_mapping (dst : KType) (arms : (List KMappingArm)) (env : CheckEnv) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_11 ← (do let __k_tr_0 ← (do let __k_fl_1 ← (pure arms); let __k_fi_2 ← (pure (Except.ok (KayoSet.empty : KayoSet String))); __k_fl_1.foldlM (fun prev arm => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure prev); KayoBody.err __k_tr_3); (let acc := __k_lv_4; (do let __k_lv_5 ← (pure arm); (match __k_lv_5 with | KMappingArm.Arm __k_cv_9 __k_cv_10 => (let lhs := __k_cv_9; (let rhs := __k_cv_10; (do let __k_lv_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_check_patterns [lhs, rhs] env)); KayoBody.err __k_tr_6); (do let __k_arg_8 ← (match rhs with | (KPat.CtorUnit _ vn) | (KPat.CtorTuple _ vn _) | (KPat.CtorStruct _ vn _) => (pure (KayoSet.insert acc vn)) | _ => (pure acc)); pure (Except.ok __k_arg_8)))))))))) __k_fi_2); KayoBody.err __k_tr_0); (let covered := __k_lv_11; (do let __k_lv_15 ← (match dst with | (KType.Named n) => (do let __k_fl_12 ← (pure (KayoMap.getOr (env).enums n ([] : List String))); let __k_fi_13 ← (pure ([] : List String)); __k_fl_12.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (if (!(KayoSet.contains covered v)) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_13) | _ => (pure ([] : List String))); (let missed := __k_lv_15; (if (missed == ([] : List String)) then (pure (Except.ok ())) else (pure (Except.error "non-exhaustive-mapping"))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_tokens_structural (ts : (List KTokenDecl)) (env : CheckEnv) (seen_tokens : (KayoSet String)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match ts with | [] => (pure (Except.ok ())) | ((KTokenDecl.Spread g) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (if (KayoMap.contains (env).private_items (KayoConcat.kConcat "tokens:" g)) then (pure (Except.error "private-import")) else (if (!(KayoSet.contains seen_tokens g)) then (pure (Except.error "unknown-tokens-group")) else (pure (Except.ok ())))); KayoBody.err __k_tr_0); (KayoBody.lift (__kayo_fn_check_tokens_structural rest env seen_tokens))) | ((KTokenDecl.Token _ _ _ pat) :: rest) => (do let __k_lv_4 ← (do let __k_tr_2 ← (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_re_is_valid_token_regex (kayoStrUnescapeLit pat))); if __k_if_3 then (pure (Except.ok ())) else (pure (Except.error "parse-error"))); KayoBody.err __k_tr_2); (KayoBody.lift (__kayo_fn_check_tokens_structural rest env seen_tokens)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_collect_grammar_inline_tokens (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) : KayoRes (KayoSet String) :=
  (match ds with | [] => (pure acc) | (d :: rest) => (do let __k_lv_0 ← (match d with | (KGrammarItemDecl.InlineToken _ n _ _) => (pure (KayoSet.insert acc n)) | _ => (pure acc)); (let acc2 := __k_lv_0; (KayoLift.kLift (__kayo_fn_collect_grammar_inline_tokens rest acc2)))))
def __kayo_fn_collect_grammar_token_names (g_src : String) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (acc : (KayoSet String)) : KayoRes (KayoSet String) :=
  (do let __k_lv_3 ← (let __k_scrut_0 := (KayoMap.get (env).tokens_group_names g_src); (match __k_scrut_0 with | (Option.some ts) => (do let __k_fl_1 ← (pure ts); let __k_fi_2 ← (pure acc); __k_fl_1.foldlM (fun a k => (pure (KayoSet.insert a k))) __k_fi_2) | Option.none => (pure acc))); (let acc0 := __k_lv_3; (KayoLift.kLift (__kayo_fn_collect_grammar_inline_tokens ds acc0))))
def __kayo_fn_grammar_style_flags (ds : (List KGrammarItemDecl)) (has_nt : Bool) (has_top : Bool) : KayoRes (Bool × Bool) :=
  (match ds with | [] => (pure (has_nt, has_top)) | (d :: rest) => (match d with | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlock _ _)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlockSelf _)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.ParamNonTermBlock _ _ _)) => (KayoLift.kLift (__kayo_fn_grammar_style_flags rest true has_top)) | (KGrammarItemDecl.InlineToken _ _ _ _) | (KGrammarItemDecl.Format _) => (KayoLift.kLift (__kayo_fn_grammar_style_flags rest has_nt has_top)) | _ => (KayoLift.kLift (__kayo_fn_grammar_style_flags rest has_nt true))))
@[expose] def __kayo_fn_check_structural_items (items : (List KTopItem)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_tokens : (KayoSet String)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match items with | [] => (pure (Except.ok ())) | (item :: rest) => (match item with | (KTopItem.Enum _ _ vs) => (do let __k_lv_3 ← (do let __k_fl_0 ← (pure vs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (pure (__fold_acc_0 ++ [(__kayo_fn_variant_name v)])))) __k_fi_1); (let names := __k_lv_3; (do let __k_lv_6 ← (do let __k_tr_4 ← (do let __k_if_5 ← (KayoLift.kLift (__kayo_fn_has_dup_str names (KayoSet.empty : KayoSet String))); if __k_if_5 then (pure (Except.error "duplicate-enum-variant")) else (pure (Except.ok ()))); KayoBody.err __k_tr_4); (KayoBody.lift (__kayo_fn_check_structural_items rest env seen_tapes seen_tokens))))) | (KTopItem.TapesGroup n ts) => (do let __k_lv_8 ← (do let __k_tr_7 ← (KayoBody.lift (__kayo_fn_check_tapes_spreads_structural ts env seen_tapes (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String))); KayoBody.err __k_tr_7); (KayoBody.lift (__kayo_fn_check_structural_items rest env (KayoSet.insert seen_tapes n) seen_tokens))) | (KTopItem.TokensGroup n ts) => (do let __k_lv_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_check_tokens_structural ts env seen_tokens)); KayoBody.err __k_tr_9); (KayoBody.lift (__kayo_fn_check_structural_items rest env seen_tapes (KayoSet.insert seen_tokens n)))) | (KTopItem.Mapping _ _ dst arms) => (do let __k_lv_12 ← (do let __k_tr_11 ← (KayoBody.lift (__kayo_fn_check_mapping dst arms env)); KayoBody.err __k_tr_11); (KayoBody.lift (__kayo_fn_check_structural_items rest env seen_tapes seen_tokens))) | (KTopItem.Grammar _ g_src g_ast_ty ds) => (do let __k_lv_17 ← (do let __k_tr_13 ← (do let __k_if_14 ← (if (g_src == "Str") then pure true else (pure (g_src == "Bytes"))); if __k_if_14 then (pure (Except.ok ())) else (do let __k_if_15 ← (if (KayoMap.contains (env).private_items (KayoConcat.kConcat "tokens:" g_src)) then pure true else (pure (KayoMap.contains (env).private_items (KayoConcat.kConcat "machine:" g_src)))); if __k_if_15 then (pure (Except.error "private-import")) else (do let __k_if_16 ← (if (KayoSet.contains seen_tokens g_src) then pure true else (pure (KayoSet.contains (env).declared_machines g_src))); if __k_if_16 then (pure (Except.ok ())) else (pure (Except.error "unknown-tokens-group"))))); KayoBody.err __k_tr_13); (do let __k_lv_18 ← (KayoBody.lift (__kayo_fn_collect_grammar_ctors ds (KayoSet.empty : KayoSet String))); (let declared := __k_lv_18; (do let __k_lv_20 ← (do let __k_tr_19 ← (KayoBody.lift (__kayo_fn_check_grammar_prec_items ds declared)); KayoBody.err __k_tr_19); (do let __k_lv_21 ← (KayoLift.kLift (__kayo_fn_grammar_style_flags ds false false)); (let __k_p1_30 := (__k_lv_21).1; let __k_p2_31 := (__k_lv_21).2; (let has_nt := __k_p1_30; (let has_top := __k_p2_31; (do let __k_lv_27 ← (do let __k_tr_22 ← (do let __k_if_23 ← (if has_nt then (pure has_top) else pure false); if __k_if_23 then (pure (Except.error "mixed-grammar-style")) else (if has_nt then (do let __k_lv_25 ← (do let __k_tr_24 ← (KayoLift.kLift (__kayo_fn_check_grammar_nt_headers ds g_ast_ty true (KayoSet.empty : KayoSet String))); KayoBody.err __k_tr_24); (let seen_nts := __k_lv_25; (do let __k_lv_26 ← (KayoLift.kLift (__kayo_fn_collect_grammar_token_names g_src ds env (KayoSet.empty : KayoSet String))); (let tok_names := __k_lv_26; (KayoLift.kLift (__kayo_fn_check_all_nt_blocks_refs ds seen_nts tok_names)))))) else (pure (Except.ok ())))); KayoBody.err __k_tr_22); (do let __k_lv_29 ← (do let __k_tr_28 ← (KayoBody.lift (__kayo_fn_check_grammar_inline_token_regexes ds)); KayoBody.err __k_tr_28); (KayoBody.lift (__kayo_fn_check_structural_items rest env seen_tapes seen_tokens)))))))))))) | (KTopItem.Machine (KMachineDecl.Machine _ _ _ _ mitems)) | (KTopItem.Machine (KMachineDecl.Typed _ _ _ _ _ mitems)) => (do let __k_lv_33 ← (do let __k_tr_32 ← (KayoBody.lift (__kayo_fn_check_machine_tapes_structural mitems env seen_tapes (KayoSet.empty : KayoSet String))); KayoBody.err __k_tr_32); (KayoBody.lift (__kayo_fn_check_structural_items rest env seen_tapes seen_tokens))) | _ => (KayoBody.lift (__kayo_fn_check_structural_items rest env seen_tapes seen_tokens)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_collect_imported_seen (items : (List KTopItem)) (env : CheckEnv) : KayoRes CheckEnv :=
  (match items with | [] => (pure env) | ((KTopItem.TapesGroup n _) :: rest) => (KayoLift.kLift (__kayo_fn_collect_imported_seen rest ({ env with seen_tapes_groups := (KayoSet.insert (env).seen_tapes_groups n) } : CheckEnv))) | ((KTopItem.TokensGroup n _) :: rest) => (KayoLift.kLift (__kayo_fn_collect_imported_seen rest ({ env with seen_tokens_groups := (KayoSet.insert (env).seen_tokens_groups n) } : CheckEnv))) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_collect_imported_seen rest env)))
@[expose] def __kayo_fn_empty_check_env : KayoRes CheckEnv :=
  (do let __k_sf_0 ← (KayoLift.kLift (__kayo_fn_verify_env ([] : List KTopItem))); pure ({ pending := (KayoMap.empty : KayoMap String Bool), place := ({ in_world1 := false, in_rule := false, has_emits := false, hooks := (KayoSet.empty : KayoSet String) } : Place), private_items := (KayoMap.empty : KayoMap String Bool), type_params := (KayoMap.empty : KayoMap String (List String)), active_type_params := (KayoSet.empty : KayoSet String), nat_bounds := (KayoMap.empty : KayoMap String Int), typing := __k_sf_0, generics := (KayoMap.empty : KayoMap String (List KGenericParam)), fn_generics := (KayoMap.empty : KayoMap String (List KGenericParam)), struct_fields := (KayoMap.empty : KayoMap String (List KFieldDecl)), enums := (KayoMap.empty : KayoMap String (List String)), variants := (KayoMap.empty : KayoMap String (List KVariantDecl)), bound_vars := (KayoSet.empty : KayoSet String), tapes_groups := (KayoMap.empty : KayoMap String (List KTapeDecl)), seen_tapes_groups := (KayoSet.empty : KayoSet String), tokens_groups := (KayoSet.empty : KayoSet String), seen_tokens_groups := (KayoSet.empty : KayoSet String), tokens_group_names := (KayoMap.empty : KayoMap String (List String)), tokens_group_decls := (KayoMap.empty : KayoMap String (List KTokenDecl)), hooks := (KayoSet.empty : KayoSet String), queries := (KayoSet.empty : KayoSet String), declared_machines := (KayoSet.empty : KayoSet String), machine_items := (KayoMap.empty : KayoMap String (List KMachineItem)), machine_decls := (KayoMap.empty : KayoMap String KMachineDecl) } : CheckEnv))
def __kayo_fn_check_layout (name : String) (items : (List KTopItem)) (env : CheckEnv) (decls : (List (String × (List KTopItem)))) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure decls); let __k_fi_1 ← (KayoLift.kLift (__kayo_fn_empty_check_env )); __k_fl_0.foldlM (fun acc m => (if ((m).fst == name) then (pure acc) else (KayoLift.kLift (__kayo_fn_collect_imported_seen (m).snd acc)))) __k_fi_1); (let others := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_check_structural_items items env (others).seen_tapes_groups (others).seen_tokens_groups)); KayoBody.err __k_tr_3); (KayoLift.kLift (__kayo_fn_check_initial_states items))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_module_items (name : String) (mods : (List (String × KProgram))) : KayoRes (List KTopItem) :=
  (match mods with | [] => (pure ([] : List KTopItem)) | ((m, prog) :: rest) => (if (m == name) then (pure (__kayo_fn_program_items prog)) else (KayoLift.kLift (__kayo_fn_module_items name rest))))
def __kayo_fn_pub_keys_named (items : (List KTopItem)) (ids : (List String)) : KayoRes (List String) :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun keys item => (match item with | (KTopItem.Pub d) => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_top_item_name d)); (match __k_scrut_2 with | (Option.some n) => (do let __k_if_3 ← (KayoLift.kLift (__kayo_fn_list_contains_str ids n)); if __k_if_3 then (do let __k_b_4 ← (KayoLift.kLift (__kayo_fn_private_keys d)); pure (keys ++ __k_b_4)) else (pure keys)) | Option.none => (pure keys))) | _ => (pure keys))) __k_fi_1)
def __kayo_fn_first_stripped (key : String) (prefixes : (List String)) : (Option String) :=
  Id.run ((do let __k_fl_0 ← (pure prefixes); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun found p => (match found with | (Option.some _) => (pure found) | Option.none => (pure (kayoStrStripPrefix key p)))) __k_fi_1) : Id (Option String))
def __kayo_fn_scope_slot (key : String) : String :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_first_stripped key ["fn:", "query:", "law:", "relation:"]); (match __k_scrut_0 with | (Option.some n) => (pure (KayoConcat.kConcat "callable:" n)) | Option.none => (let __k_scrut_1 := (__kayo_fn_first_stripped key ["type:", "machine:", "hook:", "abi:"]); (match __k_scrut_1 with | (Option.some n) => (pure (KayoConcat.kConcat "type:" n)) | Option.none => (pure key))))) : Id String)
def __kayo_fn_check_scope_slots (name : String) (items : (List KTopItem)) (mods : (List (String × KProgram))) : KayoRes (Except String Unit) :=
  kayoFinishErr ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String String)); __k_fl_0.foldlM (fun acc it => (do let __k_fl_2 ← (KayoLift.kLift (__kayo_fn_private_keys it)); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun a k => (pure (KayoMap.insert a (__kayo_fn_scope_slot k) name))) __k_fi_3)) __k_fi_1); (let own := __k_lv_4; (do let __k_lv_17 ← (do let __k_tr_5 ← (do let __k_fl_6 ← (pure items); let __k_fi_7 ← (pure (Except.ok own)); __k_fl_6.foldlM (fun prev it => (do let __k_lv_9 ← (do let __k_tr_8 ← (pure prev); kayoUnwrapErr __k_tr_8); (let bound := __k_lv_9; (match it with | (KTopItem.Import m ids) => (do let __k_fl_10 ← (do let __k_arg_12 ← (KayoLift.kLift (__kayo_fn_module_items m mods)); KayoLift.kLift (__kayo_fn_pub_keys_named __k_arg_12 (__kayo_fn_id_list_vec ids))); let __k_fi_11 ← (pure (Except.ok bound)); __k_fl_10.foldlM (fun p k => (do let __k_lv_14 ← (do let __k_tr_13 ← (pure p); kayoUnwrapErr __k_tr_13); (let b := __k_lv_14; (let slot := (__kayo_fn_scope_slot k); (let __k_scrut_16 := (KayoMap.get b slot); (match __k_scrut_16 with | (Option.some origin) => (if (origin == m) then (pure (Except.ok b)) else (pure (Except.error "duplicate-declaration"))) | Option.none => (pure (Except.ok (KayoMap.insert b slot m))))))))) __k_fi_11) | _ => (pure (Except.ok bound)))))) __k_fi_7); kayoUnwrapErr __k_tr_5); (pure (Except.ok ()))))) : KayoErr String (Except String Unit))
def __kayo_fn_check_types (decls : (List KTopItem)) (env : CheckEnv) (prog : KProgram) : Outcome (Except String KChecked) :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_verify_env decls)); (let typing := __k_lv_0; (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_check_elaborated typing env prog)); (match __k_scrut_1 with | (Except.error "unsupported-operation") => (do let __k_scrut_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_recovery_env typing prog)); KayoBody.lift (__kayo_fn_check_elaborated __k_arg_2 env prog)); (match __k_scrut_3 with | (Except.ok _) | (Except.error "unsupported-operation") => (pure (Except.error "type-mismatch")) | refused => (pure refused))) | done => (pure done))))) : KayoBody Unit Unit Empty (Except String KChecked)).run (fun _ => .timeout)
@[expose] section
inductive kayo_v2_requal_typeIn where
  | call_v2_requal_type (t : KType) (ren : (KayoMap String String))
  | call_v2_requal_types (ts : KTypeList) (ren : (KayoMap String String))
inductive kayo_v2_requal_typeOut where
  | ret_v2_requal_type : KType → kayo_v2_requal_typeOut
  | ret_v2_requal_types : KTypeList → kayo_v2_requal_typeOut
abbrev __kayo_req_v2_requal_type {ε : Type} (t : KType) (ren : (KayoMap String String)) : KayoBody kayo_v2_requal_typeIn kayo_v2_requal_typeOut ε KType :=
  KayoBody.bind (KayoBody.request (.call_v2_requal_type t ren)) fun
    | .ret_v2_requal_type v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_v2_requal_types {ε : Type} (ts : KTypeList) (ren : (KayoMap String String)) : KayoBody kayo_v2_requal_typeIn kayo_v2_requal_typeOut ε KTypeList :=
  KayoBody.bind (KayoBody.request (.call_v2_requal_types ts ren)) fun
    | .ret_v2_requal_types v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_requal_type (t : KType) (ren : (KayoMap String String)) : KayoBody kayo_v2_requal_typeIn kayo_v2_requal_typeOut Empty KType :=
  (match t with | (KType.Named n) => (pure (KType.Named (KayoMap.getOr ren n n))) | (KType.Generic n ts) => (do let __k_ca_0 ← ((__kayo_req_v2_requal_types ts ren)); pure (KType.Generic (KayoMap.getOr ren n n) __k_ca_0)) | (KType.Tuple a ts) => (do let __k_ca_1 ← ((__kayo_req_v2_requal_type a ren)); let __k_ca_2 ← ((__kayo_req_v2_requal_types ts ren)); pure (KType.Tuple __k_ca_1 __k_ca_2)) | (KType.MachineStep a) => (do let __k_ca_3 ← ((__kayo_req_v2_requal_type a ren)); pure (KType.MachineStep __k_ca_3)) | (KType.MachineTapes a) => (do let __k_ca_4 ← ((__kayo_req_v2_requal_type a ren)); pure (KType.MachineTapes __k_ca_4)) | (KType.MachineStates a ss) => (do let __k_ca_5 ← ((__kayo_req_v2_requal_type a ren)); pure (KType.MachineStates __k_ca_5 ss)) | _ => (KayoBody.lift (__kayo_fn_v2_normal_type t)))
def __kayo_body_v2_requal_types (ts : KTypeList) (ren : (KayoMap String String)) : KayoBody kayo_v2_requal_typeIn kayo_v2_requal_typeOut Empty KTypeList :=
  (match ts with | (KTypeList.Nil ) => (pure KTypeList.Nil) | (KTypeList.Single a) => (do let __k_ca_0 ← ((__kayo_req_v2_requal_type a ren)); pure (KTypeList.Single __k_ca_0)) | (KTypeList.Cons a (KTypeList.Nil )) => (do let __k_ca_1 ← ((__kayo_req_v2_requal_type a ren)); pure (KTypeList.Single __k_ca_1)) | (KTypeList.Cons a rest) => (do let __k_ca_2 ← ((__kayo_req_v2_requal_type a ren)); let __k_ca_3 ← ((__kayo_req_v2_requal_types rest ren)); pure (KTypeList.Cons __k_ca_2 __k_ca_3)))
def kayo_v2_requal_type_body : kayo_v2_requal_typeIn → KayoBody kayo_v2_requal_typeIn kayo_v2_requal_typeOut Empty kayo_v2_requal_typeOut
  | .call_v2_requal_type t ren => do let v ← __kayo_body_v2_requal_type t ren; pure (.ret_v2_requal_type v)
  | .call_v2_requal_types ts ren => do let v ← __kayo_body_v2_requal_types ts ren; pure (.ret_v2_requal_types v)
def kayo_v2_requal_type_step (r : kayo_v2_requal_typeIn → Outcome kayo_v2_requal_typeOut) (s : kayo_v2_requal_typeIn) := (kayo_v2_requal_type_body s).run r
theorem kayo_v2_requal_type_fuel_mono : FuelMono (runFuel kayo_v2_requal_type_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_requal_type_body)
theorem kayo_v2_requal_type_step_eq (__r : kayo_v2_requal_typeIn → Outcome kayo_v2_requal_typeOut) (t : KType) (ren : (KayoMap String String)) :
    kayo_v2_requal_type_step __r (.call_v2_requal_type t ren) =
      KayoProg.run (do let v ← __kayo_body_v2_requal_type t ren; pure (.ret_v2_requal_type v)) __r := rfl
abbrev kayo_v2_requal_typesIn := kayo_v2_requal_typeIn
abbrev kayo_v2_requal_typesOut := kayo_v2_requal_typeOut
abbrev kayo_v2_requal_types_step := kayo_v2_requal_type_step
theorem kayo_v2_requal_types_fuel_mono : FuelMono (runFuel kayo_v2_requal_types_step) := kayo_v2_requal_type_fuel_mono
theorem kayo_v2_requal_types_step_eq (__r : kayo_v2_requal_typeIn → Outcome kayo_v2_requal_typeOut) (ts : KTypeList) (ren : (KayoMap String String)) :
    kayo_v2_requal_types_step __r (.call_v2_requal_types ts ren) =
      KayoProg.run (do let v ← __kayo_body_v2_requal_types ts ren; pure (.ret_v2_requal_types v)) __r := rfl
def __kayo_fn_v2_requal_type_fuel (fuel : Nat) (t : KType) (ren : (KayoMap String String)) : Outcome KType := do
  match ← runFuel kayo_v2_requal_type_step fuel (.call_v2_requal_type t ren) with
  | .ret_v2_requal_type v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_requal_type := @__kayo_fn_v2_requal_type_fuel
def __kayo_fn_v2_requal_type (t : KType) (ren : (KayoMap String String)) : Outcome KType := __kayo_fn_v2_requal_type_fuel defaultFuel t ren
def __kayo_fn_v2_requal_types_fuel (fuel : Nat) (ts : KTypeList) (ren : (KayoMap String String)) : Outcome KTypeList := do
  match ← runFuel kayo_v2_requal_type_step fuel (.call_v2_requal_types ts ren) with
  | .ret_v2_requal_types v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_requal_types := @__kayo_fn_v2_requal_types_fuel
def __kayo_fn_v2_requal_types (ts : KTypeList) (ren : (KayoMap String String)) : Outcome KTypeList := __kayo_fn_v2_requal_types_fuel defaultFuel ts ren
end
def __kayo_fn_v2_requal_fields (fs : (List KFieldDecl)) (ren : (KayoMap String String)) : Outcome (List KFieldDecl) :=
  ((do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List KFieldDecl)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_4 ← (match f with | (KFieldDecl.Field n t) => (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_v2_requal_type t ren)); pure (KFieldDecl.Field n __k_ca_3))); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1) : KayoBody Unit Unit Empty (List KFieldDecl)).run (fun _ => .timeout)
def __kayo_fn_v2_requal_param (p : KGenericParam) (ren : (KayoMap String String)) : Outcome KGenericParam :=
  ((match p with | (KGenericParam.Bound n b) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_v2_requal_type b ren)); pure (KGenericParam.Bound n __k_ca_0)) | (KGenericParam.RefBound n a b) => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_v2_requal_type a ren)); let __k_ca_2 ← (KayoBody.lift (__kayo_fn_v2_requal_type b ren)); pure (KGenericParam.RefBound n __k_ca_1 __k_ca_2)) | _ => (pure p)) : KayoBody Unit Unit Empty KGenericParam).run (fun _ => .timeout)
def __kayo_fn_v2_requal_param_list (ps : KGenericParamList) (ren : (KayoMap String String)) : Outcome KGenericParamList :=
  ((match ps with | (KGenericParamList.Single p) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_v2_requal_param p ren)); pure (KGenericParamList.Single __k_ca_0)) | (KGenericParamList.Cons p rest) => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_v2_requal_param p ren)); let __k_ca_2 ← (KayoBody.lift (__kayo_fn_v2_requal_param_list rest ren)); pure (KGenericParamList.Cons __k_ca_1 __k_ca_2))) : KayoBody Unit Unit Empty KGenericParamList).run (fun _ => .timeout)
termination_by structural ps
def __kayo_fn_v2_unbind (ren : (KayoMap String String)) (names : (List String)) : (KayoMap String String) :=
  Id.run ((do let __k_fl_0 ← (pure names); let __k_fi_1 ← (pure ren); __k_fl_0.foldlM (fun m n => (pure (KayoMap.remove m n))) __k_fi_1) : Id (KayoMap String String))
def __kayo_fn_v2_requal_generics (g : KGenericParams) (ren : (KayoMap String String)) : Outcome KGenericParams :=
  ((match g with | (KGenericParams.Some ps) => (do let __k_ca_2 ← (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_param_list ps))); pure (__kayo_fn_v2_unbind ren __k_arg_0)); KayoBody.lift (__kayo_fn_v2_requal_param_list ps __k_arg_1)); pure (KGenericParams.Some __k_ca_2)) | (KGenericParams.None ) => (pure g)) : KayoBody Unit Unit Empty KGenericParams).run (fun _ => .timeout)
def __kayo_fn_v2_requal_params (ps : (List KParam)) (ren : (KayoMap String String)) : Outcome (List KParam) :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List KParam)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_4 ← (match p with | (KParam.Param n t) => (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_v2_requal_type t ren)); pure (KParam.Param n __k_ca_3))); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1) : KayoBody Unit Unit Empty (List KParam)).run (fun _ => .timeout)
def __kayo_fn_v2_requal_variants (vs : (List KVariantDecl)) (ren : (KayoMap String String)) : Outcome (List KVariantDecl) :=
  ((do let __k_fl_0 ← (pure vs); let __k_fi_1 ← (pure ([] : List KVariantDecl)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (do let __k_e_7 ← (match v with | (KVariantDecl.Tuple n ts) => (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_v2_requal_types ts ren)); pure (KVariantDecl.Tuple n __k_ca_3)) | (KVariantDecl.Struct n fs) => (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_v2_requal_fields fs ren)); pure (KVariantDecl.Struct n __k_ca_4)) | (KVariantDecl.TermTuple n ts) => (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_v2_requal_types ts ren)); pure (KVariantDecl.TermTuple n __k_ca_5)) | (KVariantDecl.TermStruct n fs) => (do let __k_ca_6 ← (KayoBody.lift (__kayo_fn_v2_requal_fields fs ren)); pure (KVariantDecl.TermStruct n __k_ca_6)) | _ => (pure v)); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_1) : KayoBody Unit Unit Empty (List KVariantDecl)).run (fun _ => .timeout)
def __kayo_fn_v2_requal_machine_items (mitems : (List KMachineItem)) (ren : (KayoMap String String)) : Outcome (List KMachineItem) :=
  ((do let __k_fl_0 ← (pure mitems); let __k_fi_1 ← (pure ([] : List KMachineItem)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let mi := __fold_el_1; (do let __k_e_21 ← (match mi with | (KMachineItem.Tapes ts) => (do let __k_ca_9 ← (do let __k_fl_3 ← (pure ts); let __k_fi_4 ← (pure ([] : List KTapeDecl)); __k_fl_3.foldlM (fun __fold_acc_2 __fold_el_3 => (let t := __fold_el_3; (do let __k_e_8 ← (match t with | (KTapeDecl.Rw n ty) => (do let __k_ca_6 ← (KayoBody.lift (__kayo_fn_v2_requal_type ty ren)); pure (KTapeDecl.Rw n __k_ca_6)) | (KTapeDecl.Ro n ty) => (do let __k_ca_7 ← (KayoBody.lift (__kayo_fn_v2_requal_type ty ren)); pure (KTapeDecl.Ro n __k_ca_7)) | (KTapeDecl.Spread g) => (pure (KTapeDecl.Spread g))); pure (__fold_acc_2 ++ [__k_e_8])))) __k_fi_4); pure (KMachineItem.Tapes __k_ca_9)) | (KMachineItem.States vs) => (do let __k_ca_10 ← (KayoBody.lift (__kayo_fn_v2_requal_variants vs ren)); pure (KMachineItem.States __k_ca_10)) | (KMachineItem.Rule (KRuleDecl.Rule n ops oret body wh)) => (do let __k_lv_13 ← (match ops with | (Option.some (KOptRuleParams.Params xs)) => (do let __k_arg_12 ← (do let __k_ca_11 ← (KayoBody.lift (__kayo_fn_v2_requal_params xs ren)); pure (KOptRuleParams.Params __k_ca_11)); pure (Option.some __k_arg_12)) | Option.none => (pure Option.none)); (let ps := __k_lv_13; (do let __k_lv_15 ← (match oret with | (Option.some t) => (do let __k_arg_14 ← (KayoBody.lift (__kayo_fn_v2_requal_type t ren)); pure (Option.some __k_arg_14)) | Option.none => (pure Option.none)); (let rt := __k_lv_15; (pure (KMachineItem.Rule (KRuleDecl.Rule n ps rt body wh))))))) | (KMachineItem.Rule (KRuleDecl.Pure n ops oret expr)) => (do let __k_lv_18 ← (match ops with | (Option.some (KOptRuleParams.Params xs)) => (do let __k_arg_17 ← (do let __k_ca_16 ← (KayoBody.lift (__kayo_fn_v2_requal_params xs ren)); pure (KOptRuleParams.Params __k_ca_16)); pure (Option.some __k_arg_17)) | Option.none => (pure Option.none)); (let ps := __k_lv_18; (do let __k_lv_20 ← (match oret with | (Option.some t) => (do let __k_arg_19 ← (KayoBody.lift (__kayo_fn_v2_requal_type t ren)); pure (Option.some __k_arg_19)) | Option.none => (pure Option.none)); (let rt := __k_lv_20; (pure (KMachineItem.Rule (KRuleDecl.Pure n ps rt expr)))))))); pure (__fold_acc_0 ++ [__k_e_21])))) __k_fi_1) : KayoBody Unit Unit Empty (List KMachineItem)).run (fun _ => .timeout)
def __kayo_fn_v2_requal_sig (sig : KMachineSig) (ren : (KayoMap String String)) : Outcome KMachineSig :=
  ((match sig with | (KMachineSig.Generic ps) => (do let __k_ca_2 ← (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_param_list ps))); pure (__kayo_fn_v2_unbind ren __k_arg_0)); KayoBody.lift (__kayo_fn_v2_requal_param_list ps __k_arg_1)); pure (KMachineSig.Generic __k_ca_2)) | (KMachineSig.GenericAbi ps ts) => (do let __k_lv_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_param_list ps))); pure (__kayo_fn_v2_unbind ren __k_arg_3)); (let r := __k_lv_4; (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_v2_requal_param_list ps r)); let __k_ca_10 ← (do let __k_fl_6 ← (pure ts); let __k_fi_7 ← (pure ([] : List KType)); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_9 ← (KayoBody.lift (__kayo_fn_v2_requal_type t r)); pure (__fold_acc_0 ++ [__k_e_9])))) __k_fi_7); pure (KMachineSig.GenericAbi __k_ca_5 __k_ca_10)))) | (KMachineSig.Abi ts) => (do let __k_ca_15 ← (do let __k_fl_11 ← (pure ts); let __k_fi_12 ← (pure ([] : List KType)); __k_fl_11.foldlM (fun __fold_acc_2 __fold_el_3 => (let t := __fold_el_3; (do let __k_e_14 ← (KayoBody.lift (__kayo_fn_v2_requal_type t ren)); pure (__fold_acc_2 ++ [__k_e_14])))) __k_fi_12); pure (KMachineSig.Abi __k_ca_15))) : KayoBody Unit Unit Empty KMachineSig).run (fun _ => .timeout)
def __kayo_fn_v2_requal_item (it : KTopItem) (ren : (KayoMap String String)) : Outcome KTopItem :=
  ((match it with | (KTopItem.Struct n tps fs) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_v2_requal_generics tps ren)); let __k_ca_3 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params tps))); pure (__kayo_fn_v2_unbind ren __k_arg_1)); KayoBody.lift (__kayo_fn_v2_requal_fields fs __k_arg_2)); pure (KTopItem.Struct n __k_ca_0 __k_ca_3)) | (KTopItem.LinearStruct n tps fs) => (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_v2_requal_generics tps ren)); let __k_ca_7 ← (do let __k_arg_6 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params tps))); pure (__kayo_fn_v2_unbind ren __k_arg_5)); KayoBody.lift (__kayo_fn_v2_requal_fields fs __k_arg_6)); pure (KTopItem.LinearStruct n __k_ca_4 __k_ca_7)) | (KTopItem.AffineStruct n tps fs) => (do let __k_ca_8 ← (KayoBody.lift (__kayo_fn_v2_requal_generics tps ren)); let __k_ca_11 ← (do let __k_arg_10 ← (do let __k_arg_9 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params tps))); pure (__kayo_fn_v2_unbind ren __k_arg_9)); KayoBody.lift (__kayo_fn_v2_requal_fields fs __k_arg_10)); pure (KTopItem.AffineStruct n __k_ca_8 __k_ca_11)) | (KTopItem.Enum n tps vs) => (do let __k_ca_12 ← (KayoBody.lift (__kayo_fn_v2_requal_generics tps ren)); let __k_ca_15 ← (do let __k_arg_14 ← (do let __k_arg_13 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params tps))); pure (__kayo_fn_v2_unbind ren __k_arg_13)); KayoBody.lift (__kayo_fn_v2_requal_variants vs __k_arg_14)); pure (KTopItem.Enum n __k_ca_12 __k_ca_15)) | (KTopItem.Fn (KFnDecl.Fn a n tps ps rt req b)) => (do let __k_lv_17 ← (do let __k_arg_16 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params tps))); pure (__kayo_fn_v2_unbind ren __k_arg_16)); (let r := __k_lv_17; (do let __k_ca_21 ← (do let __k_ca_18 ← (KayoBody.lift (__kayo_fn_v2_requal_generics tps ren)); let __k_ca_19 ← (KayoBody.lift (__kayo_fn_v2_requal_params ps r)); let __k_ca_20 ← (KayoBody.lift (__kayo_fn_v2_requal_type rt r)); pure (KFnDecl.Fn a n __k_ca_18 __k_ca_19 __k_ca_20 req b)); pure (KTopItem.Fn __k_ca_21)))) | (KTopItem.Fn (KFnDecl.PartialFn a n tps ps rt req b)) => (do let __k_lv_23 ← (do let __k_arg_22 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params tps))); pure (__kayo_fn_v2_unbind ren __k_arg_22)); (let r := __k_lv_23; (do let __k_ca_27 ← (do let __k_ca_24 ← (KayoBody.lift (__kayo_fn_v2_requal_generics tps ren)); let __k_ca_25 ← (KayoBody.lift (__kayo_fn_v2_requal_params ps r)); let __k_ca_26 ← (KayoBody.lift (__kayo_fn_v2_requal_type rt r)); pure (KFnDecl.PartialFn a n __k_ca_24 __k_ca_25 __k_ca_26 req b)); pure (KTopItem.Fn __k_ca_27)))) | (KTopItem.Fn (KFnDecl.TransparentFn a n tps ps rt req b)) => (do let __k_lv_29 ← (do let __k_arg_28 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params tps))); pure (__kayo_fn_v2_unbind ren __k_arg_28)); (let r := __k_lv_29; (do let __k_ca_33 ← (do let __k_ca_30 ← (KayoBody.lift (__kayo_fn_v2_requal_generics tps ren)); let __k_ca_31 ← (KayoBody.lift (__kayo_fn_v2_requal_params ps r)); let __k_ca_32 ← (KayoBody.lift (__kayo_fn_v2_requal_type rt r)); pure (KFnDecl.TransparentFn a n __k_ca_30 __k_ca_31 __k_ca_32 req b)); pure (KTopItem.Fn __k_ca_33)))) | (KTopItem.Fn (KFnDecl.TransparentPartialFn a n tps ps rt req b)) => (do let __k_lv_35 ← (do let __k_arg_34 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params tps))); pure (__kayo_fn_v2_unbind ren __k_arg_34)); (let r := __k_lv_35; (do let __k_ca_39 ← (do let __k_ca_36 ← (KayoBody.lift (__kayo_fn_v2_requal_generics tps ren)); let __k_ca_37 ← (KayoBody.lift (__kayo_fn_v2_requal_params ps r)); let __k_ca_38 ← (KayoBody.lift (__kayo_fn_v2_requal_type rt r)); pure (KFnDecl.TransparentPartialFn a n __k_ca_36 __k_ca_37 __k_ca_38 req b)); pure (KTopItem.Fn __k_ca_39)))) | (KTopItem.Const n t e) => (do let __k_ca_40 ← (KayoBody.lift (__kayo_fn_v2_requal_type t ren)); pure (KTopItem.Const n __k_ca_40 e)) | (KTopItem.Query n ps rt b) => (do let __k_ca_41 ← (KayoBody.lift (__kayo_fn_v2_requal_params ps ren)); let __k_ca_42 ← (KayoBody.lift (__kayo_fn_v2_requal_type rt ren)); pure (KTopItem.Query n __k_ca_41 __k_ca_42 b)) | (KTopItem.Relation a n ps) => (do let __k_ca_43 ← (KayoBody.lift (__kayo_fn_v2_requal_params ps ren)); pure (KTopItem.Relation a n __k_ca_43)) | (KTopItem.Mapping n x y arms) => (do let __k_ca_44 ← (KayoBody.lift (__kayo_fn_v2_requal_type x ren)); let __k_ca_45 ← (KayoBody.lift (__kayo_fn_v2_requal_type y ren)); pure (KTopItem.Mapping n __k_ca_44 __k_ca_45 arms)) | (KTopItem.TapesGroup n ts) => (do let __k_scrut_46 ← (KayoBody.lift (__kayo_fn_v2_requal_machine_items [(KMachineItem.Tapes ts)] ren)); (match __k_scrut_46 with | [(KMachineItem.Tapes ts2)] => (pure (KTopItem.TapesGroup n ts2)) | _ => (pure it))) | (KTopItem.Machine (KMachineDecl.Machine a n h e mitems)) => (do let __k_ca_50 ← (do let __k_ca_48 ← (match e with | (Option.some t) => (do let __k_arg_47 ← (KayoBody.lift (__kayo_fn_v2_requal_type t ren)); pure (Option.some __k_arg_47)) | Option.none => (pure Option.none)); let __k_ca_49 ← (KayoBody.lift (__kayo_fn_v2_requal_machine_items mitems ren)); pure (KMachineDecl.Machine a n h __k_ca_48 __k_ca_49)); pure (KTopItem.Machine __k_ca_50)) | (KTopItem.Machine (KMachineDecl.Typed a n sig h e mitems)) => (do let __k_lv_57 ← (do let __k_arg_56 ← (do let __k_fl_51 ← (do let __k_fb_53 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig (KMachineDecl.Typed a n sig h e mitems))); pure (__k_fb_53).fst); let __k_fi_52 ← (pure ([] : List String)); __k_fl_51.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_55 ← (KayoLift.kLift (__kayo_fn_v2_param_name p)); pure (__fold_acc_0 ++ [__k_e_55])))) __k_fi_52); pure (__kayo_fn_v2_unbind ren __k_arg_56)); (let r := __k_lv_57; (do let __k_ca_62 ← (do let __k_ca_58 ← (KayoBody.lift (__kayo_fn_v2_requal_sig sig ren)); let __k_ca_60 ← (match e with | (Option.some t) => (do let __k_arg_59 ← (KayoBody.lift (__kayo_fn_v2_requal_type t r)); pure (Option.some __k_arg_59)) | Option.none => (pure Option.none)); let __k_ca_61 ← (KayoBody.lift (__kayo_fn_v2_requal_machine_items mitems r)); pure (KMachineDecl.Typed a n __k_ca_58 h __k_ca_60 __k_ca_61)); pure (KTopItem.Machine __k_ca_62)))) | (KTopItem.Abi n tps its) => (do let __k_lv_64 ← (do let __k_arg_63 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params tps))); pure (__kayo_fn_v2_unbind ren __k_arg_63)); (let r := __k_lv_64; (do let __k_ca_65 ← (KayoBody.lift (__kayo_fn_v2_requal_generics tps ren)); let __k_ca_76 ← (do let __k_fl_66 ← (pure its); let __k_fi_67 ← (pure ([] : List KAbiItem)); __k_fl_66.foldlM (fun __fold_acc_2 __fold_el_3 => (let ai := __fold_el_3; (do let __k_e_75 ← (match ai with | (KAbiItem.FnSig f ps rt) => (do let __k_ca_69 ← (KayoBody.lift (__kayo_fn_v2_requal_params ps r)); let __k_ca_70 ← (KayoBody.lift (__kayo_fn_v2_requal_type rt r)); pure (KAbiItem.FnSig f __k_ca_69 __k_ca_70)) | (KAbiItem.RuleSig f ps (Option.some rt)) => (do let __k_ca_71 ← (KayoBody.lift (__kayo_fn_v2_requal_params ps r)); let __k_ca_73 ← (do let __k_arg_72 ← (KayoBody.lift (__kayo_fn_v2_requal_type rt r)); pure (Option.some __k_arg_72)); pure (KAbiItem.RuleSig f __k_ca_71 __k_ca_73)) | (KAbiItem.RuleSig f ps Option.none) => (do let __k_ca_74 ← (KayoBody.lift (__kayo_fn_v2_requal_params ps r)); pure (KAbiItem.RuleSig f __k_ca_74 Option.none)) | (KAbiItem.Law _) => (pure ai)); pure (__fold_acc_2 ++ [__k_e_75])))) __k_fi_67); pure (KTopItem.Abi n __k_ca_65 __k_ca_76)))) | (KTopItem.Effect n tps hs) => (do let __k_lv_78 ← (do let __k_arg_77 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params tps))); pure (__kayo_fn_v2_unbind ren __k_arg_77)); (let r := __k_lv_78; (do let __k_ca_79 ← (KayoBody.lift (__kayo_fn_v2_requal_generics tps ren)); let __k_ca_86 ← (do let __k_fl_80 ← (pure hs); let __k_fi_81 ← (pure ([] : List KHookItem)); __k_fl_80.foldlM (fun __fold_acc_4 __fold_el_5 => (let h := __fold_el_5; (do let __k_e_85 ← (match h with | (KHookItem.FnSig a f ps rt) => (do let __k_ca_83 ← (KayoBody.lift (__kayo_fn_v2_requal_params ps r)); let __k_ca_84 ← (KayoBody.lift (__kayo_fn_v2_requal_type rt r)); pure (KHookItem.FnSig a f __k_ca_83 __k_ca_84)) | (KHookItem.Law _) => (pure h)); pure (__fold_acc_4 ++ [__k_e_85])))) __k_fi_81); pure (KTopItem.Effect n __k_ca_79 __k_ca_86)))) | _ => (pure it)) : KayoBody Unit Unit Empty KTopItem).run (fun _ => .timeout)
def __kayo_fn_v2_shadowed (src : (KayoMap String String)) (dst : (KayoMap String String)) : (KayoMap String String) :=
  Id.run ((do let __k_fl_0 ← (pure (dst).entries); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String String)); __k_fl_0.foldlM (fun ren e => (let __k_scrut_2 := (KayoMap.get src (e).fst); (match __k_scrut_2 with | (Option.some k) => (if (k != (e).snd) then (pure (KayoMap.insert ren (e).fst k)) else (pure ren)) | Option.none => (pure ren)))) __k_fi_1) : Id (KayoMap String String))
def __kayo_fn_v2_declares_type (items : (List KTopItem)) (n : String) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found it => (if found then pure true else (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_v2_inst_node it)); (match __k_scrut_2 with | (Option.some (m, false)) => (pure (m == n)) | _ => (pure false))))) __k_fi_1)
def __kayo_fn_v2_type_scope (name : String) (items : (List KTopItem)) (mods : (List (String × (List KTopItem)))) : KayoRes (KayoMap String String) :=
  (do let __k_lv_3 ← (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String String)); __k_fl_0.foldlM (fun acc it => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_v2_inst_node it)); (match __k_scrut_2 with | (Option.some (n, false)) => (pure (KayoMap.insert acc n (KayoConcat.kConcat (KayoConcat.kConcat name "::") n))) | _ => (pure acc)))) __k_fi_1); (let own := __k_lv_3; (do let __k_fl_4 ← (pure items); let __k_fi_5 ← (pure own); __k_fl_4.foldlM (fun acc it => (match it with | (KTopItem.Import m ids) => (do let __k_fl_6 ← (pure (__kayo_fn_id_list_vec ids)); let __k_fi_7 ← (pure acc); __k_fl_6.foldlM (fun a n => (do let __k_if_8 ← (if (!(KayoMap.contains a n)) then (KayoLift.kLift (__kayo_fn_v2_declares_type (__kayo_fn_v2_items_of m mods) n)) else pure false); if __k_if_8 then (pure (KayoMap.insert a n (KayoConcat.kConcat (KayoConcat.kConcat m "::") n))) else (pure a))) __k_fi_7) | _ => (pure acc))) __k_fi_5)))
def __kayo_fn_v2_visible_scope (name : String) (items : (List KTopItem)) (mods : (List (String × (List KTopItem)))) : KayoRes (KayoMap String String) :=
  (do let __k_lv_5 ← (do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String String)); __k_fl_0.foldlM (fun acc m => (if ((m).fst == name) then (pure acc) else (do let __k_fl_2 ← (pure (m).snd); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun a it => (do let __k_scrut_4 ← (KayoLift.kLift (__kayo_fn_v2_inst_node it)); (match __k_scrut_4 with | (Option.some (n, false)) => (pure (KayoMap.insert a n (KayoConcat.kConcat (KayoConcat.kConcat (m).fst "::") n))) | _ => (pure a)))) __k_fi_3))) __k_fi_1); (let others := __k_lv_5; (do let __k_fl_6 ← (do let __k_m_8 ← (KayoLift.kLift (__kayo_fn_v2_type_scope name items mods)); pure (__k_m_8).entries); let __k_fi_7 ← (pure others); __k_fl_6.foldlM (fun acc e => (pure (KayoMap.insert acc (e).fst (e).snd))) __k_fi_7)))
def __kayo_fn_v2_imported_resolved (name : String) (items : (List KTopItem)) (mods : (List (String × (List KTopItem)))) : Outcome (List KTopItem) :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_v2_visible_scope name items mods)); (let dst := __k_lv_0; (do let __k_fl_1 ← (pure items); let __k_fi_2 ← (pure ([] : List KTopItem)); __k_fl_1.foldlM (fun acc it => (match it with | (KTopItem.Import m ids) => (let src_items := (__kayo_fn_v2_items_of m mods); (do let __k_lv_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_v2_type_scope m src_items mods)); pure (__kayo_fn_v2_shadowed __k_arg_4 dst)); (let ren := __k_lv_5; (do let __k_b_13 ← (do let __k_fl_6 ← (pure src_items); let __k_fi_7 ← (pure ([] : List KTopItem)); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_scrut_12 ← (do let __k_scrut_9 ← (KayoLift.kLift (__kayo_fn_top_item_name d)); (match __k_scrut_9 with | (Option.some n) => (do let __k_if_10 ← (KayoLift.kLift (__kayo_fn_list_contains_str (__kayo_fn_id_list_vec ids) n)); if __k_if_10 then (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_v2_requal_item d ren)); pure (Option.some __k_arg_11)) else (pure Option.none)) | Option.none => (pure Option.none))); (match __k_scrut_12 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_7); pure (acc ++ __k_b_13))))) | _ => (pure acc))) __k_fi_2))) : KayoBody Unit Unit Empty (List KTopItem)).run (fun _ => .timeout)
def __kayo_fn_v2_rename_type_decl (it : KTopItem) (key : String) : KTopItem :=
  (match it with | (KTopItem.Struct _ tps fs) => (KTopItem.Struct key tps fs) | (KTopItem.LinearStruct _ tps fs) => (KTopItem.LinearStruct key tps fs) | (KTopItem.AffineStruct _ tps fs) => (KTopItem.AffineStruct key tps fs) | (KTopItem.Enum _ tps vs) => (KTopItem.Enum key tps vs) | (KTopItem.Abi _ tps its) => (KTopItem.Abi key tps its) | _ => it)
def __kayo_fn_v2_shadowed_decls (name : String) (items : (List KTopItem)) (mods : (List (String × (List KTopItem)))) : Outcome (List KTopItem) :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_v2_visible_scope name items mods)); (let dst := __k_lv_0; (do let __k_fl_1 ← (pure mods); let __k_fi_2 ← (pure ([] : List KTopItem)); __k_fl_1.foldlM (fun acc m => (if ((m).fst == name) then (pure acc) else (do let __k_lv_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_v2_type_scope (m).fst (m).snd mods)); pure (__kayo_fn_v2_shadowed __k_arg_3 dst)); (let ren := __k_lv_4; (do let __k_b_13 ← (do let __k_fl_5 ← (pure (m).snd); let __k_fi_6 ← (pure ([] : List KTopItem)); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_scrut_12 ← (do let __k_scrut_8 ← (KayoLift.kLift (__kayo_fn_v2_inst_node d)); (match __k_scrut_8 with | (Option.some (n, false)) => (let __k_scrut_9 := (KayoMap.get dst n); (match __k_scrut_9 with | (Option.some k) => (if (k != (KayoConcat.kConcat (KayoConcat.kConcat (m).fst "::") n)) then (do let __k_arg_11 ← (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_v2_requal_item d ren)); pure (__kayo_fn_v2_rename_type_decl __k_arg_10 (KayoConcat.kConcat (KayoConcat.kConcat (m).fst "::") n))); pure (Option.some __k_arg_11)) else (pure Option.none)) | Option.none => (pure Option.none))) | _ => (pure Option.none))); (match __k_scrut_12 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_6); pure (acc ++ __k_b_13)))))) __k_fi_2))) : KayoBody Unit Unit Empty (List KTopItem)).run (fun _ => .timeout)
@[expose] def __kayo_fn_module_scope (name : String) (own : (List KTopItem)) (decls : (List (String × (List KTopItem)))) : Outcome (List KTopItem) :=
  ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure decls); let __k_fi_1 ← (pure ([] : List KTopItem)); __k_fl_0.foldlM (fun acc m => (if ((m).fst == name) then (pure acc) else (pure (acc ++ (m).snd)))) __k_fi_1); (let others := __k_lv_2; (do let __k_a_6 ← (do let __k_a_4 ← (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_v2_shadowed_decls name own decls)); pure (KayoConcat.kConcat others __k_b_3)); let __k_b_5 ← (KayoBody.lift (__kayo_fn_v2_imported_resolved name own decls)); pure (KayoConcat.kConcat __k_a_4 __k_b_5)); pure (KayoConcat.kConcat __k_a_6 own)))) : KayoBody Unit Unit Empty (List KTopItem)).run (fun _ => .timeout)
@[expose] section
inductive kayo_v2_args_matchIn where
  | call_v2_args_match (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int))
inductive kayo_v2_args_matchOut where
  | ret_v2_args_match : Bool → kayo_v2_args_matchOut
abbrev __kayo_req_v2_args_match {ε : Type} (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) : KayoBody kayo_v2_args_matchIn kayo_v2_args_matchOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_v2_args_match ps args consts)) fun
    | .ret_v2_args_match v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_args_match (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) : KayoBody kayo_v2_args_matchIn kayo_v2_args_matchOut Empty Bool :=
  (let __k_scrut_0 := (ps, args); (match __k_scrut_0 with | ([], []) => (pure true) | ((p :: pr), (a :: ar)) => (do let __k_sc_2 ← (match p with | (KGenericParam.ConstNat _) | (KGenericParam.ConstNatGe _ _) => (KayoBody.lift (__kayo_fn_v2_is_nat_arg a consts)) | (KGenericParam.RefBound _ _ _) => (pure false) | _ => (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_v2_is_nat_form a consts)); pure (!__k_nb_1))); if __k_sc_2 then ((__kayo_req_v2_args_match pr ar consts)) else pure false) | _ => (pure false)))
def kayo_v2_args_match_body : kayo_v2_args_matchIn → KayoBody kayo_v2_args_matchIn kayo_v2_args_matchOut Empty kayo_v2_args_matchOut
  | .call_v2_args_match ps args consts => do let v ← __kayo_body_v2_args_match ps args consts; pure (.ret_v2_args_match v)
def kayo_v2_args_match_step (r : kayo_v2_args_matchIn → Outcome kayo_v2_args_matchOut) (s : kayo_v2_args_matchIn) := (kayo_v2_args_match_body s).run r
theorem kayo_v2_args_match_fuel_mono : FuelMono (runFuel kayo_v2_args_match_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_args_match_body)
def __kayo_fn_v2_args_match_fuel (fuel : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) : Outcome Bool := do
  match ← runFuel kayo_v2_args_match_step fuel (.call_v2_args_match ps args consts) with
  | .ret_v2_args_match v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_args_match := @__kayo_fn_v2_args_match_fuel
def __kayo_fn_v2_args_match (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) : Outcome Bool := __kayo_fn_v2_args_match_fuel defaultFuel ps args consts
end
def __kayo_fn_v2_resolve_abi (t : KType) (consts : (KayoMap String Int)) (d : V2Decls) : Outcome (Except String ((List String) × ((List KType) × (List KAbiItem)))) :=
  ((let __k_scrut_0 := (__kayo_fn_v2_type_head t); (match __k_scrut_0 with | Option.none => (pure (Except.error "abi-not-an-abi")) | (Option.some (a, args)) => (let __k_scrut_1 := (KayoMap.get (d).abis a); (match __k_scrut_1 with | Option.none => (if (KayoSet.contains (d).kinds a) then (pure (Except.error "abi-not-an-abi")) else (pure (Except.error "unknown-abi"))) | (Option.some (gps, its)) => (do let __k_if_2 ← (if ((UInt64.ofNat (gps).length) == (UInt64.ofNat (args).length)) then (KayoBody.lift (__kayo_fn_v2_args_match gps args consts)) else pure false); if __k_if_2 then (do let __k_arg_4 ← (do let __k_t1_3 ← (KayoLift.kLift (__kayo_fn_v2_param_names gps)); pure (__k_t1_3, (args, its))); pure (Except.ok __k_arg_4)) else (pure (Except.error "abi-arity-mismatch"))))))) : KayoBody Unit Unit Empty (Except String ((List String) × ((List KType) × (List KAbiItem))))).run (fun _ => .timeout)
def __kayo_fn_v2_check_bound (p : KGenericParam) (gps : (List KGenericParam)) (d : V2Decls) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match p with | (KGenericParam.Bound _ b) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_v2_nat_bounds gps)); KayoBody.lift (__kayo_fn_v2_resolve_abi b __k_arg_1 d)); KayoBody.err __k_tr_0); (pure (Except.ok ()))) | _ => (pure (Except.ok ()))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_check_bounds (gps : (List KGenericParam)) (d : V2Decls) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure gps); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev p => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (KayoBody.lift (__kayo_fn_v2_check_bound p gps d)))) __k_fi_1) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_check_using (us : KUsing) (scope : (KayoMap String (String × (List String)))) : KayoRes (Except String Unit) :=
  kayoFinishErr ((match us with | (KUsing.None ) => (pure (Except.ok ())) | (KUsing.Groups gs) => (do let __k_fl_0 ← (pure gs); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev g => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); kayoUnwrapErr __k_tr_2); (do let __k_lv_4 ← (match g with | (KUsingGroup.Group n v) => (pure (n, (v, ([] : List String)))) | (KUsingGroup.Except n v ids) => (pure (n, (v, (__kayo_fn_id_list_vec ids))))); (let __k_p1_10 := (__k_lv_4).1; let __k_p2_11 := (__k_lv_4).2; (let n := __k_p1_10; (let __k_p1_12 := (__k_p2_11).1; let __k_p2_13 := (__k_p2_11).2; (let v := __k_p1_12; (let except := __k_p2_13; (let __k_scrut_5 := (KayoMap.get scope n); (match __k_scrut_5 with | Option.none => (pure (Except.error "unknown-law-group")) | (Option.some (ver, members)) => (if (ver != v) then (pure (Except.error "law-group-version-mismatch")) else (do let __k_if_9 ← (do let __k_fl_6 ← (pure except); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun bad x => (if bad then pure true else (do let __k_nb_8 ← (KayoLift.kLift (__kayo_fn_list_contains_str members x)); pure (!__k_nb_8)))) __k_fi_7); if __k_if_9 then (pure (Except.error "unknown-law-group-member")) else (pure (Except.ok ())))))))))))))) __k_fi_1)) : KayoErr String (Except String Unit))
def __kayo_fn_v2_law_using (l : KLawDecl) : KayoRes KUsing :=
  (match l with | (KLawDecl.Law _ _) => (pure KUsing.None) | (KLawDecl.LawUsing _ _ u) | (KLawDecl.Premise _ _ u) => (pure u))
def __kayo_fn_v2_check_laws (laws : (List KLawDecl)) (scope : (KayoMap String (String × (List String)))) : KayoRes (Except String Unit) :=
  kayoFinishErr ((do let __k_fl_0 ← (pure laws); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev l => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); kayoUnwrapErr __k_tr_2); (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_v2_law_using l)); KayoLift.kLift (__kayo_fn_v2_check_using __k_arg_4 scope)))) __k_fi_1) : KayoErr String (Except String Unit))
@[expose] def __kayo_fn_v2_nat_value (t : KType) : Outcome (Option Int) :=
  (KayoBody.finish ((do let __k_arg_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_v2_nat_terms t)); KayoBody.opt __k_tr_0); pure (__kayo_fn_v2_nat_constant __k_arg_1)) : KayoBody Unit Unit Unit (Option Int)) (fun _ => Option.none) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] section
inductive kayo_v2_check_natsIn where
  | call_v2_check_nats (ts : (List KType))
inductive kayo_v2_check_natsOut where
  | ret_v2_check_nats : (Except String Unit) → kayo_v2_check_natsOut
abbrev __kayo_req_v2_check_nats {ε : Type} (ts : (List KType)) : KayoBody kayo_v2_check_natsIn kayo_v2_check_natsOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_v2_check_nats ts)) fun
    | .ret_v2_check_nats v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_check_nats (ts : (List KType)) : KayoBody kayo_v2_check_natsIn kayo_v2_check_natsOut Empty (Except String Unit) :=
  KayoBody.finish ((do let __k_fl_0 ← (pure ts); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev t => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (match t with | (KType.Generic _ args) => ((__kayo_req_v2_check_nats (__kayo_fn_type_list_vec args))) | (KType.Tuple a rest) => ((__kayo_req_v2_check_nats ((__kayo_fn_type_list_vec rest) ++ [a]))) | (KType.MachineStates m _) => ((__kayo_req_v2_check_nats [m])) | _ => (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_v2_nat_value t)); (match __k_scrut_4 with | (Option.some n) => (do let __k_if_5 ← (if (decide (n < (0 : Int))) then pure true else (pure (decide (n > (9223372036854775807 : Int))))); if __k_if_5 then (pure (Except.error "const-nat-out-of-range")) else (pure (Except.ok ()))) | Option.none => (pure (Except.ok ()))))))) __k_fi_1) : KayoBody kayo_v2_check_natsIn kayo_v2_check_natsOut String (Except String Unit)) Except.error
def kayo_v2_check_nats_body : kayo_v2_check_natsIn → KayoBody kayo_v2_check_natsIn kayo_v2_check_natsOut Empty kayo_v2_check_natsOut
  | .call_v2_check_nats ts => do let v ← __kayo_body_v2_check_nats ts; pure (.ret_v2_check_nats v)
def kayo_v2_check_nats_step (r : kayo_v2_check_natsIn → Outcome kayo_v2_check_natsOut) (s : kayo_v2_check_natsIn) := (kayo_v2_check_nats_body s).run r
theorem kayo_v2_check_nats_fuel_mono : FuelMono (runFuel kayo_v2_check_nats_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_check_nats_body)
def __kayo_fn_v2_check_nats_fuel (fuel : Nat) (ts : (List KType)) : Outcome (Except String Unit) := do
  match ← runFuel kayo_v2_check_nats_step fuel (.call_v2_check_nats ts) with
  | .ret_v2_check_nats v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_check_nats := @__kayo_fn_v2_check_nats_fuel
def __kayo_fn_v2_check_nats (ts : (List KType)) : Outcome (Except String Unit) := __kayo_fn_v2_check_nats_fuel defaultFuel ts
end
def __kayo_fn_v2_find_rule (mitems : (List KMachineItem)) (n : String) : KayoRes (Option KRuleDecl) :=
  (do let __k_fl_0 ← (pure mitems); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun found mi => (let __k_scrut_2 := (found, mi); (match __k_scrut_2 with | (Option.none, (KMachineItem.Rule r)) => (do let __k_if_4 ← (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_fn_v2_rule_name r)); pure (__k_cmp_3 == n)); if __k_if_4 then (pure (Option.some r)) else (pure Option.none)) | _ => (pure found)))) __k_fi_1)
def __kayo_fn_v2_check_member (mitems : (List KMachineItem)) (n : String) (want_ps : (List KType)) (want_ret : KType) : Outcome (Except String Unit) :=
  ((do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_v2_find_rule mitems n)); (match __k_scrut_0 with | Option.none => (pure (Except.error "abi-missing-member")) | (Option.some (KRuleDecl.Rule _ Option.none _ _ _)) | (Option.some (KRuleDecl.Pure _ Option.none _ _)) => (pure (Except.error "abi-signature-mismatch")) | (Option.some (KRuleDecl.Rule _ ops oret _ _)) | (Option.some (KRuleDecl.Pure _ ops oret _)) => (do let __k_if_6 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_cmp_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_rule_params_vec ops)); pure (__kayo_fn_all_params __k_arg_1)); pure (__k_cmp_2 == want_ps)); if __k_sc_3 then (pure ((__kayo_fn_v2_unit_if_none oret) == want_ret)) else pure false); if __k_sc_4 then (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_v2_check_nats (want_ps ++ [want_ret]))); pure (__k_cmp_5 == (Except.ok ()))) else pure false); if __k_if_6 then (pure (Except.ok ())) else (pure (Except.error "abi-signature-mismatch"))))) : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_inst_params (ps : (List KParam)) (m : (KayoMap String KType)) : Outcome (List KType) :=
  ((do let __k_fl_0 ← (pure (__kayo_fn_all_params ps)); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_v2_subst x m)); KayoBody.lift (__kayo_fn_v2_normal_type __k_arg_3)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1) : KayoBody Unit Unit Empty (List KType)).run (fun _ => .timeout)
def __kayo_fn_v2_record_iface_member (seen : (KayoMap String ((List KType) × KType))) (n : String) (want_ps : (List KType)) (want_ret : KType) : (Except String (KayoMap String ((List KType) × KType))) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get seen n); (match __k_scrut_0 with | (Option.some (prev_ps, prev_ret)) => (do let __k_if_1 ← (if (prev_ps == want_ps) then (pure (prev_ret == want_ret)) else pure false); if __k_if_1 then (pure (Except.ok seen)) else (pure (Except.error "iface-member-collision"))) | Option.none => (pure (Except.ok (KayoMap.insert seen n (want_ps, want_ret)))))) : Id (Except String (KayoMap String ((List KType) × KType))))
def __kayo_fn_v2_resolve_iface (t : KType) (consts : (KayoMap String Int)) (d : V2Decls) : Outcome (Except String ((List String) × ((List KType) × (List KAbiItem)))) :=
  ((let __k_scrut_0 := (__kayo_fn_v2_type_head t); (match __k_scrut_0 with | Option.none => (pure (Except.error "abi-not-an-abi")) | (Option.some (a, args)) => (let __k_scrut_1 := (KayoMap.get (d).abis a); (match __k_scrut_1 with | (Option.some (gps, its)) => (do let __k_if_2 ← (if ((UInt64.ofNat (gps).length) == (UInt64.ofNat (args).length)) then (KayoBody.lift (__kayo_fn_v2_args_match gps args consts)) else pure false); if __k_if_2 then (do let __k_arg_4 ← (do let __k_t1_3 ← (KayoLift.kLift (__kayo_fn_v2_param_names gps)); pure (__k_t1_3, (args, its))); pure (Except.ok __k_arg_4)) else (pure (Except.error "abi-arity-mismatch"))) | Option.none => (let __k_scrut_5 := (KayoMap.get (d).effects a); (match __k_scrut_5 with | (Option.some (gps, its)) => (do let __k_if_6 ← (if ((UInt64.ofNat (gps).length) == (UInt64.ofNat (args).length)) then (KayoBody.lift (__kayo_fn_v2_args_match gps args consts)) else pure false); if __k_if_6 then (do let __k_arg_8 ← (do let __k_t1_7 ← (KayoLift.kLift (__kayo_fn_v2_param_names gps)); pure (__k_t1_7, (args, its))); pure (Except.ok __k_arg_8)) else (pure (Except.error "abi-arity-mismatch"))) | Option.none => (if (KayoSet.contains (d).kinds a) then (pure (Except.error "abi-not-an-abi")) else (pure (Except.error "unknown-abi"))))))))) : KayoBody Unit Unit Empty (Except String ((List String) × ((List KType) × (List KAbiItem))))).run (fun _ => .timeout)
def __kayo_fn_v2_check_machine_abi (md : KMachineDecl) (d : V2Decls) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); (let __k_p1_42 := (__k_lv_0).1; let __k_p2_43 := (__k_lv_0).2; (let gps := __k_p1_42; (let ifaces := __k_p2_43; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_v2_nat_bounds gps)); (let consts := __k_lv_1; (do let __k_lv_4 ← (do let __k_arg_3 ← (do let __k_fb_2 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); pure (__k_fb_2).snd); KayoBody.lift (__kayo_fn_v2_requal_machine_items __k_arg_3 (KayoMap.empty : KayoMap String String))); (let mitems := __k_lv_4; (do let __k_lv_41 ← (do let __k_tr_5 ← (do let __k_fl_6 ← (pure ifaces); let __k_fi_7 ← (pure (Except.ok (KayoMap.empty : KayoMap String ((List KType) × KType)))); __k_fl_6.foldlM (fun prev t => (do let __k_lv_9 ← (do let __k_tr_8 ← (pure prev); KayoBody.err __k_tr_8); (let seen := __k_lv_9; (do let __k_lv_11 ← (do let __k_tr_10 ← (KayoBody.lift (__kayo_fn_v2_resolve_iface t consts d)); KayoBody.err __k_tr_10); (let __k_p1_37 := (__k_lv_11).1; let __k_p2_38 := (__k_lv_11).2; (let names := __k_p1_37; (let __k_p1_39 := (__k_p2_38).1; let __k_p2_40 := (__k_p2_38).2; (let args := __k_p1_39; (let its := __k_p2_40; (do let __k_lv_12 ← (KayoBody.lift (__kayo_fn_v2_bind names args (KayoMap.empty : KayoMap String KType))); (let m := __k_lv_12; (do let __k_lv_25 ← (do let __k_tr_13 ← (do let __k_fl_14 ← (pure its); let __k_fi_15 ← (pure (Except.ok seen)); __k_fl_14.foldlM (fun p2 it => (do let __k_lv_17 ← (do let __k_tr_16 ← (pure p2); KayoBody.err __k_tr_16); (let s2 := __k_lv_17; (match it with | (KAbiItem.RuleSig n ps ort) => (do let __k_lv_18 ← (KayoBody.lift (__kayo_fn_v2_inst_params ps m)); (let want_ps := __k_lv_18; (do let __k_lv_20 ← (do let __k_arg_19 ← (KayoBody.lift (__kayo_fn_v2_subst (__kayo_fn_v2_unit_if_none ort) m)); KayoBody.lift (__kayo_fn_v2_normal_type __k_arg_19)); (let want_ret := __k_lv_20; (do let __k_lv_22 ← (do let __k_tr_21 ← (pure (__kayo_fn_v2_record_iface_member s2 n want_ps want_ret)); KayoBody.err __k_tr_21); (let s3 := __k_lv_22; (do let __k_lv_24 ← (do let __k_tr_23 ← (KayoBody.lift (__kayo_fn_v2_check_member mitems n want_ps want_ret)); KayoBody.err __k_tr_23); (pure (Except.ok s3))))))))) | _ => (pure (Except.ok s2)))))) __k_fi_15); KayoBody.err __k_tr_13); (let seen1 := __k_lv_25; (do let __k_fl_26 ← (pure its); let __k_fi_27 ← (pure (Except.ok seen1)); __k_fl_26.foldlM (fun p2 it => (do let __k_lv_29 ← (do let __k_tr_28 ← (pure p2); KayoBody.err __k_tr_28); (let s2 := __k_lv_29; (match it with | (KAbiItem.FnSig n ps rt) => (do let __k_lv_30 ← (KayoBody.lift (__kayo_fn_v2_inst_params ps m)); (let want_ps := __k_lv_30; (do let __k_lv_32 ← (do let __k_arg_31 ← (KayoBody.lift (__kayo_fn_v2_subst rt m)); KayoBody.lift (__kayo_fn_v2_normal_type __k_arg_31)); (let want_ret := __k_lv_32; (do let __k_lv_34 ← (do let __k_tr_33 ← (pure (__kayo_fn_v2_record_iface_member s2 n want_ps want_ret)); KayoBody.err __k_tr_33); (let s3 := __k_lv_34; (do let __k_lv_36 ← (do let __k_tr_35 ← (KayoBody.lift (__kayo_fn_v2_check_member mitems n want_ps want_ret)); KayoBody.err __k_tr_35); (pure (Except.ok s3))))))))) | _ => (pure (Except.ok s2)))))) __k_fi_27)))))))))))))) __k_fi_7); KayoBody.err __k_tr_5); (pure (Except.ok ()))))))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] section
inductive kayo_v2_type_namesIn where
  | call_v2_type_names (t : KType) (acc : (KayoSet String))
inductive kayo_v2_type_namesOut where
  | ret_v2_type_names : (KayoSet String) → kayo_v2_type_namesOut
abbrev __kayo_req_v2_type_names {ε : Type} (t : KType) (acc : (KayoSet String)) : KayoBody kayo_v2_type_namesIn kayo_v2_type_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_type_names t acc)) fun
    | .ret_v2_type_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_type_names (t : KType) (acc : (KayoSet String)) : KayoBody kayo_v2_type_namesIn kayo_v2_type_namesOut Empty (KayoSet String) :=
  (match t with | (KType.Named n) => (pure (KayoSet.insert acc n)) | (KType.Generic n ts) => (do let __k_fl_0 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_1 ← (pure (KayoSet.insert acc n)); __k_fl_0.foldlM (fun s x => ((__kayo_req_v2_type_names x s))) __k_fi_1) | (KType.Tuple a ts) => (do let __k_fl_2 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_3 ← ((__kayo_req_v2_type_names a acc)); __k_fl_2.foldlM (fun s x => ((__kayo_req_v2_type_names x s))) __k_fi_3) | (KType.MachineStep a) | (KType.MachineTapes a) | (KType.MachineStates a _) => ((__kayo_req_v2_type_names a acc)) | (KType.NatAdd a b) | (KType.NatSub a b) | (KType.NatMul a b) => (do let __k_arg_4 ← ((__kayo_req_v2_type_names a acc)); (__kayo_req_v2_type_names b __k_arg_4)) | _ => (pure acc))
def kayo_v2_type_names_body : kayo_v2_type_namesIn → KayoBody kayo_v2_type_namesIn kayo_v2_type_namesOut Empty kayo_v2_type_namesOut
  | .call_v2_type_names t acc => do let v ← __kayo_body_v2_type_names t acc; pure (.ret_v2_type_names v)
def kayo_v2_type_names_step (r : kayo_v2_type_namesIn → Outcome kayo_v2_type_namesOut) (s : kayo_v2_type_namesIn) := (kayo_v2_type_names_body s).run r
theorem kayo_v2_type_names_fuel_mono : FuelMono (runFuel kayo_v2_type_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_type_names_body)
def __kayo_fn_v2_type_names_fuel (fuel : Nat) (t : KType) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_type_names_step fuel (.call_v2_type_names t acc) with
  | .ret_v2_type_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_type_names := @__kayo_fn_v2_type_names_fuel
def __kayo_fn_v2_type_names (t : KType) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_type_names_fuel defaultFuel t acc
end
def __kayo_fn_v2_check_public (pub_items : (List KTopItem)) (groups : (KayoMap String (List KTapeDecl))) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_5 ← (do let __k_fl_0 ← (pure pub_items); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_4 ← (match it with | (KTopItem.Struct n _ _) | (KTopItem.LinearStruct n _ _) | (KTopItem.AffineStruct n _ _) | (KTopItem.Enum n _ _) | (KTopItem.Abi n _ _) => (pure (Option.some n)) | (KTopItem.Machine md) => (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_v2_machine_name md)); pure (Option.some __k_arg_3)) | _ => (pure Option.none)); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); (let «private» := __k_lv_5; (do let __k_fl_6 ← (pure pub_items); let __k_fi_7 ← (pure (Except.ok ())); __k_fl_6.foldlM (fun prev it => (do let __k_lv_9 ← (do let __k_tr_8 ← (pure prev); KayoBody.err __k_tr_8); (match it with | (KTopItem.Pub inner) => (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_v2_interface inner groups)); (let __k_p1_19 := (__k_lv_10).1; let __k_p2_20 := (__k_lv_10).2; (let generics := __k_p1_19; (let types := __k_p2_20; (do let __k_lv_13 ← (do let __k_fl_11 ← (pure types); let __k_fi_12 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_11.foldlM (fun s t => (KayoBody.lift (__kayo_fn_v2_type_names t s))) __k_fi_12); (let named := __k_lv_13; (do let __k_if_18 ← (do let __k_fl_14 ← (pure «private»); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun bad n => (if bad then pure true else (if (KayoSet.contains named n) then (do let __k_nb_17 ← (do let __k_arg_16 ← (KayoLift.kLift (__kayo_fn_v2_param_names generics)); KayoLift.kLift (__kayo_fn_list_contains_str __k_arg_16 n)); pure (!__k_nb_17)) else pure false))) __k_fi_15); if __k_if_18 then (pure (Except.error "private-in-public")) else (pure (Except.ok ()))))))))) | _ => (pure (Except.ok ()))))) __k_fi_7))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_crash_media_ok (refs : (List (String × String))) (persistent : (List String)) : KayoRes Bool :=
  (do let __k_lv_3 ← (do let __k_fl_0 ← (pure refs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let c := __fold_el_1; (pure (__fold_acc_0 ++ [(c).fst])))) __k_fi_1); (let media := __k_lv_3; (do let __k_sc_5 ← (do let __k_nb_4 ← (KayoLift.kLift (__kayo_fn_has_dup_str media (KayoSet.empty : KayoSet String))); pure (!__k_nb_4)); if __k_sc_5 then (do let __k_fl_6 ← (pure media); let __k_fi_7 ← (pure true); __k_fl_6.foldlM (fun ok t => (if ok then (KayoLift.kLift (__kayo_fn_list_contains_str persistent t)) else pure false)) __k_fi_7) else pure false)))
def __kayo_fn_v2_find_param (gps : (List KGenericParam)) (x : String) : KayoRes (Option KGenericParam) :=
  (do let __k_fl_0 ← (pure gps); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun found p => (match found with | (Option.some _) => (pure found) | Option.none => (do let __k_if_3 ← (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_fn_v2_param_name p)); pure (__k_cmp_2 == x)); if __k_if_3 then (pure (Option.some p)) else (pure Option.none)))) __k_fi_1)
@[expose] section
inductive kayo_v2_find_tapeIn where
  | call_v2_find_tape (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String))
inductive kayo_v2_find_tapeOut where
  | ret_v2_find_tape : (Option KType) → kayo_v2_find_tapeOut
abbrev __kayo_req_v2_find_tape {ε : Type} (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) : KayoBody kayo_v2_find_tapeIn kayo_v2_find_tapeOut ε (Option KType) :=
  KayoBody.bind (KayoBody.request (.call_v2_find_tape ts x groups seen)) fun
    | .ret_v2_find_tape v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_find_tape (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) : KayoBody kayo_v2_find_tapeIn kayo_v2_find_tapeOut Empty (Option KType) :=
  (match ts with | [] => (pure Option.none) | ((KTapeDecl.Rw n ty) :: rest) | ((KTapeDecl.Ro n ty) :: rest) => (if (n == x) then (pure (Option.some ty)) else ((__kayo_req_v2_find_tape rest x groups seen))) | ((KTapeDecl.Spread g) :: rest) => (do let __k_lv_0 ← (if (KayoSet.contains seen g) then (pure Option.none) else ((__kayo_req_v2_find_tape (KayoMap.getOr groups g ([] : List KTapeDecl)) x groups (KayoSet.insert seen g)))); (let spread := __k_lv_0; (match spread with | (Option.some _) => (pure spread) | Option.none => ((__kayo_req_v2_find_tape rest x groups seen))))))
def kayo_v2_find_tape_body : kayo_v2_find_tapeIn → KayoBody kayo_v2_find_tapeIn kayo_v2_find_tapeOut Empty kayo_v2_find_tapeOut
  | .call_v2_find_tape ts x groups seen => do let v ← __kayo_body_v2_find_tape ts x groups seen; pure (.ret_v2_find_tape v)
def kayo_v2_find_tape_step (r : kayo_v2_find_tapeIn → Outcome kayo_v2_find_tapeOut) (s : kayo_v2_find_tapeIn) := (kayo_v2_find_tape_body s).run r
theorem kayo_v2_find_tape_fuel_mono : FuelMono (runFuel kayo_v2_find_tape_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_find_tape_body)
def __kayo_fn_v2_find_tape_fuel (fuel : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) : Outcome (Option KType) := do
  match ← runFuel kayo_v2_find_tape_step fuel (.call_v2_find_tape ts x groups seen) with
  | .ret_v2_find_tape v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_find_tape := @__kayo_fn_v2_find_tape_fuel
def __kayo_fn_v2_find_tape (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) : Outcome (Option KType) := __kayo_fn_v2_find_tape_fuel defaultFuel ts x groups seen
end
def __kayo_fn_v2_machine_bind (md : KMachineDecl) (args : (List KType)) : Outcome (KayoMap String KType) :=
  ((do let __k_arg_5 ← (do let __k_fl_0 ← (do let __k_fb_2 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); pure (__k_fb_2).fst); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_4 ← (KayoLift.kLift (__kayo_fn_v2_param_name p)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1); KayoBody.lift (__kayo_fn_v2_bind __k_arg_5 args (KayoMap.empty : KayoMap String KType))) : KayoBody Unit Unit Empty (KayoMap String KType)).run (fun _ => .timeout)
def __kayo_fn_v2_crash_rule (c : (String × String)) (imp : String) (args : (List KType)) (gps : (List KGenericParam)) (d : V2Decls) : Outcome (Except String ((List KType) × KType)) :=
  (KayoBody.finish ((do let __k_lv_0 ← (pure c); (let __k_p1_28 := (__k_lv_0).1; let __k_p2_29 := (__k_lv_0).2; (let tape := __k_p1_28; (let rule_name := __k_p2_29; (do let __k_lv_10 ← (let __k_scrut_1 := (KayoMap.get (d).machines imp); (match __k_scrut_1 with | (Option.some md) => (do let __k_scrut_6 ← (do let __k_arg_5 ← (do let __k_fl_2 ← (do let __k_fb_4 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); pure (__k_fb_4).snd); let __k_fi_3 ← (pure ([] : List KTapeDecl)); __k_fl_2.foldlM (fun acc mi => (match mi with | (KMachineItem.Tapes ts) => (pure (acc ++ ts)) | _ => (pure acc))) __k_fi_3); KayoBody.lift (__kayo_fn_v2_find_tape __k_arg_5 tape (d).groups (KayoSet.empty : KayoSet String))); (match __k_scrut_6 with | (Option.some t) => (do let __k_arg_9 ← (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_v2_machine_bind md args)); KayoBody.lift (__kayo_fn_v2_subst t __k_arg_7)); KayoBody.lift (__kayo_fn_v2_normal_type __k_arg_8)); pure (Option.some __k_arg_9)) | Option.none => (pure Option.none))) | Option.none => (pure Option.none))); (let declared := __k_lv_10; (do let __k_lv_12 ← (do let __k_tr_11 ← (match declared with | (Option.some t) => (pure (Except.ok t)) | Option.none => (pure (Except.error "crash-invalid-tape"))); KayoBody.err __k_tr_11); (let ty := __k_lv_12; (do let __k_lv_14 ← (do let __k_tr_13 ← (KayoBody.lift (__kayo_fn_v2_check_nats [ty])); KayoBody.err __k_tr_13); (let __k_scrut_15 := (__kayo_fn_v2_type_head ty); (match __k_scrut_15 with | Option.none => (pure (Except.error "crash-invalid-tape")) | (Option.some (m, margs)) => (do let __k_scrut_17 ← (do let __k_t1_16 ← (KayoLift.kLift (__kayo_fn_v2_find_param gps m)); pure (__k_t1_16, (KayoMap.get (d).machines m))); (match __k_scrut_17 with | (Option.none, (Option.some md)) => (do let __k_scrut_20 ← (do let __k_arg_19 ← (do let __k_fb_18 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); pure (__k_fb_18).snd); KayoLift.kLift (__kayo_fn_v2_find_rule __k_arg_19 rule_name)); (match __k_scrut_20 with | Option.none | (Option.some (KRuleDecl.Rule _ Option.none _ _ _)) | (Option.some (KRuleDecl.Pure _ Option.none _ _)) => (pure (Except.error "crash-invalid-rule")) | (Option.some (KRuleDecl.Rule _ ops oret _ _)) | (Option.some (KRuleDecl.Pure _ ops oret _)) => (do let __k_lv_21 ← (KayoBody.lift (__kayo_fn_v2_machine_bind md margs)); (let bound := __k_lv_21; (do let __k_lv_23 ← (do let __k_arg_22 ← (KayoLift.kLift (__kayo_fn_rule_params_vec ops)); KayoBody.lift (__kayo_fn_v2_inst_params __k_arg_22 bound)); (let ps := __k_lv_23; (do let __k_lv_25 ← (do let __k_arg_24 ← (KayoBody.lift (__kayo_fn_v2_subst (__kayo_fn_v2_unit_if_none oret) bound)); KayoBody.lift (__kayo_fn_v2_normal_type __k_arg_24)); (let ret := __k_lv_25; (do let __k_lv_27 ← (do let __k_tr_26 ← (KayoBody.lift (__kayo_fn_v2_check_nats (ps ++ [ret]))); KayoBody.err __k_tr_26); (pure (Except.ok (ps, ret)))))))))))) | _ => (pure (Except.error "crash-invalid-tape"))))))))))))))) : KayoBody Unit Unit String (Except String ((List KType) × KType))) Except.error : KayoBody Unit Unit Empty (Except String ((List KType) × KType))).run (fun _ => .timeout)
def __kayo_fn_v2_is_unit_state (mitems : (List KMachineItem)) (s : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure mitems); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found mi => (if found then pure true else (match mi with | (KMachineItem.States vs) => (do let __k_fl_2 ← (pure vs); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun hit v => (if hit then pure true else (match v with | (KVariantDecl.Unit n) | (KVariantDecl.TermUnit n) => (pure (n == s)) | _ => (pure false)))) __k_fi_3) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_v2_check_crash (fs : KCrashFields) (gps : (List KGenericParam)) (imp : (Bool × (String × ((List KType) × (Option KType))))) (d : V2Decls) : Outcome (Except String Unit) :=
  (KayoBody.finish ((let c := (__kayo_fn_crash_parts fs); (do let __k_lv_1 ← (pure imp); (let __k_p1_43 := (__k_lv_1).1; let __k_p2_44 := (__k_lv_1).2; (let is_param := __k_p1_43; (let __k_p1_45 := (__k_p2_44).1; let __k_p2_46 := (__k_p2_44).2; (let name := __k_p1_45; (let __k_p1_47 := (__k_p2_46).1; let __k_p2_48 := (__k_p2_46).2; (let args := __k_p1_47; (do let __k_lv_5 ← (do let __k_fl_2 ← (pure (c).persist); let __k_fi_3 ← (pure ([] : List String)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let r := __fold_el_1; (pure (__fold_acc_0 ++ [(r).fst])))) __k_fi_3); (let persistent := __k_lv_5; (if ((UInt64.ofNat ((c).persist).length) == (0 : UInt64)) then (pure (Except.error "crash-empty-persist")) else (do let __k_if_11 ← (do let __k_sc_9 ← (do let __k_sc_7 ← (do let __k_nb_6 ← (KayoLift.kLift (__kayo_fn_v2_crash_media_ok (c).persist persistent)); pure (!__k_nb_6)); if __k_sc_7 then pure true else (do let __k_nb_8 ← (KayoLift.kLift (__kayo_fn_v2_crash_media_ok (c).faults persistent)); pure (!__k_nb_8))); if __k_sc_9 then pure true else (do let __k_nb_10 ← (KayoLift.kLift (__kayo_fn_v2_crash_media_ok (c).barrier persistent)); pure (!__k_nb_10))); if __k_if_11 then (pure (Except.error "crash-invalid-tape")) else (if is_param then (pure (Except.ok ())) else (do let __k_lv_19 ← (do let __k_tr_12 ← (do let __k_fl_13 ← (pure (c).persist); let __k_fi_14 ← (pure (Except.ok (KayoMap.empty : KayoMap String KType))); __k_fl_13.foldlM (fun prev r => (do let __k_lv_16 ← (do let __k_tr_15 ← (pure prev); KayoBody.err __k_tr_15); (let acc := __k_lv_16; (do let __k_scrut_18 ← (do let __k_tr_17 ← (KayoBody.lift (__kayo_fn_v2_crash_rule r name args gps d)); KayoBody.err __k_tr_17); (match __k_scrut_18 with | ([], (KType.Unit )) => (pure (Except.ok acc)) | ([choice], (KType.Unit )) => (pure (Except.ok (KayoMap.insert acc (r).fst choice))) | _ => (pure (Except.error "crash-invalid-rule"))))))) __k_fi_14); KayoBody.err __k_tr_12); (let choices := __k_lv_19; (do let __k_lv_30 ← (do let __k_tr_20 ← (do let __k_fl_21 ← (pure (c).faults); let __k_fi_22 ← (pure (Except.ok ())); __k_fl_21.foldlM (fun prev r => (do let __k_lv_24 ← (do let __k_tr_23 ← (pure prev); KayoBody.err __k_tr_23); (do let __k_lv_26 ← (do let __k_tr_25 ← (KayoBody.lift (__kayo_fn_v2_crash_rule r name args gps d)); KayoBody.err __k_tr_25); (let __k_p1_28 := (__k_lv_26).1; let __k_p2_29 := (__k_lv_26).2; (let ps := __k_p1_28; (let ret := __k_p2_29; (let __k_scrut_27 := (ps, ((KayoMap.get choices (r).fst), (__kayo_fn_v2_type_head ret))); (match __k_scrut_27 with | ([], ((Option.some choice), (Option.some ("List", [elem])))) => (if (elem == choice) then (pure (Except.ok ())) else (pure (Except.error "crash-invalid-rule"))) | _ => (pure (Except.error "crash-invalid-rule")))))))))) __k_fi_22); KayoBody.err __k_tr_20); (do let __k_lv_38 ← (do let __k_tr_31 ← (do let __k_fl_32 ← (pure (c).barrier); let __k_fi_33 ← (pure (Except.ok ())); __k_fl_32.foldlM (fun prev r => (do let __k_lv_35 ← (do let __k_tr_34 ← (pure prev); KayoBody.err __k_tr_34); (do let __k_scrut_37 ← (do let __k_tr_36 ← (KayoBody.lift (__kayo_fn_v2_crash_rule r name args gps d)); KayoBody.err __k_tr_36); (match __k_scrut_37 with | ([], (KType.Unit )) => (pure (Except.ok ())) | _ => (pure (Except.error "crash-invalid-rule")))))) __k_fi_33); KayoBody.err __k_tr_31); (let __k_scrut_39 := ((c).reboot, (KayoMap.get (d).machines name)); (match __k_scrut_39 with | ((Option.some s), (Option.some md)) => (do let __k_if_42 ← (do let __k_arg_41 ← (do let __k_fb_40 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); pure (__k_fb_40).snd); pure (__kayo_fn_v2_is_unit_state __k_arg_41 s)); if __k_if_42 then (pure (Except.ok ())) else (pure (Except.error "crash-invalid-reboot"))) | _ => (pure (Except.ok ()))))))))))))))))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_is_state_of (t : KType) (s : (Bool × (String × ((List KType) × (Option KType))))) : Outcome Bool :=
  ((do let __k_lv_0 ← (match t with | (KType.Generic "Trace" (KTypeList.Single x)) => (pure x) | _ => (pure t)); (let inner := __k_lv_0; (do let __k_lv_1 ← (pure s); (let __k_p1_13 := (__k_lv_1).1; let __k_p2_14 := (__k_lv_1).2; (let __k_p1_15 := (__k_p2_14).1; let __k_p2_16 := (__k_p2_14).2; (let name := __k_p1_15; (let __k_p1_17 := (__k_p2_16).1; let __k_p2_18 := (__k_p2_16).2; (let args := __k_p1_17; (let __k_scrut_2 := (__kayo_fn_v2_type_head inner); (match __k_scrut_2 with | (Option.some (n, targs)) => (if (n == name) then (do let __k_cmp_7 ← (do let __k_fl_3 ← (pure targs); let __k_fi_4 ← (pure ([] : List KType)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_6 ← (KayoBody.lift (__kayo_fn_v2_normal_type x)); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_4); let __k_cmp_12 ← (do let __k_fl_8 ← (pure args); let __k_fi_9 ← (pure ([] : List KType)); __k_fl_8.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_11 ← (KayoBody.lift (__kayo_fn_v2_normal_type x)); pure (__fold_acc_2 ++ [__k_e_11])))) __k_fi_9); pure (__k_cmp_7 == __k_cmp_12)) else pure false) | Option.none => (pure false))))))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_v2_check_map (e : KExpr) (imp : (Bool × (String × ((List KType) × (Option KType))))) (spec : (Bool × (String × ((List KType) × (Option KType))))) (d : V2Decls) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_3 ← (do let __k_tr_0 ← (match e with | (KExpr.Var n) => (let __k_scrut_1 := (KayoMap.get (d).relations n); (match __k_scrut_1 with | (Option.some ps) => (pure (Except.ok ps)) | Option.none => (let __k_scrut_2 := (KayoMap.get (d).fns n); (match __k_scrut_2 with | (Option.some (ps, rt)) => (if (rt == KType.Bool) then (pure (Except.ok ps)) else (pure (Except.error "refinement-invalid-map"))) | Option.none => (pure (Except.error "refinement-invalid-map")))))) | _ => (pure (Except.error "refinement-invalid-map"))); KayoBody.err __k_tr_0); (let params := __k_lv_3; (match params with | (i :: [s]) => (do let __k_if_5 ← (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_v2_is_state_of i imp)); if __k_sc_4 then (KayoBody.lift (__kayo_fn_v2_is_state_of s spec)) else pure false); if __k_if_5 then (pure (Except.ok ())) else (pure (Except.error "refinement-invalid-map"))) | _ => (pure (Except.error "refinement-invalid-map"))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_abi_members (t : (Option KType)) (d : V2Decls) : KayoRes (List String) :=
  (match t with | (Option.some (KType.Named a)) | (Option.some (KType.Generic a _)) => (do let __k_lv_2 ← (let __k_scrut_0 := (KayoMap.get (d).abis a); (match __k_scrut_0 with | (Option.some (_, xs)) => (pure xs) | Option.none => (let __k_scrut_1 := (KayoMap.get (d).effects a); (match __k_scrut_1 with | (Option.some (_, xs)) => (pure xs) | Option.none => (pure ([] : List KAbiItem)))))); (let its := __k_lv_2; (do let __k_fl_3 ← (pure its); let __k_fi_4 ← (pure ([] : List String)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_6 ← (match it with | (KAbiItem.FnSig n _ _) | (KAbiItem.RuleSig n _ _) => (pure (Option.some n)) | (KAbiItem.Law _) => (pure Option.none)); (match __k_scrut_6 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_4))) | _ => (pure ([] : List String)))
def __kayo_fn_v2_machine_observable (name : String) (d : V2Decls) : KayoRes (List String) :=
  (let __k_scrut_0 := (KayoMap.get (d).machines name); (match __k_scrut_0 with | Option.none => (pure ([] : List String)) | (Option.some md) => (do let __k_fl_1 ← (do let __k_fb_3 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); pure (__k_fb_3).snd); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun acc t => (do let __k_b_4 ← (KayoLift.kLift (__kayo_fn_v2_abi_members (Option.some t) d)); pure (acc ++ __k_b_4))) __k_fi_2)))
def __kayo_fn_v2_observable (s : (Bool × (String × ((List KType) × (Option KType))))) (d : V2Decls) : KayoRes (List String) :=
  (do let __k_lv_0 ← (pure s); (let __k_p1_6 := (__k_lv_0).1; let __k_p2_7 := (__k_lv_0).2; (let is_param := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let name := __k_p1_8; (let __k_p1_10 := (__k_p2_9).1; let __k_p2_11 := (__k_p2_9).2; (let bound := __k_p2_11; (if is_param then (KayoLift.kLift (__kayo_fn_v2_abi_members bound d)) else (do let __k_lv_4 ← (let __k_scrut_1 := (KayoMap.get (d).machines name); (match __k_scrut_1 with | (Option.some md) => (do let __k_scrut_3 ← (do let __k_fb_2 ← (KayoLift.kLift (__kayo_fn_v2_machine_parts md)); pure (__k_fb_2).fst); (match __k_scrut_3 with | (Option.some (KType.Named ev)) | (Option.some (KType.Generic ev _)) => (pure (KayoMap.getOr (d).variants ev ([] : List String))) | _ => (pure ([] : List String)))) | Option.none => (pure ([] : List String)))); (let events := __k_lv_4; (do let __k_a_5 ← (KayoLift.kLift (__kayo_fn_v2_machine_observable name d)); pure (__k_a_5 ++ events))))))))))))
def __kayo_fn_v2_subject (t : KType) (gps : (List KGenericParam)) (d : V2Decls) : KayoRes (Except String (Bool × (String × ((List KType) × (Option KType))))) :=
  (let __k_scrut_0 := (__kayo_fn_v2_type_head t); (match __k_scrut_0 with | Option.none => (pure (Except.error "refinement-invalid-subject")) | (Option.some (x, args)) => (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_v2_find_param gps x)); (match __k_scrut_1 with | (Option.some (KGenericParam.Type _)) => (if ((UInt64.ofNat (args).length) == (0 : UInt64)) then (pure (Except.ok (true, (x, (args, Option.none))))) else (pure (Except.error "refinement-invalid-subject"))) | (Option.some (KGenericParam.Bound _ b)) => (if ((UInt64.ofNat (args).length) == (0 : UInt64)) then (pure (Except.ok (true, (x, (args, (Option.some b)))))) else (pure (Except.error "refinement-invalid-subject"))) | (Option.some _) => (pure (Except.error "refinement-invalid-subject")) | Option.none => (let __k_scrut_2 := (KayoMap.get (d).machines x); (match __k_scrut_2 with | (Option.some md) => (do let __k_if_6 ← (do let __k_cmp_5 ← (do let __k_l_4 ← (do let __k_fb_3 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); pure (__k_fb_3).fst); pure (UInt64.ofNat (__k_l_4).length)); pure (__k_cmp_5 == (UInt64.ofNat (args).length))); if __k_if_6 then (pure (Except.ok (false, (x, (args, Option.none))))) else (pure (Except.error "refinement-invalid-subject"))) | Option.none => (do let __k_if_8 ← (do let __k_sc_7 ← (if (KayoSet.contains (d).kinds x) then pure true else (pure (KayoMap.contains (d).abis x))); if __k_sc_7 then pure true else (KayoLift.kLift (__kayo_fn_list_contains_str ["Option", "Result", "List", "Map", "Set", "Pool", "Trace", "Cst", "Span"] x))); if __k_if_8 then (pure (Except.error "refinement-invalid-subject")) else (pure (Except.error "type-mismatch")))))))))
def __kayo_fn_v2_check_refinement (g : KGenericParams) (imp_ty : KType) (spec_ty : KType) (fs : (List KRefineField)) (d : V2Decls) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_check_refine_field_names fs)); KayoBody.err __k_tr_0); (let gps := (__kayo_fn_v2_generic_params g); (do let __k_lv_12 ← (do let __k_tr_3 ← (do let __k_fl_4 ← (pure gps); let __k_fi_5 ← (pure (Except.ok ())); __k_fl_4.foldlM (fun prev p => (do let __k_lv_7 ← (do let __k_tr_6 ← (pure prev); KayoBody.err __k_tr_6); (match p with | (KGenericParam.RefBound _ i s) => (do let __k_lv_9 ← (do let __k_tr_8 ← (KayoLift.kLift (__kayo_fn_v2_subject i gps d)); KayoBody.err __k_tr_8); (do let __k_lv_11 ← (do let __k_tr_10 ← (KayoLift.kLift (__kayo_fn_v2_subject s gps d)); KayoBody.err __k_tr_10); (pure (Except.ok ())))) | _ => (KayoBody.lift (__kayo_fn_v2_check_bound p gps d))))) __k_fi_5); KayoBody.err __k_tr_3); (do let __k_lv_14 ← (do let __k_tr_13 ← (KayoLift.kLift (__kayo_fn_v2_subject imp_ty gps d)); KayoBody.err __k_tr_13); (let imp := __k_lv_14; (do let __k_lv_16 ← (do let __k_tr_15 ← (KayoLift.kLift (__kayo_fn_v2_subject spec_ty gps d)); KayoBody.err __k_tr_15); (let spec := __k_lv_16; (do let __k_lv_19 ← (do let __k_a_17 ← (KayoLift.kLift (__kayo_fn_v2_observable imp d)); let __k_b_18 ← (KayoLift.kLift (__kayo_fn_v2_observable spec d)); pure (__k_a_17 ++ __k_b_18)); (let valid := __k_lv_19; (do let __k_lv_22 ← (do let __k_fl_20 ← (pure fs); let __k_fi_21 ← (pure ([] : List String)); __k_fl_20.foldlM (fun acc f => (match f with | (KRefineField.Observes ids) => (pure (acc ++ (__kayo_fn_id_list_vec ids))) | _ => (pure acc))) __k_fi_21); (let observes := __k_lv_22; (do let __k_lv_25 ← (do let __k_fl_23 ← (pure fs); let __k_fi_24 ← (pure ([] : List String)); __k_fl_23.foldlM (fun acc f => (match f with | (KRefineField.AllowUndef ids) => (pure (acc ++ (__kayo_fn_id_list_vec ids))) | _ => (pure acc))) __k_fi_24); (let undefs := __k_lv_25; (do let __k_if_30 ← (do let __k_sc_26 ← (KayoLift.kLift (__kayo_fn_has_dup_str observes (KayoSet.empty : KayoSet String))); if __k_sc_26 then pure true else (do let __k_fl_27 ← (pure observes); let __k_fi_28 ← (pure false); __k_fl_27.foldlM (fun bad o => (if bad then pure true else (do let __k_nb_29 ← (KayoLift.kLift (__kayo_fn_list_contains_str valid o)); pure (!__k_nb_29)))) __k_fi_28)); if __k_if_30 then (pure (Except.error "refinement-invalid-observes")) else (do let __k_if_31 ← (KayoLift.kLift (__kayo_fn_has_dup_str undefs (KayoSet.empty : KayoSet String))); if __k_if_31 then (pure (Except.error "refinement-invalid-allow-undef")) else (do let __k_lv_37 ← (do let __k_tr_32 ← (do let __k_fl_33 ← (pure fs); let __k_fi_34 ← (pure (Except.ok ())); __k_fl_33.foldlM (fun prev f => (do let __k_lv_36 ← (do let __k_tr_35 ← (pure prev); KayoBody.err __k_tr_35); (match f with | (KRefineField.Map e) => (KayoBody.lift (__kayo_fn_v2_check_map e imp spec d)) | _ => (pure (Except.ok ()))))) __k_fi_34); KayoBody.err __k_tr_32); (do let __k_fl_38 ← (pure fs); let __k_fi_39 ← (pure (Except.ok ())); __k_fl_38.foldlM (fun prev f => (do let __k_lv_41 ← (do let __k_tr_40 ← (pure prev); KayoBody.err __k_tr_40); (match f with | (KRefineField.Crash cs) => (KayoBody.lift (__kayo_fn_v2_check_crash cs gps imp d)) | _ => (pure (Except.ok ()))))) __k_fi_39))))))))))))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_free_name (n : String) (kind : String) (bound : (KayoSet String)) (acc : (KayoSet String)) : (KayoSet String) :=
  Id.run ((if (KayoSet.contains bound n) then (pure acc) else (pure (KayoSet.insert (KayoSet.insert acc n) (KayoConcat.kConcat kind n)))) : Id (KayoSet String))
@[expose] section
inductive kayo_v2_block_namesIn where
  | call_v2_block_names (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String))
  | call_v2_block_scope (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String))
  | call_v2_expr_names (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String))
  | call_v2_exprs_names (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String))
  | call_v2_inits_names (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String))
inductive kayo_v2_block_namesOut where
  | ret_v2_block_names : (KayoSet String) → kayo_v2_block_namesOut
  | ret_v2_block_scope : ((KayoSet String) × (KayoSet String)) → kayo_v2_block_namesOut
  | ret_v2_expr_names : (KayoSet String) → kayo_v2_block_namesOut
  | ret_v2_exprs_names : (KayoSet String) → kayo_v2_block_namesOut
  | ret_v2_inits_names : (KayoSet String) → kayo_v2_block_namesOut
abbrev __kayo_req_v2_block_names {ε : Type} (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_block_namesIn kayo_v2_block_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_block_names b bound acc)) fun
    | .ret_v2_block_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_v2_block_scope {ε : Type} (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_block_namesIn kayo_v2_block_namesOut ε ((KayoSet String) × (KayoSet String)) :=
  KayoBody.bind (KayoBody.request (.call_v2_block_scope b bound acc)) fun
    | .ret_v2_block_scope v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_v2_expr_names {ε : Type} (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_block_namesIn kayo_v2_block_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_expr_names e bound acc)) fun
    | .ret_v2_expr_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_v2_exprs_names {ε : Type} (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_block_namesIn kayo_v2_block_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_exprs_names es bound acc)) fun
    | .ret_v2_exprs_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_v2_inits_names {ε : Type} (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_block_namesIn kayo_v2_block_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_inits_names fs bound acc)) fun
    | .ret_v2_inits_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_block_names (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_block_namesIn kayo_v2_block_namesOut Empty (KayoSet String) :=
  (do let __k_fb_0 ← ((__kayo_req_v2_block_scope b bound acc)); pure (__k_fb_0).snd)
def __kayo_body_v2_block_scope (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_block_namesIn kayo_v2_block_namesOut Empty ((KayoSet String) × (KayoSet String)) :=
  (match b with | (KBlock.Empty ) => (pure (bound, acc)) | (KBlock.Tail e) => (do let __k_t2_0 ← ((__kayo_req_v2_expr_names e bound acc)); pure (bound, __k_t2_0)) | (KBlock.ExprSeq e rest) => (do let __k_arg_1 ← ((__kayo_req_v2_expr_names e bound acc)); (__kayo_req_v2_block_scope rest bound __k_arg_1)) | (KBlock.StmtSeq (KStmt.Let p t v) rest) => (do let __k_lv_2 ← (match t with | (Option.some ty) => (KayoBody.lift (__kayo_fn_v2_type_names ty acc)) | Option.none => (pure acc)); (let typed := __k_lv_2; (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p bound)); let __k_arg_4 ← ((__kayo_req_v2_expr_names v bound typed)); (__kayo_req_v2_block_scope rest __k_arg_3 __k_arg_4)))) | (KBlock.StmtSeq (KStmt.Requires v) rest) | (KBlock.StmtSeq (KStmt.Emit v) rest) | (KBlock.StmtSeq (KStmt.Discard v) rest) | (KBlock.StmtSeq (KStmt.Expr v) rest) => (do let __k_arg_5 ← ((__kayo_req_v2_expr_names v bound acc)); (__kayo_req_v2_block_scope rest bound __k_arg_5)))
def __kayo_body_v2_expr_names (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_block_namesIn kayo_v2_block_namesOut Empty (KayoSet String) :=
  (match e with | (KExpr.Var n) => (pure (__kayo_fn_v2_free_name n "value:" bound acc)) | (KExpr.Unconstrained t) => (KayoBody.lift (__kayo_fn_v2_type_names t acc)) | (KExpr.Inst ts target) => (do let __k_arg_2 ← (do let __k_fl_0 ← (pure ts); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun s t => (KayoBody.lift (__kayo_fn_v2_type_names t s))) __k_fi_1); (__kayo_req_v2_expr_names target bound __k_arg_2)) | (KExpr.Turbofish n ts tail) => ((__kayo_req_v2_expr_names (__kayo_fn_turbofish_inst n ts tail) bound acc)) | (KExpr.Block b) => ((__kayo_req_v2_block_names b bound acc)) | (KExpr.Tuple a rest) => (do let __k_arg_3 ← ((__kayo_req_v2_expr_names a bound acc)); (__kayo_req_v2_exprs_names rest bound __k_arg_3)) | (KExpr.List es) => (do let __k_fl_4 ← (pure es); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun s el => (match el with | (KListElem.Expr x) | (KListElem.Spread x) => ((__kayo_req_v2_expr_names x bound s)))) __k_fi_5) | (KExpr.StructLit n fs) | (KExpr.QualStruct n _ fs) | (KExpr.MachineInit n fs) | (KExpr.MachineRun n fs) => ((__kayo_req_v2_inits_names fs bound (KayoSet.insert acc n))) | (KExpr.Call n args) | (KExpr.QualCall n _ args) => ((__kayo_req_v2_exprs_names args bound (__kayo_fn_v2_free_name n "call:" bound acc))) | (KExpr.QualPath n _) => (pure (KayoSet.insert acc n)) | (KExpr.MethodCall b _ args) => (do let __k_arg_6 ← ((__kayo_req_v2_expr_names b bound acc)); (__kayo_req_v2_exprs_names args bound __k_arg_6)) | (KExpr.Field a _) | (KExpr.Index a _) | (KExpr.Try a) | (KExpr.IsPat a _) | (KExpr.Neg a) | (KExpr.Not a) => ((__kayo_req_v2_expr_names a bound acc)) | (KExpr.Handle a arms) => (do let __k_fl_7 ← (pure arms); let __k_fi_8 ← ((__kayo_req_v2_expr_names a bound acc)); __k_fl_7.foldlM (fun s arm => (match arm with | (KHandleArm.Arm sp rhs) => (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_bind_state_pat_names_set sp bound)); (__kayo_req_v2_expr_names rhs __k_arg_9 s)))) __k_fi_8) | (KExpr.HandleEffect a binds) => (do let __k_fl_10 ← (KayoLift.kLift (__kayo_fn_effect_binds_vec binds)); let __k_fi_11 ← ((__kayo_req_v2_expr_names a bound acc)); __k_fl_10.foldlM (fun s b => ((__kayo_req_v2_expr_names (KExpr.Var (b).snd) bound s))) __k_fi_11) | (KExpr.Mul a b) | (KExpr.Div a b) | (KExpr.Rem a b) | (KExpr.Add a b) | (KExpr.Sub a b) | (KExpr.Concat a b) | (KExpr.Shl a b) | (KExpr.Shr a b) | (KExpr.BitAnd a b) | (KExpr.BitXor a b) | (KExpr.BitOr a b) | (KExpr.Eq a b) | (KExpr.Ne a b) | (KExpr.Lt a b) | (KExpr.Le a b) | (KExpr.Gt a b) | (KExpr.Ge a b) | (KExpr.And a b) | (KExpr.Or a b) | (KExpr.Implies a b) | (KExpr.Pipe a b) => (do let __k_arg_12 ← ((__kayo_req_v2_expr_names a bound acc)); (__kayo_req_v2_expr_names b bound __k_arg_12)) | (KExpr.If (KCondExpr.Wrap c) tb el) => (do let __k_lv_14 ← (do let __k_arg_13 ← ((__kayo_req_v2_expr_names c bound acc)); (__kayo_req_v2_block_names tb bound __k_arg_13)); (let s1 := __k_lv_14; (match el with | (Option.some x) => ((__kayo_req_v2_expr_names x bound s1)) | Option.none => (pure s1)))) | (KExpr.Match (KCondExpr.Wrap scr) arms) => (do let __k_fl_15 ← (pure arms); let __k_fi_16 ← ((__kayo_req_v2_expr_names scr bound acc)); __k_fl_15.foldlM (fun s arm => (match arm with | (KMatchArm.Arm p wh rhs) => (do let __k_lv_19 ← (match wh with | (Option.some wb) => (do let __k_arg_17 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p bound)); (__kayo_req_v2_block_scope wb __k_arg_17 s)) | Option.none => (do let __k_t1_18 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p bound)); pure (__k_t1_18, s))); (let __k_p1_20 := (__k_lv_19).1; let __k_p2_21 := (__k_lv_19).2; (let b2 := __k_p1_20; (let s2 := __k_p2_21; ((__kayo_req_v2_expr_names rhs b2 s2)))))))) __k_fi_16) | (KExpr.Lambda ps body) => (do let __k_arg_22 ← (KayoBody.lift (__kayo_fn_bind_pats_names_set (__kayo_fn_pat_list_vec ps) bound)); (__kayo_req_v2_expr_names body __k_arg_22 acc)) | (KExpr.Forall x dom body) | (KExpr.Exists x dom body) => (do let __k_arg_23 ← ((__kayo_req_v2_expr_names (KExpr.Var dom) bound acc)); (__kayo_req_v2_expr_names body (KayoSet.insert bound x) __k_arg_23)) | (KExpr.Let p t v body) => (do let __k_lv_24 ← (match t with | (Option.some ty) => (KayoBody.lift (__kayo_fn_v2_type_names ty acc)) | Option.none => (pure acc)); (let typed := __k_lv_24; (do let __k_arg_25 ← (KayoBody.lift (__kayo_fn_bind_pat_names_set p bound)); let __k_arg_26 ← ((__kayo_req_v2_expr_names v bound typed)); (__kayo_req_v2_expr_names body __k_arg_25 __k_arg_26)))) | _ => (pure acc))
def __kayo_body_v2_exprs_names (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_block_namesIn kayo_v2_block_namesOut Empty (KayoSet String) :=
  (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun s e => ((__kayo_req_v2_expr_names e bound s))) __k_fi_1)
def __kayo_body_v2_inits_names (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_block_namesIn kayo_v2_block_namesOut Empty (KayoSet String) :=
  (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun s f => (match f with | (KFieldInit.Shorthand n) => ((__kayo_req_v2_expr_names (KExpr.Var n) bound s)) | (KFieldInit.Init _ e) | (KFieldInit.Spread e) => ((__kayo_req_v2_expr_names e bound s)))) __k_fi_1)
def kayo_v2_block_names_body : kayo_v2_block_namesIn → KayoBody kayo_v2_block_namesIn kayo_v2_block_namesOut Empty kayo_v2_block_namesOut
  | .call_v2_block_names b bound acc => do let v ← __kayo_body_v2_block_names b bound acc; pure (.ret_v2_block_names v)
  | .call_v2_block_scope b bound acc => do let v ← __kayo_body_v2_block_scope b bound acc; pure (.ret_v2_block_scope v)
  | .call_v2_expr_names e bound acc => do let v ← __kayo_body_v2_expr_names e bound acc; pure (.ret_v2_expr_names v)
  | .call_v2_exprs_names es bound acc => do let v ← __kayo_body_v2_exprs_names es bound acc; pure (.ret_v2_exprs_names v)
  | .call_v2_inits_names fs bound acc => do let v ← __kayo_body_v2_inits_names fs bound acc; pure (.ret_v2_inits_names v)
def kayo_v2_block_names_step (r : kayo_v2_block_namesIn → Outcome kayo_v2_block_namesOut) (s : kayo_v2_block_namesIn) := (kayo_v2_block_names_body s).run r
theorem kayo_v2_block_names_fuel_mono : FuelMono (runFuel kayo_v2_block_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_block_names_body)
theorem kayo_v2_block_names_step_eq (__r : kayo_v2_block_namesIn → Outcome kayo_v2_block_namesOut) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    kayo_v2_block_names_step __r (.call_v2_block_names b bound acc) =
      KayoProg.run (do let v ← __kayo_body_v2_block_names b bound acc; pure (.ret_v2_block_names v)) __r := rfl
abbrev kayo_v2_block_scopeIn := kayo_v2_block_namesIn
abbrev kayo_v2_block_scopeOut := kayo_v2_block_namesOut
abbrev kayo_v2_block_scope_step := kayo_v2_block_names_step
theorem kayo_v2_block_scope_fuel_mono : FuelMono (runFuel kayo_v2_block_scope_step) := kayo_v2_block_names_fuel_mono
theorem kayo_v2_block_scope_step_eq (__r : kayo_v2_block_namesIn → Outcome kayo_v2_block_namesOut) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    kayo_v2_block_scope_step __r (.call_v2_block_scope b bound acc) =
      KayoProg.run (do let v ← __kayo_body_v2_block_scope b bound acc; pure (.ret_v2_block_scope v)) __r := rfl
abbrev kayo_v2_expr_namesIn := kayo_v2_block_namesIn
abbrev kayo_v2_expr_namesOut := kayo_v2_block_namesOut
abbrev kayo_v2_expr_names_step := kayo_v2_block_names_step
theorem kayo_v2_expr_names_fuel_mono : FuelMono (runFuel kayo_v2_expr_names_step) := kayo_v2_block_names_fuel_mono
theorem kayo_v2_expr_names_step_eq (__r : kayo_v2_block_namesIn → Outcome kayo_v2_block_namesOut) (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    kayo_v2_expr_names_step __r (.call_v2_expr_names e bound acc) =
      KayoProg.run (do let v ← __kayo_body_v2_expr_names e bound acc; pure (.ret_v2_expr_names v)) __r := rfl
abbrev kayo_v2_exprs_namesIn := kayo_v2_block_namesIn
abbrev kayo_v2_exprs_namesOut := kayo_v2_block_namesOut
abbrev kayo_v2_exprs_names_step := kayo_v2_block_names_step
theorem kayo_v2_exprs_names_fuel_mono : FuelMono (runFuel kayo_v2_exprs_names_step) := kayo_v2_block_names_fuel_mono
theorem kayo_v2_exprs_names_step_eq (__r : kayo_v2_block_namesIn → Outcome kayo_v2_block_namesOut) (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    kayo_v2_exprs_names_step __r (.call_v2_exprs_names es bound acc) =
      KayoProg.run (do let v ← __kayo_body_v2_exprs_names es bound acc; pure (.ret_v2_exprs_names v)) __r := rfl
abbrev kayo_v2_inits_namesIn := kayo_v2_block_namesIn
abbrev kayo_v2_inits_namesOut := kayo_v2_block_namesOut
abbrev kayo_v2_inits_names_step := kayo_v2_block_names_step
theorem kayo_v2_inits_names_fuel_mono : FuelMono (runFuel kayo_v2_inits_names_step) := kayo_v2_block_names_fuel_mono
theorem kayo_v2_inits_names_step_eq (__r : kayo_v2_block_namesIn → Outcome kayo_v2_block_namesOut) (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    kayo_v2_inits_names_step __r (.call_v2_inits_names fs bound acc) =
      KayoProg.run (do let v ← __kayo_body_v2_inits_names fs bound acc; pure (.ret_v2_inits_names v)) __r := rfl
def __kayo_fn_v2_block_names_fuel (fuel : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_block_names_step fuel (.call_v2_block_names b bound acc) with
  | .ret_v2_block_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_block_names := @__kayo_fn_v2_block_names_fuel
def __kayo_fn_v2_block_names (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_block_names_fuel defaultFuel b bound acc
def __kayo_fn_v2_block_scope_fuel (fuel : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome ((KayoSet String) × (KayoSet String)) := do
  match ← runFuel kayo_v2_block_names_step fuel (.call_v2_block_scope b bound acc) with
  | .ret_v2_block_scope v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_block_scope := @__kayo_fn_v2_block_scope_fuel
def __kayo_fn_v2_block_scope (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome ((KayoSet String) × (KayoSet String)) := __kayo_fn_v2_block_scope_fuel defaultFuel b bound acc
def __kayo_fn_v2_expr_names_fuel (fuel : Nat) (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_block_names_step fuel (.call_v2_expr_names e bound acc) with
  | .ret_v2_expr_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_expr_names := @__kayo_fn_v2_expr_names_fuel
def __kayo_fn_v2_expr_names (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_expr_names_fuel defaultFuel e bound acc
def __kayo_fn_v2_exprs_names_fuel (fuel : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_block_names_step fuel (.call_v2_exprs_names es bound acc) with
  | .ret_v2_exprs_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_exprs_names := @__kayo_fn_v2_exprs_names_fuel
def __kayo_fn_v2_exprs_names (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_exprs_names_fuel defaultFuel es bound acc
def __kayo_fn_v2_inits_names_fuel (fuel : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_block_names_step fuel (.call_v2_inits_names fs bound acc) with
  | .ret_v2_inits_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_inits_names := @__kayo_fn_v2_inits_names_fuel
def __kayo_fn_v2_inits_names (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_inits_names_fuel defaultFuel fs bound acc
end
@[expose] section
inductive kayo_v2_fn_namesIn where
  | call_v2_fn_names (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String))
inductive kayo_v2_fn_namesOut where
  | ret_v2_fn_names : (KayoSet String) → kayo_v2_fn_namesOut
abbrev __kayo_req_v2_fn_names {ε : Type} (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_fn_namesIn kayo_v2_fn_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_fn_names attrs req body bound acc)) fun
    | .ret_v2_fn_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_fn_names (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : KayoBody kayo_v2_fn_namesIn kayo_v2_fn_namesOut Empty (KayoSet String) :=
  (do let __k_lv_0 ← (match req with | (Option.some r) => (KayoBody.lift (__kayo_fn_v2_expr_names r bound acc)) | Option.none => (pure acc)); (let a0 := __k_lv_0; (do let __k_lv_3 ← (do let __k_fl_1 ← (pure attrs); let __k_fi_2 ← (pure a0); __k_fl_1.foldlM (fun s «at» => (match «at» with | (KAttr.Decreases d) => (KayoBody.lift (__kayo_fn_v2_expr_names d bound s)) | _ => (pure s))) __k_fi_2); (let a1 := __k_lv_3; (KayoBody.lift (__kayo_fn_v2_block_names body bound a1))))))
def kayo_v2_fn_names_body : kayo_v2_fn_namesIn → KayoBody kayo_v2_fn_namesIn kayo_v2_fn_namesOut Empty kayo_v2_fn_namesOut
  | .call_v2_fn_names attrs req body bound acc => do let v ← __kayo_body_v2_fn_names attrs req body bound acc; pure (.ret_v2_fn_names v)
def kayo_v2_fn_names_step (r : kayo_v2_fn_namesIn → Outcome kayo_v2_fn_namesOut) (s : kayo_v2_fn_namesIn) := (kayo_v2_fn_names_body s).run r
theorem kayo_v2_fn_names_fuel_mono : FuelMono (runFuel kayo_v2_fn_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_fn_names_body)
def __kayo_fn_v2_fn_names_fuel (fuel : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_fn_names_step fuel (.call_v2_fn_names attrs req body bound acc) with
  | .ret_v2_fn_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_fn_names := @__kayo_fn_v2_fn_names_fuel
def __kayo_fn_v2_fn_names (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_fn_names_fuel defaultFuel attrs req body bound acc
end
@[expose] section
inductive kayo_v2_call_args_namesIn where
  | call_v2_call_args_names (a : KOptCallArgs) (acc : (KayoSet String))
inductive kayo_v2_call_args_namesOut where
  | ret_v2_call_args_names : (KayoSet String) → kayo_v2_call_args_namesOut
abbrev __kayo_req_v2_call_args_names {ε : Type} (a : KOptCallArgs) (acc : (KayoSet String)) : KayoBody kayo_v2_call_args_namesIn kayo_v2_call_args_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_call_args_names a acc)) fun
    | .ret_v2_call_args_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_call_args_names (a : KOptCallArgs) (acc : (KayoSet String)) : KayoBody kayo_v2_call_args_namesIn kayo_v2_call_args_namesOut Empty (KayoSet String) :=
  (match a with | (KOptCallArgs.None ) => (pure acc) | (KOptCallArgs.Some es) => (KayoBody.lift (__kayo_fn_v2_exprs_names es (KayoSet.empty : KayoSet String) acc)))
def kayo_v2_call_args_names_body : kayo_v2_call_args_namesIn → KayoBody kayo_v2_call_args_namesIn kayo_v2_call_args_namesOut Empty kayo_v2_call_args_namesOut
  | .call_v2_call_args_names a acc => do let v ← __kayo_body_v2_call_args_names a acc; pure (.ret_v2_call_args_names v)
def kayo_v2_call_args_names_step (r : kayo_v2_call_args_namesIn → Outcome kayo_v2_call_args_namesOut) (s : kayo_v2_call_args_namesIn) := (kayo_v2_call_args_names_body s).run r
theorem kayo_v2_call_args_names_fuel_mono : FuelMono (runFuel kayo_v2_call_args_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_call_args_names_body)
def __kayo_fn_v2_call_args_names_fuel (fuel : Nat) (a : KOptCallArgs) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_call_args_names_step fuel (.call_v2_call_args_names a acc) with
  | .ret_v2_call_args_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_call_args_names := @__kayo_fn_v2_call_args_names_fuel
def __kayo_fn_v2_call_args_names (a : KOptCallArgs) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_call_args_names_fuel defaultFuel a acc
end
def __kayo_fn_v2_stmts_block (stmts : (List KStmt)) : KayoRes KBlock :=
  (match stmts with | [] => (pure KBlock.Empty) | (st :: rest) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_v2_stmts_block rest)); pure (KBlock.StmtSeq st __k_ca_0)))
@[expose] section
inductive kayo_v2_grammar_rhs_namesIn where
  | call_v2_grammar_rhs_names (rhs : KGrammarRhs) (acc : (KayoSet String))
inductive kayo_v2_grammar_rhs_namesOut where
  | ret_v2_grammar_rhs_names : (KayoSet String) → kayo_v2_grammar_rhs_namesOut
abbrev __kayo_req_v2_grammar_rhs_names {ε : Type} (rhs : KGrammarRhs) (acc : (KayoSet String)) : KayoBody kayo_v2_grammar_rhs_namesIn kayo_v2_grammar_rhs_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_grammar_rhs_names rhs acc)) fun
    | .ret_v2_grammar_rhs_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_grammar_rhs_names (rhs : KGrammarRhs) (acc : (KayoSet String)) : KayoBody kayo_v2_grammar_rhs_namesIn kayo_v2_grammar_rhs_namesOut Empty (KayoSet String) :=
  (match rhs with | (KGrammarRhs.Guarded inner stmts) => (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_v2_stmts_block stmts)); let __k_arg_1 ← ((__kayo_req_v2_grammar_rhs_names inner acc)); KayoBody.lift (__kayo_fn_v2_block_names __k_arg_0 (KayoSet.empty : KayoSet String) __k_arg_1)) | _ => (pure acc))
def kayo_v2_grammar_rhs_names_body : kayo_v2_grammar_rhs_namesIn → KayoBody kayo_v2_grammar_rhs_namesIn kayo_v2_grammar_rhs_namesOut Empty kayo_v2_grammar_rhs_namesOut
  | .call_v2_grammar_rhs_names rhs acc => do let v ← __kayo_body_v2_grammar_rhs_names rhs acc; pure (.ret_v2_grammar_rhs_names v)
def kayo_v2_grammar_rhs_names_step (r : kayo_v2_grammar_rhs_namesIn → Outcome kayo_v2_grammar_rhs_namesOut) (s : kayo_v2_grammar_rhs_namesIn) := (kayo_v2_grammar_rhs_names_body s).run r
theorem kayo_v2_grammar_rhs_names_fuel_mono : FuelMono (runFuel kayo_v2_grammar_rhs_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_grammar_rhs_names_body)
def __kayo_fn_v2_grammar_rhs_names_fuel (fuel : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_grammar_rhs_names_step fuel (.call_v2_grammar_rhs_names rhs acc) with
  | .ret_v2_grammar_rhs_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_grammar_rhs_names := @__kayo_fn_v2_grammar_rhs_names_fuel
def __kayo_fn_v2_grammar_rhs_names (rhs : KGrammarRhs) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_grammar_rhs_names_fuel defaultFuel rhs acc
end
@[expose] section
inductive kayo_v2_grammar_syms_namesIn where
  | call_v2_grammar_syms_names (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String))
inductive kayo_v2_grammar_syms_namesOut where
  | ret_v2_grammar_syms_names : (KayoSet String) → kayo_v2_grammar_syms_namesOut
abbrev __kayo_req_v2_grammar_syms_names {ε : Type} (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String)) : KayoBody kayo_v2_grammar_syms_namesIn kayo_v2_grammar_syms_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_grammar_syms_names syms rhs acc)) fun
    | .ret_v2_grammar_syms_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_grammar_syms_names (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String)) : KayoBody kayo_v2_grammar_syms_namesIn kayo_v2_grammar_syms_namesOut Empty (KayoSet String) :=
  (do let __k_fl_0 ← (pure syms); let __k_fi_1 ← (KayoBody.lift (__kayo_fn_v2_grammar_rhs_names rhs acc)); __k_fl_0.foldlM (fun s sym => (match sym with | (KGrammarSym.TypedCall _ _ args) => (KayoBody.lift (__kayo_fn_v2_exprs_names args (KayoSet.empty : KayoSet String) s)) | (KGrammarSym.ByteRead _ _ _ args) => (KayoBody.lift (__kayo_fn_v2_call_args_names args s)) | _ => (pure s))) __k_fi_1)
def kayo_v2_grammar_syms_names_body : kayo_v2_grammar_syms_namesIn → KayoBody kayo_v2_grammar_syms_namesIn kayo_v2_grammar_syms_namesOut Empty kayo_v2_grammar_syms_namesOut
  | .call_v2_grammar_syms_names syms rhs acc => do let v ← __kayo_body_v2_grammar_syms_names syms rhs acc; pure (.ret_v2_grammar_syms_names v)
def kayo_v2_grammar_syms_names_step (r : kayo_v2_grammar_syms_namesIn → Outcome kayo_v2_grammar_syms_namesOut) (s : kayo_v2_grammar_syms_namesIn) := (kayo_v2_grammar_syms_names_body s).run r
theorem kayo_v2_grammar_syms_names_fuel_mono : FuelMono (runFuel kayo_v2_grammar_syms_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_grammar_syms_names_body)
def __kayo_fn_v2_grammar_syms_names_fuel (fuel : Nat) (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_grammar_syms_names_step fuel (.call_v2_grammar_syms_names syms rhs acc) with
  | .ret_v2_grammar_syms_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_grammar_syms_names := @__kayo_fn_v2_grammar_syms_names_fuel
def __kayo_fn_v2_grammar_syms_names (syms : (List KGrammarSym)) (rhs : KGrammarRhs) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_grammar_syms_names_fuel defaultFuel syms rhs acc
end
@[expose] section
inductive kayo_v2_grammar_namesIn where
  | call_v2_grammar_names (ds : (List KGrammarItemDecl)) (acc : (KayoSet String))
inductive kayo_v2_grammar_namesOut where
  | ret_v2_grammar_names : (KayoSet String) → kayo_v2_grammar_namesOut
abbrev __kayo_req_v2_grammar_names {ε : Type} (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) : KayoBody kayo_v2_grammar_namesIn kayo_v2_grammar_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_grammar_names ds acc)) fun
    | .ret_v2_grammar_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_grammar_names (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) : KayoBody kayo_v2_grammar_namesIn kayo_v2_grammar_namesOut Empty (KayoSet String) :=
  (do let __k_fl_0 ← (pure ds); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun s d => (match d with | (KGrammarItemDecl.RuleEmpty rhs) => (KayoBody.lift (__kayo_fn_v2_grammar_rhs_names rhs s)) | (KGrammarItemDecl.RuleLead sym syms rhs) => (KayoBody.lift (__kayo_fn_v2_grammar_syms_names ([sym] ++ syms) rhs s)) | (KGrammarItemDecl.IdentRule _ tail) => (match tail with | (KGrammarIdentTail.NonTermBlock _ sub) | (KGrammarIdentTail.NonTermBlockSelf sub) | (KGrammarIdentTail.ParamNonTermBlock _ _ sub) => ((__kayo_req_v2_grammar_names sub s)) | (KGrammarIdentTail.TypedCallRule _ args syms rhs) => (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_v2_exprs_names args (KayoSet.empty : KayoSet String) s)); KayoBody.lift (__kayo_fn_v2_grammar_syms_names syms rhs __k_arg_2)) | (KGrammarIdentTail.ByteReadRule _ _ args syms rhs) => (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_v2_call_args_names args s)); KayoBody.lift (__kayo_fn_v2_grammar_syms_names syms rhs __k_arg_3)) | (KGrammarIdentTail.TokVariantRule _ _ syms rhs) | (KGrammarIdentTail.TypedSep0Rule _ _ syms rhs) | (KGrammarIdentTail.TypedSep1Rule _ _ syms rhs) | (KGrammarIdentTail.TypedSep0TrailingRule _ _ syms rhs) | (KGrammarIdentTail.TypedSep1TrailingRule _ _ syms rhs) => (KayoBody.lift (__kayo_fn_v2_grammar_syms_names syms rhs s)) | (KGrammarIdentTail.TokCapRule _ syms rhs) | (KGrammarIdentTail.TypedOneRule _ syms rhs) | (KGrammarIdentTail.TypedOptRule _ syms rhs) | (KGrammarIdentTail.TypedMany0Rule _ syms rhs) | (KGrammarIdentTail.TypedMany1Rule _ syms rhs) | (KGrammarIdentTail.NonTermRule syms rhs) => (KayoBody.lift (__kayo_fn_v2_grammar_syms_names syms rhs s))) | _ => (pure s))) __k_fi_1)
def kayo_v2_grammar_names_body : kayo_v2_grammar_namesIn → KayoBody kayo_v2_grammar_namesIn kayo_v2_grammar_namesOut Empty kayo_v2_grammar_namesOut
  | .call_v2_grammar_names ds acc => do let v ← __kayo_body_v2_grammar_names ds acc; pure (.ret_v2_grammar_names v)
def kayo_v2_grammar_names_step (r : kayo_v2_grammar_namesIn → Outcome kayo_v2_grammar_namesOut) (s : kayo_v2_grammar_namesIn) := (kayo_v2_grammar_names_body s).run r
theorem kayo_v2_grammar_names_fuel_mono : FuelMono (runFuel kayo_v2_grammar_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_grammar_names_body)
def __kayo_fn_v2_grammar_names_fuel (fuel : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_grammar_names_step fuel (.call_v2_grammar_names ds acc) with
  | .ret_v2_grammar_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_grammar_names := @__kayo_fn_v2_grammar_names_fuel
def __kayo_fn_v2_grammar_names (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_grammar_names_fuel defaultFuel ds acc
end
@[expose] section
inductive kayo_v2_diffs_namesIn where
  | call_v2_diffs_names (ds : (List KTapeDiff)) (acc : (KayoSet String))
inductive kayo_v2_diffs_namesOut where
  | ret_v2_diffs_names : (KayoSet String) → kayo_v2_diffs_namesOut
abbrev __kayo_req_v2_diffs_names {ε : Type} (ds : (List KTapeDiff)) (acc : (KayoSet String)) : KayoBody kayo_v2_diffs_namesIn kayo_v2_diffs_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_diffs_names ds acc)) fun
    | .ret_v2_diffs_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_diffs_names (ds : (List KTapeDiff)) (acc : (KayoSet String)) : KayoBody kayo_v2_diffs_namesIn kayo_v2_diffs_namesOut Empty (KayoSet String) :=
  (do let __k_fl_0 ← (pure ds); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun s d => (match d with | (KTapeDiff.Write _ _ e) => (KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) s)) | (KTapeDiff.Read _ _) => (pure s))) __k_fi_1)
def kayo_v2_diffs_names_body : kayo_v2_diffs_namesIn → KayoBody kayo_v2_diffs_namesIn kayo_v2_diffs_namesOut Empty kayo_v2_diffs_namesOut
  | .call_v2_diffs_names ds acc => do let v ← __kayo_body_v2_diffs_names ds acc; pure (.ret_v2_diffs_names v)
def kayo_v2_diffs_names_step (r : kayo_v2_diffs_namesIn → Outcome kayo_v2_diffs_namesOut) (s : kayo_v2_diffs_namesIn) := (kayo_v2_diffs_names_body s).run r
theorem kayo_v2_diffs_names_fuel_mono : FuelMono (runFuel kayo_v2_diffs_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_diffs_names_body)
def __kayo_fn_v2_diffs_names_fuel (fuel : Nat) (ds : (List KTapeDiff)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_diffs_names_step fuel (.call_v2_diffs_names ds acc) with
  | .ret_v2_diffs_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_diffs_names := @__kayo_fn_v2_diffs_names_fuel
def __kayo_fn_v2_diffs_names (ds : (List KTapeDiff)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_diffs_names_fuel defaultFuel ds acc
end
@[expose] section
inductive kayo_v2_state_expr_namesIn where
  | call_v2_state_expr_names (se : KStateExpr) (acc : (KayoSet String))
inductive kayo_v2_state_expr_namesOut where
  | ret_v2_state_expr_names : (KayoSet String) → kayo_v2_state_expr_namesOut
abbrev __kayo_req_v2_state_expr_names {ε : Type} (se : KStateExpr) (acc : (KayoSet String)) : KayoBody kayo_v2_state_expr_namesIn kayo_v2_state_expr_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_state_expr_names se acc)) fun
    | .ret_v2_state_expr_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_state_expr_names (se : KStateExpr) (acc : (KayoSet String)) : KayoBody kayo_v2_state_expr_namesIn kayo_v2_state_expr_namesOut Empty (KayoSet String) :=
  (match se with | (KStateExpr.Unit _) => (pure acc) | (KStateExpr.Tuple _ es) => (KayoBody.lift (__kayo_fn_v2_exprs_names es (KayoSet.empty : KayoSet String) acc)) | (KStateExpr.Struct _ fs) => (KayoBody.lift (__kayo_fn_v2_inits_names fs (KayoSet.empty : KayoSet String) acc)) | (KStateExpr.If (KCondExpr.Wrap c) a b) => (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_v2_expr_names c (KayoSet.empty : KayoSet String) acc)); (__kayo_req_v2_state_expr_names a __k_arg_0)); (__kayo_req_v2_state_expr_names b __k_arg_1)) | (KStateExpr.Match (KCondExpr.Wrap c) arms) => (do let __k_fl_2 ← (pure arms); let __k_fi_3 ← (KayoBody.lift (__kayo_fn_v2_expr_names c (KayoSet.empty : KayoSet String) acc)); __k_fl_2.foldlM (fun s arm => (match arm with | (KStateMatchArm.Arm _ x) => ((__kayo_req_v2_state_expr_names x s)))) __k_fi_3))
def kayo_v2_state_expr_names_body : kayo_v2_state_expr_namesIn → KayoBody kayo_v2_state_expr_namesIn kayo_v2_state_expr_namesOut Empty kayo_v2_state_expr_namesOut
  | .call_v2_state_expr_names se acc => do let v ← __kayo_body_v2_state_expr_names se acc; pure (.ret_v2_state_expr_names v)
def kayo_v2_state_expr_names_step (r : kayo_v2_state_expr_namesIn → Outcome kayo_v2_state_expr_namesOut) (s : kayo_v2_state_expr_namesIn) := (kayo_v2_state_expr_names_body s).run r
theorem kayo_v2_state_expr_names_fuel_mono : FuelMono (runFuel kayo_v2_state_expr_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_state_expr_names_body)
def __kayo_fn_v2_state_expr_names_fuel (fuel : Nat) (se : KStateExpr) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_state_expr_names_step fuel (.call_v2_state_expr_names se acc) with
  | .ret_v2_state_expr_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_state_expr_names := @__kayo_fn_v2_state_expr_names_fuel
def __kayo_fn_v2_state_expr_names (se : KStateExpr) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_state_expr_names_fuel defaultFuel se acc
end
@[expose] section
inductive kayo_v2_rule_namesIn where
  | call_v2_rule_names (r : KRuleDecl) (acc : (KayoSet String))
inductive kayo_v2_rule_namesOut where
  | ret_v2_rule_names : (KayoSet String) → kayo_v2_rule_namesOut
abbrev __kayo_req_v2_rule_names {ε : Type} (r : KRuleDecl) (acc : (KayoSet String)) : KayoBody kayo_v2_rule_namesIn kayo_v2_rule_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_rule_names r acc)) fun
    | .ret_v2_rule_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_rule_names (r : KRuleDecl) (acc : (KayoSet String)) : KayoBody kayo_v2_rule_namesIn kayo_v2_rule_namesOut Empty (KayoSet String) :=
  (match r with | (KRuleDecl.Pure _ _ _ e) => (KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) acc)) | (KRuleDecl.Rule _ _ _ body wh) => (do let __k_lv_0 ← (match wh with | (Option.some b) => (KayoBody.lift (__kayo_fn_v2_block_names b (KayoSet.empty : KayoSet String) acc)) | Option.none => (pure acc)); (let a1 := __k_lv_0; (match body with | (KRuleBody.Plain ds) => (KayoBody.lift (__kayo_fn_v2_diffs_names ds a1)) | (KRuleBody.TransTuple _ _ es ds) => (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_v2_exprs_names es (KayoSet.empty : KayoSet String) a1)); KayoBody.lift (__kayo_fn_v2_diffs_names ds __k_arg_1)) | (KRuleBody.TransIf _ c a b ds) => (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_v2_state_expr_names (KStateExpr.If c a b) a1)); KayoBody.lift (__kayo_fn_v2_diffs_names ds __k_arg_2)) | (KRuleBody.TransMatch _ c arms ds) => (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_v2_state_expr_names (KStateExpr.Match c arms) a1)); KayoBody.lift (__kayo_fn_v2_diffs_names ds __k_arg_3)) | (KRuleBody.TransBrace _ _ tis second) => (do let __k_lv_7 ← (do let __k_fl_4 ← (pure tis); let __k_fi_5 ← (pure a1); __k_fl_4.foldlM (fun s ti => (match ti with | (KTapeOrInit.ReadOrInit _ x) | (KTapeOrInit.WriteWild _ x) => (KayoBody.lift (__kayo_fn_v2_expr_names x (KayoSet.empty : KayoSet String) s)) | (KTapeOrInit.WriteExpr _ x y) => (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_v2_expr_names x (KayoSet.empty : KayoSet String) s)); KayoBody.lift (__kayo_fn_v2_expr_names y (KayoSet.empty : KayoSet String) __k_arg_6)) | (KTapeOrInit.ReadWild _) => (pure s))) __k_fi_5); (let a2 := __k_lv_7; (match second with | (KRuleSecondBrace.None ) => (pure a2) | (KRuleSecondBrace.Diffs ds) => (KayoBody.lift (__kayo_fn_v2_diffs_names ds a2)))))))))
def kayo_v2_rule_names_body : kayo_v2_rule_namesIn → KayoBody kayo_v2_rule_namesIn kayo_v2_rule_namesOut Empty kayo_v2_rule_namesOut
  | .call_v2_rule_names r acc => do let v ← __kayo_body_v2_rule_names r acc; pure (.ret_v2_rule_names v)
def kayo_v2_rule_names_step (r : kayo_v2_rule_namesIn → Outcome kayo_v2_rule_namesOut) (s : kayo_v2_rule_namesIn) := (kayo_v2_rule_names_body s).run r
theorem kayo_v2_rule_names_fuel_mono : FuelMono (runFuel kayo_v2_rule_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_rule_names_body)
def __kayo_fn_v2_rule_names_fuel (fuel : Nat) (r : KRuleDecl) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_rule_names_step fuel (.call_v2_rule_names r acc) with
  | .ret_v2_rule_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_rule_names := @__kayo_fn_v2_rule_names_fuel
def __kayo_fn_v2_rule_names (r : KRuleDecl) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_rule_names_fuel defaultFuel r acc
end
@[expose] section
inductive kayo_v2_exec_namesIn where
  | call_v2_exec_names (item : KTopItem)
inductive kayo_v2_exec_namesOut where
  | ret_v2_exec_names : (KayoSet String) → kayo_v2_exec_namesOut
abbrev __kayo_req_v2_exec_names {ε : Type} (item : KTopItem) : KayoBody kayo_v2_exec_namesIn kayo_v2_exec_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_exec_names item)) fun
    | .ret_v2_exec_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_exec_names (item : KTopItem) : KayoBody kayo_v2_exec_namesIn kayo_v2_exec_namesOut Empty (KayoSet String) :=
  (match item with | (KTopItem.Fn (KFnDecl.Fn attrs _ _ _ _ req body)) | (KTopItem.Fn (KFnDecl.TransparentFn attrs _ _ _ _ req body)) | (KTopItem.Fn (KFnDecl.PartialFn attrs _ _ _ _ req body)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn attrs _ _ _ _ req body)) => (KayoBody.lift (__kayo_fn_v2_fn_names attrs req body (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String))) | (KTopItem.Const _ _ v) => (KayoBody.lift (__kayo_fn_v2_expr_names v (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String))) | (KTopItem.Query _ _ _ body) => (KayoBody.lift (__kayo_fn_v2_block_names body (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String))) | (KTopItem.Grammar _ _ _ ds) => (KayoBody.lift (__kayo_fn_v2_grammar_names ds (KayoSet.empty : KayoSet String))) | (KTopItem.Machine (KMachineDecl.Machine _ _ _ _ mitems)) | (KTopItem.Machine (KMachineDecl.Typed _ _ _ _ _ mitems)) => (do let __k_fl_0 ← (pure mitems); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun s mi => (match mi with | (KMachineItem.Rule r) => (KayoBody.lift (__kayo_fn_v2_rule_names r s)) | _ => (pure s))) __k_fi_1) | _ => (pure (KayoSet.empty : KayoSet String)))
def kayo_v2_exec_names_body : kayo_v2_exec_namesIn → KayoBody kayo_v2_exec_namesIn kayo_v2_exec_namesOut Empty kayo_v2_exec_namesOut
  | .call_v2_exec_names item => do let v ← __kayo_body_v2_exec_names item; pure (.ret_v2_exec_names v)
def kayo_v2_exec_names_step (r : kayo_v2_exec_namesIn → Outcome kayo_v2_exec_namesOut) (s : kayo_v2_exec_namesIn) := (kayo_v2_exec_names_body s).run r
theorem kayo_v2_exec_names_fuel_mono : FuelMono (runFuel kayo_v2_exec_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_exec_names_body)
def __kayo_fn_v2_exec_names_fuel (fuel : Nat) (item : KTopItem) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_exec_names_step fuel (.call_v2_exec_names item) with
  | .ret_v2_exec_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_exec_names := @__kayo_fn_v2_exec_names_fuel
def __kayo_fn_v2_exec_names (item : KTopItem) : Outcome (KayoSet String) := __kayo_fn_v2_exec_names_fuel defaultFuel item
end
def __kayo_fn_v2_relation_hit (names : (KayoSet String)) (rels : (List (String × Bool))) : KayoRes (Except String Unit) :=
  kayoFinishErr ((do let __k_fl_0 ← (pure rels); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev rel => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); kayoUnwrapErr __k_tr_2); (if (!(KayoSet.contains names (rel).fst)) then (pure (Except.ok ())) else (if (rel).snd then (pure (Except.error "proof-only-relation-in-exec")) else (pure (Except.error "relation-in-exec")))))) __k_fi_1) : KayoErr String (Except String Unit))
@[expose] section
inductive kayo_v2_test_namesIn where
  | call_v2_test_names (t : KTestDecl)
inductive kayo_v2_test_namesOut where
  | ret_v2_test_names : (KayoSet String) → kayo_v2_test_namesOut
abbrev __kayo_req_v2_test_names {ε : Type} (t : KTestDecl) : KayoBody kayo_v2_test_namesIn kayo_v2_test_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_test_names t)) fun
    | .ret_v2_test_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_test_names (t : KTestDecl) : KayoBody kayo_v2_test_namesIn kayo_v2_test_namesOut Empty (KayoSet String) :=
  (do let __k_lv_0 ← (pure t); (match __k_lv_0 with | KTestDecl.Test __k_cv_5 __k_cv_6 __k_cv_7 => (let binds := __k_cv_6; (let body := __k_cv_7; (do let __k_lv_4 ← (match binds with | (Option.some (KOptWith.With bs)) => (do let __k_fl_1 ← (pure bs); let __k_fi_2 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_1.foldlM (fun s b => (match b with | (KHookBind.Bind _ _ args result) => (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_v2_exprs_names args (KayoSet.empty : KayoSet String) s)); KayoBody.lift (__kayo_fn_v2_expr_names result (KayoSet.empty : KayoSet String) __k_arg_3)))) __k_fi_2) | Option.none => (pure (KayoSet.empty : KayoSet String))); (let a0 := __k_lv_4; (KayoBody.lift (__kayo_fn_v2_block_names body (KayoSet.empty : KayoSet String) a0))))))))
def kayo_v2_test_names_body : kayo_v2_test_namesIn → KayoBody kayo_v2_test_namesIn kayo_v2_test_namesOut Empty kayo_v2_test_namesOut
  | .call_v2_test_names t => do let v ← __kayo_body_v2_test_names t; pure (.ret_v2_test_names v)
def kayo_v2_test_names_step (r : kayo_v2_test_namesIn → Outcome kayo_v2_test_namesOut) (s : kayo_v2_test_namesIn) := (kayo_v2_test_names_body s).run r
theorem kayo_v2_test_names_fuel_mono : FuelMono (runFuel kayo_v2_test_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_test_names_body)
def __kayo_fn_v2_test_names_fuel (fuel : Nat) (t : KTestDecl) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_test_names_step fuel (.call_v2_test_names t) with
  | .ret_v2_test_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_test_names := @__kayo_fn_v2_test_names_fuel
def __kayo_fn_v2_test_names (t : KTestDecl) : Outcome (KayoSet String) := __kayo_fn_v2_test_names_fuel defaultFuel t
end
def __kayo_fn_v2_check_relations (items : (List KTopItem)) (tests : (List KTestDecl)) (rels : (List (String × Bool))) : Outcome (Except String Unit) :=
  (KayoBody.finish ((if ((UInt64.ofNat (rels).length) == (0 : UInt64)) then (pure (Except.ok ())) else (do let __k_lv_6 ← (do let __k_tr_0 ← (do let __k_fl_1 ← (pure items); let __k_fi_2 ← (pure (Except.ok ())); __k_fl_1.foldlM (fun prev it => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure prev); KayoBody.err __k_tr_3); (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_v2_exec_names it)); KayoLift.kLift (__kayo_fn_v2_relation_hit __k_arg_5 rels)))) __k_fi_2); KayoBody.err __k_tr_0); (do let __k_fl_7 ← (pure tests); let __k_fi_8 ← (pure (Except.ok ())); __k_fl_7.foldlM (fun prev t => (do let __k_lv_10 ← (do let __k_tr_9 ← (pure prev); KayoBody.err __k_tr_9); (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_v2_test_names t)); KayoLift.kLift (__kayo_fn_v2_relation_hit __k_arg_11 rels)))) __k_fi_8))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_check_transparent (pub_items : (List KTopItem)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_5 ← (do let __k_tr_0 ← (do let __k_fl_1 ← (KayoLift.kLift (__kayo_fn_strip_pub pub_items)); let __k_fi_2 ← (pure (Except.ok ())); __k_fl_1.foldlM (fun prev it => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure prev); KayoBody.err __k_tr_3); (match it with | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ _ _ _ _ _ _)) => (pure (Except.error "transparent-partial-fn")) | _ => (pure (Except.ok ()))))) __k_fi_2); KayoBody.err __k_tr_0); (do let __k_lv_10 ← (do let __k_fl_6 ← (pure pub_items); let __k_fi_7 ← (pure ([] : List String)); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_9 ← (match it with | (KTopItem.Pub _) => (pure Option.none) | _ => (KayoLift.kLift (__kayo_fn_top_item_name it))); (match __k_scrut_9 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_7); (let «private» := __k_lv_10; (do let __k_fl_11 ← (pure pub_items); let __k_fi_12 ← (pure (Except.ok ())); __k_fl_11.foldlM (fun prev it => (do let __k_lv_14 ← (do let __k_tr_13 ← (pure prev); KayoBody.err __k_tr_13); (match it with | (KTopItem.Pub (KTopItem.Fn (KFnDecl.TransparentFn attrs n tps ps rt req body))) => (do let __k_lv_15 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params tps))); (let tparams := __k_lv_15; (do let __k_lv_18 ← (do let __k_fl_16 ← (pure (__kayo_fn_all_params ps)); let __k_fi_17 ← (KayoBody.lift (__kayo_fn_v2_type_names rt (KayoSet.empty : KayoSet String))); __k_fl_16.foldlM (fun s t => (KayoBody.lift (__kayo_fn_v2_type_names t s))) __k_fi_17); (let sig := __k_lv_18; (do let __k_lv_20 ← (do let __k_arg_19 ← (KayoLift.kLift (__kayo_fn_bind_params_names_set ps (KayoSet.empty : KayoSet String))); KayoBody.lift (__kayo_fn_v2_fn_names attrs req body __k_arg_19 sig)); (let refs := __k_lv_20; (do let __k_if_25 ← (do let __k_fl_21 ← (pure «private»); let __k_fi_22 ← (pure false); __k_fl_21.foldlM (fun bad x => (if bad then pure true else (do let __k_sc_23 ← (if (x != n) then (pure (KayoSet.contains refs x)) else pure false); if __k_sc_23 then (do let __k_nb_24 ← (KayoLift.kLift (__kayo_fn_list_contains_str tparams x)); pure (!__k_nb_24)) else pure false))) __k_fi_22); if __k_if_25 then (pure (Except.error "transparent-private-ref")) else (pure (Except.ok ()))))))))) | _ => (pure (Except.ok ()))))) __k_fi_12)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_has_flag (attrs : (List KAttr)) (flag : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found a => (match a with | (KAttr.Flag f) => (if found then pure true else (pure (f == flag))) | _ => (pure found))) __k_fi_1) : Id Bool)
def __kayo_fn_v2_tape_groups (items : (List KTopItem)) : (KayoMap String (List KTapeDecl)) :=
  Id.run ((do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String (List KTapeDecl))); __k_fl_0.foldlM (fun g it => (match it with | (KTopItem.TapesGroup n ts) => (pure (KayoMap.insert g n ts)) | _ => (pure g))) __k_fi_1) : Id (KayoMap String (List KTapeDecl)))
def __kayo_fn_v2_decls (items : (List KTopItem)) : KayoRes V2Decls :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ({ abis := (KayoMap.empty : KayoMap String ((List KGenericParam) × (List KAbiItem))), effects := (KayoMap.empty : KayoMap String ((List KGenericParam) × (List KAbiItem))), machines := (KayoMap.empty : KayoMap String KMachineDecl), kinds := (KayoSet.empty : KayoSet String), variants := (KayoMap.empty : KayoMap String (List String)), relations := (KayoMap.empty : KayoMap String (List KType)), rel_flags := ([] : List (String × Bool)), fns := (KayoMap.empty : KayoMap String ((List KType) × KType)), groups := (__kayo_fn_v2_tape_groups items) } : V2Decls)); __k_fl_0.foldlM (fun d it => (match it with | (KTopItem.Abi n g its) => (pure ({ d with abis := (KayoMap.insert (d).abis n ((__kayo_fn_v2_generic_params g), its)) } : V2Decls)) | (KTopItem.Effect n g hs) => (do let __k_lv_6 ← (do let __k_fl_2 ← (pure hs); let __k_fi_3 ← (pure ([] : List KAbiItem)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let h := __fold_el_1; (do let __k_e_5 ← (match h with | (KHookItem.FnSig _ op ps rt) => (pure (KAbiItem.FnSig op ps rt)) | (KHookItem.Law l) => (pure (KAbiItem.Law l))); pure (__fold_acc_0 ++ [__k_e_5])))) __k_fi_3); (let its := __k_lv_6; (pure ({ d with effects := (KayoMap.insert (d).effects n ((__kayo_fn_v2_generic_params g), its)), kinds := (KayoSet.insert (d).kinds n) } : V2Decls)))) | (KTopItem.Machine md) => (do let __k_lv_7 ← (KayoLift.kLift (__kayo_fn_v2_machine_name md)); (let n := __k_lv_7; (pure ({ d with machines := (KayoMap.insert (d).machines n md), kinds := (KayoSet.insert (d).kinds n) } : V2Decls)))) | (KTopItem.Struct n _ _) | (KTopItem.LinearStruct n _ _) | (KTopItem.AffineStruct n _ _) => (pure ({ d with kinds := (KayoSet.insert (d).kinds n) } : V2Decls)) | (KTopItem.Enum n _ vs) => (do let __k_sf_12 ← (do let __k_v_11 ← (do let __k_fl_8 ← (pure vs); let __k_fi_9 ← (pure ([] : List String)); __k_fl_8.foldlM (fun __fold_acc_2 __fold_el_3 => (let v := __fold_el_3; (pure (__fold_acc_2 ++ [(__kayo_fn_variant_name v)])))) __k_fi_9); pure (KayoMap.insert (d).variants n __k_v_11)); pure ({ d with kinds := (KayoSet.insert (d).kinds n), variants := __k_sf_12 } : V2Decls)) | (KTopItem.Relation attrs n ps) => (pure ({ d with relations := (KayoMap.insert (d).relations n (__kayo_fn_all_params ps)), rel_flags := ((d).rel_flags ++ [(n, (__kayo_fn_v2_has_flag attrs "proof_only"))]) } : V2Decls)) | (KTopItem.Fn (KFnDecl.Fn _ n _ ps rt _ _)) | (KTopItem.Fn (KFnDecl.TransparentFn _ n _ ps rt _ _)) | (KTopItem.Fn (KFnDecl.PartialFn _ n _ ps rt _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ n _ ps rt _ _)) => (pure ({ d with fns := (KayoMap.insert (d).fns n ((__kayo_fn_all_params ps), rt)) } : V2Decls)) | _ => (pure d))) __k_fi_1)
def __kayo_fn_v2_law_name (l : KLawDecl) : KayoRes String :=
  (match l with | (KLawDecl.Law n _) | (KLawDecl.LawUsing n _ _) | (KLawDecl.Premise n _ _) => (pure n))
def __kayo_fn_v2_find_group (items : (List KTopItem)) (g : String) : KayoRes (Option (Bool × (String × (List String)))) :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun found it => (let __k_scrut_2 := (found, it); (match __k_scrut_2 with | (Option.none, (KTopItem.LawGroup n v ls)) => (if (n == g) then (do let __k_arg_9 ← (do let __k_t2_8 ← (do let __k_t2_7 ← (do let __k_fl_3 ← (pure ls); let __k_fi_4 ← (pure ([] : List String)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let l := __fold_el_1; (do let __k_e_6 ← (KayoLift.kLift (__kayo_fn_v2_law_name l)); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_4); pure (v, __k_t2_7)); pure (false, __k_t2_8)); pure (Option.some __k_arg_9)) else (pure Option.none)) | (Option.none, (KTopItem.Pub (KTopItem.LawGroup n v ls))) => (if (n == g) then (do let __k_arg_16 ← (do let __k_t2_15 ← (do let __k_t2_14 ← (do let __k_fl_10 ← (pure ls); let __k_fi_11 ← (pure ([] : List String)); __k_fl_10.foldlM (fun __fold_acc_2 __fold_el_3 => (let l := __fold_el_3; (do let __k_e_13 ← (KayoLift.kLift (__kayo_fn_v2_law_name l)); pure (__fold_acc_2 ++ [__k_e_13])))) __k_fi_11); pure (v, __k_t2_14)); pure (true, __k_t2_15)); pure (Option.some __k_arg_16)) else (pure Option.none)) | _ => (pure found)))) __k_fi_1)
def __kayo_fn_v2_module_items (mods : (List (String × KProgram))) (target : String) : (List KTopItem) :=
  Id.run ((do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure ([] : List KTopItem)); __k_fl_0.foldlM (fun acc m => (if ((m).fst == target) then (pure (__kayo_fn_program_items (m).snd)) else (pure acc))) __k_fi_1) : Id (List KTopItem))
def __kayo_fn_v2_module_path (segs : (List String)) : (String × String) :=
  Id.run ((do let __k_fl_0 ← (pure segs); let __k_fi_1 ← (pure ("", "")); __k_fl_0.foldlM (fun acc seg => (do let __k_lv_2 ← (pure acc); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let «prefix» := __k_p1_3; (let last := __k_p2_4; (if (last == "") then (pure («prefix», seg)) else (if («prefix» == "") then (pure (last, seg)) else (pure ((KayoConcat.kConcat (KayoConcat.kConcat «prefix» "::") last), seg))))))))) __k_fi_1) : Id (String × String))
def __kayo_fn_v2_law_group_scope (name : String) (pub_items : (List KTopItem)) (mods : (List (String × KProgram))) : KayoRes (Except String (KayoMap String (String × (List String)))) :=
  kayoFinishErr ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_strip_pub pub_items)); (let items := __k_lv_0; (do let __k_lv_12 ← (do let __k_tr_1 ← (do let __k_fl_2 ← (pure items); let __k_fi_3 ← (pure (Except.ok (KayoMap.empty : KayoMap String (String × (List String))))); __k_fl_2.foldlM (fun prev it => (do let __k_lv_5 ← (do let __k_tr_4 ← (pure prev); kayoUnwrapErr __k_tr_4); (let acc := __k_lv_5; (match it with | (KTopItem.LawGroup n v ls) => (do let __k_lv_10 ← (do let __k_fl_6 ← (pure ls); let __k_fi_7 ← (pure ([] : List String)); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let l := __fold_el_1; (do let __k_e_9 ← (KayoLift.kLift (__kayo_fn_v2_law_name l)); pure (__fold_acc_0 ++ [__k_e_9])))) __k_fi_7); (let members := __k_lv_10; (do let __k_if_11 ← (KayoLift.kLift (__kayo_fn_has_dup_str members (KayoSet.empty : KayoSet String))); if __k_if_11 then (pure (Except.error "duplicate-declaration")) else (pure (Except.ok (KayoMap.insert acc n (v, members))))))) | _ => (pure (Except.ok acc)))))) __k_fi_3); kayoUnwrapErr __k_tr_1); (let «local» := __k_lv_12; (do let __k_fl_13 ← (pure items); let __k_fi_14 ← (pure (Except.ok «local»)); __k_fl_13.foldlM (fun prev it => (do let __k_lv_16 ← (do let __k_tr_15 ← (pure prev); kayoUnwrapErr __k_tr_15); (let acc := __k_lv_16; (match it with | (KTopItem.UseLawGroup path v) => (do let __k_lv_17 ← (pure (__kayo_fn_v2_module_path path)); (let __k_p1_20 := (__k_lv_17).1; let __k_p2_21 := (__k_lv_17).2; (let target := __k_p1_20; (let g := __k_p2_21; (do let __k_lv_18 ← (if (target == name) then (KayoLift.kLift (__kayo_fn_v2_find_group pub_items g)) else (KayoLift.kLift (__kayo_fn_v2_find_group (__kayo_fn_v2_module_items mods target) g))); (let found := __k_lv_18; (if (KayoMap.contains acc g) then (pure (Except.error "duplicate-declaration")) else (match found with | Option.none => (pure (Except.error "unknown-law-group")) | (Option.some (is_pub, (ver, members))) => (if (ver != v) then (pure (Except.error "law-group-version-mismatch")) else (do let __k_if_19 ← (if (target != name) then (pure (!is_pub)) else pure false); if __k_if_19 then (pure (Except.error "private-import")) else (pure (Except.ok (KayoMap.insert acc g (v, members)))))))))))))) | _ => (pure (Except.ok acc)))))) __k_fi_14))))) : KayoErr String (Except String (KayoMap String (String × (List String)))))
@[expose] section
inductive kayo_v2_law_namesIn where
  | call_v2_law_names (l : KLawDecl)
inductive kayo_v2_law_namesOut where
  | ret_v2_law_names : (KayoSet String) → kayo_v2_law_namesOut
abbrev __kayo_req_v2_law_names {ε : Type} (l : KLawDecl) : KayoBody kayo_v2_law_namesIn kayo_v2_law_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_law_names l)) fun
    | .ret_v2_law_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_law_names (l : KLawDecl) : KayoBody kayo_v2_law_namesIn kayo_v2_law_namesOut Empty (KayoSet String) :=
  (do let __k_lv_0 ← (pure l); (match __k_lv_0 with | KLawDecl.Law __k_cv_11 __k_cv_12 => (let b := __k_cv_12; (match b with | (KLawBody.Expr e) => (KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String))) | (KLawBody.ForallSlice _ _ _ e) => (KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String))) | (KLawBody.ForallSliceInst _ _ ts _ e) => (do let __k_arg_3 ← (do let __k_fl_1 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_2 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_1.foldlM (fun s t => (KayoBody.lift (__kayo_fn_v2_type_names t s))) __k_fi_2); KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) __k_arg_3)) | (KLawBody.ForallVals ps e) => (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_bind_params_names_set ps (KayoSet.empty : KayoSet String))); KayoBody.lift (__kayo_fn_v2_expr_names e __k_arg_4 (KayoSet.empty : KayoSet String))))) | _ => (match __k_lv_0 with | KLawDecl.LawUsing __k_cv_8 __k_cv_9 __k_cv_10 => (let b := __k_cv_9; (match b with | (KLawBody.Expr e) => (KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String))) | (KLawBody.ForallSlice _ _ _ e) => (KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String))) | (KLawBody.ForallSliceInst _ _ ts _ e) => (do let __k_arg_3 ← (do let __k_fl_1 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_2 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_1.foldlM (fun s t => (KayoBody.lift (__kayo_fn_v2_type_names t s))) __k_fi_2); KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) __k_arg_3)) | (KLawBody.ForallVals ps e) => (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_bind_params_names_set ps (KayoSet.empty : KayoSet String))); KayoBody.lift (__kayo_fn_v2_expr_names e __k_arg_4 (KayoSet.empty : KayoSet String))))) | _ => (match __k_lv_0 with | KLawDecl.Premise __k_cv_5 __k_cv_6 __k_cv_7 => (let b := __k_cv_6; (match b with | (KLawBody.Expr e) => (KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String))) | (KLawBody.ForallSlice _ _ _ e) => (KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String))) | (KLawBody.ForallSliceInst _ _ ts _ e) => (do let __k_arg_3 ← (do let __k_fl_1 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_2 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_1.foldlM (fun s t => (KayoBody.lift (__kayo_fn_v2_type_names t s))) __k_fi_2); KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) __k_arg_3)) | (KLawBody.ForallVals ps e) => (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_bind_params_names_set ps (KayoSet.empty : KayoSet String))); KayoBody.lift (__kayo_fn_v2_expr_names e __k_arg_4 (KayoSet.empty : KayoSet String))))) | _ => (KayoLift.kRefuse "let-pattern-mismatch")))))
def kayo_v2_law_names_body : kayo_v2_law_namesIn → KayoBody kayo_v2_law_namesIn kayo_v2_law_namesOut Empty kayo_v2_law_namesOut
  | .call_v2_law_names l => do let v ← __kayo_body_v2_law_names l; pure (.ret_v2_law_names v)
def kayo_v2_law_names_step (r : kayo_v2_law_namesIn → Outcome kayo_v2_law_namesOut) (s : kayo_v2_law_namesIn) := (kayo_v2_law_names_body s).run r
theorem kayo_v2_law_names_fuel_mono : FuelMono (runFuel kayo_v2_law_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_law_names_body)
def __kayo_fn_v2_law_names_fuel (fuel : Nat) (l : KLawDecl) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_law_names_step fuel (.call_v2_law_names l) with
  | .ret_v2_law_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_law_names := @__kayo_fn_v2_law_names_fuel
def __kayo_fn_v2_law_names (l : KLawDecl) : Outcome (KayoSet String) := __kayo_fn_v2_law_names_fuel defaultFuel l
end
def __kayo_fn_v2_present (items : (List KTopItem)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found item => (if found then pure true else (match item with | (KTopItem.Abi _ _ _) | (KTopItem.LawGroup _ _ _) | (KTopItem.UseLawGroup _ _) | (KTopItem.Relation _ _ _) | (KTopItem.Refinement _ _ _ _ _ _) => (pure true) | (KTopItem.Fn (KFnDecl.TransparentFn _ _ _ _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ _ _ _ _ _ _)) => (pure true) | (KTopItem.Law (KLawDecl.LawUsing _ _ _)) | (KTopItem.Law (KLawDecl.Premise _ _ _)) => (pure true) | (KTopItem.Fn (KFnDecl.Fn _ _ g _ _ _ _)) | (KTopItem.Fn (KFnDecl.PartialFn _ _ g _ _ _ _)) => (pure (decide ((UInt64.ofNat ((__kayo_fn_v2_bound_types (__kayo_fn_v2_generic_params g))).length) > (0 : UInt64)))) | (KTopItem.Machine (KMachineDecl.Typed _ _ _ _ _ _)) => (pure true) | (KTopItem.Effect _ g hs) => (if (decide ((UInt64.ofNat ((__kayo_fn_v2_generic_params g)).length) > (0 : UInt64))) then pure true else (do let __k_fl_2 ← (pure hs); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun f h => (if f then pure true else (match h with | (KHookItem.Law (KLawDecl.LawUsing _ _ _)) | (KHookItem.Law (KLawDecl.Premise _ _ _)) => (pure true) | _ => (pure false)))) __k_fi_3)) | _ => (pure false)))) __k_fi_1) : Id Bool)
@[expose] section
inductive kayo_v2_relationalIn where
  | call_v2_relational (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool)))
inductive kayo_v2_relationalOut where
  | ret_v2_relational : (List (String × Bool)) → kayo_v2_relationalOut
abbrev __kayo_req_v2_relational {ε : Type} (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) : KayoBody kayo_v2_relationalIn kayo_v2_relationalOut ε (List (String × Bool)) :=
  KayoBody.bind (KayoBody.request (.call_v2_relational laws rels)) fun
    | .ret_v2_relational v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_relational (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) : KayoBody kayo_v2_relationalIn kayo_v2_relationalOut Empty (List (String × Bool)) :=
  (do let __k_lv_9 ← (do let __k_fl_0 ← (pure laws); let __k_fi_1 ← (pure rels); __k_fl_0.foldlM (fun acc l => (do let __k_if_4 ← (do let __k_fl_2 ← (pure acc); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun found r => (if found then pure true else (pure ((r).fst == (l).fst)))) __k_fi_3); if __k_if_4 then (pure acc) else (do let __k_fb_8 ← (do let __k_fl_5 ← (pure rels); let __k_fi_6 ← (pure (false, acc)); __k_fl_5.foldlM (fun st r => (do let __k_if_7 ← (if (!(st).fst) then (pure (KayoSet.contains (l).snd (r).fst)) else pure false); if __k_if_7 then (pure (true, ((st).snd ++ [((l).fst, (r).snd)]))) else (pure st))) __k_fi_6); pure (__k_fb_8).snd))) __k_fi_1); (let next := __k_lv_9; (if ((UInt64.ofNat (next).length) == (UInt64.ofNat (rels).length)) then (pure rels) else ((__kayo_req_v2_relational laws next)))))
def kayo_v2_relational_body : kayo_v2_relationalIn → KayoBody kayo_v2_relationalIn kayo_v2_relationalOut Empty kayo_v2_relationalOut
  | .call_v2_relational laws rels => do let v ← __kayo_body_v2_relational laws rels; pure (.ret_v2_relational v)
def kayo_v2_relational_step (r : kayo_v2_relationalIn → Outcome kayo_v2_relationalOut) (s : kayo_v2_relationalIn) := (kayo_v2_relational_body s).run r
theorem kayo_v2_relational_fuel_mono : FuelMono (runFuel kayo_v2_relational_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_relational_body)
def __kayo_fn_v2_relational_fuel (fuel : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) : Outcome (List (String × Bool)) := do
  match ← runFuel kayo_v2_relational_step fuel (.call_v2_relational laws rels) with
  | .ret_v2_relational v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_relational := @__kayo_fn_v2_relational_fuel
def __kayo_fn_v2_relational (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) : Outcome (List (String × Bool)) := __kayo_fn_v2_relational_fuel defaultFuel laws rels
end
def __kayo_fn_check_v2_module (name : String) (prog : KProgram) (written : (List KTopItem)) (all : (List KTopItem)) (mods : (List (String × KProgram))) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (pure prog); (match __k_lv_0 with | KProgram.Program __k_cv_56 __k_cv_57 => (let pub_items := __k_cv_56; (let tests := __k_cv_57; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_strip_pub pub_items)); (let own := __k_lv_1; (do let __k_lv_7 ← (do let __k_tr_2 ← (do let __k_arg_6 ← (do let __k_arg_5 ← (do let __k_a_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_v2_module_decls mods)); KayoLift.kLift (__kayo_fn_v2_imported own __k_arg_3)); pure (__k_a_4 ++ own)); pure (__kayo_fn_v2_tape_groups __k_arg_5)); KayoBody.lift (__kayo_fn_v2_check_public pub_items __k_arg_6)); KayoBody.err __k_tr_2); (if (!(__kayo_fn_v2_present all)) then (pure (Except.ok ())) else (do let __k_lv_8 ← (KayoLift.kLift (__kayo_fn_strip_pub pub_items)); (let items := __k_lv_8; (do let __k_lv_14 ← (do let __k_sb_11 ← (do let __k_arg_10 ← (do let __k_arg_9 ← (KayoLift.kLift (__kayo_fn_v2_module_decls mods)); KayoBody.lift (__kayo_fn_module_scope name own __k_arg_9)); KayoLift.kLift (__kayo_fn_v2_decls __k_arg_10)); let __k_sf_13 ← (do let __k_fb_12 ← (KayoLift.kLift (__kayo_fn_v2_decls all)); pure (__k_fb_12).rel_flags); pure ({ __k_sb_11 with rel_flags := __k_sf_13 } : V2Decls)); (let d := __k_lv_14; (do let __k_lv_16 ← (do let __k_tr_15 ← (KayoBody.lift (__kayo_fn_v2_check_transparent written)); KayoBody.err __k_tr_15); (do let __k_lv_26 ← (do let __k_tr_17 ← (do let __k_arg_25 ← (if ((UInt64.ofNat ((d).rel_flags).length) == (0 : UInt64)) then (pure ([] : List (String × Bool))) else (do let __k_arg_24 ← (do let __k_fl_18 ← (pure (__kayo_fn_v2_all_laws all)); let __k_fi_19 ← (pure ([] : List (String × (KayoSet String)))); __k_fl_18.foldlM (fun __fold_acc_0 __fold_el_1 => (let l := __fold_el_1; (do let __k_e_23 ← (do let __k_t1_21 ← (KayoLift.kLift (__kayo_fn_v2_law_name l)); let __k_t2_22 ← (KayoBody.lift (__kayo_fn_v2_law_names l)); pure (__k_t1_21, __k_t2_22)); pure (__fold_acc_0 ++ [__k_e_23])))) __k_fi_19); KayoBody.lift (__kayo_fn_v2_relational __k_arg_24 (d).rel_flags))); KayoBody.lift (__kayo_fn_v2_check_relations items tests __k_arg_25)); KayoBody.err __k_tr_17); (do let __k_lv_36 ← (do let __k_tr_27 ← (do let __k_fl_28 ← (pure items); let __k_fi_29 ← (pure (Except.ok ())); __k_fl_28.foldlM (fun prev it => (do let __k_lv_31 ← (do let __k_tr_30 ← (pure prev); KayoBody.err __k_tr_30); (match it with | (KTopItem.Machine md) => (do let __k_lv_35 ← (do let __k_tr_32 ← (do let __k_arg_34 ← (do let __k_fb_33 ← (KayoLift.kLift (__kayo_fn_v2_machine_sig md)); pure (__k_fb_33).fst); KayoBody.lift (__kayo_fn_v2_check_bounds __k_arg_34 d)); KayoBody.err __k_tr_32); (KayoBody.lift (__kayo_fn_v2_check_machine_abi md d))) | (KTopItem.Abi _ g _) | (KTopItem.Effect _ g _) => (KayoBody.lift (__kayo_fn_v2_check_bounds (__kayo_fn_v2_generic_params g) d)) | (KTopItem.Fn (KFnDecl.Fn _ _ g _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentFn _ _ g _ _ _ _)) | (KTopItem.Fn (KFnDecl.PartialFn _ _ g _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ _ g _ _ _ _)) => (KayoBody.lift (__kayo_fn_v2_check_bounds (__kayo_fn_v2_generic_params g) d)) | _ => (pure (Except.ok ()))))) __k_fi_29); KayoBody.err __k_tr_27); (do let __k_lv_38 ← (do let __k_tr_37 ← (KayoLift.kLift (__kayo_fn_v2_law_group_scope name pub_items mods)); KayoBody.err __k_tr_37); (let scope := __k_lv_38; (do let __k_fl_39 ← (pure items); let __k_fi_40 ← (pure (Except.ok ())); __k_fl_39.foldlM (fun prev it => (do let __k_lv_42 ← (do let __k_tr_41 ← (pure prev); KayoBody.err __k_tr_41); (match it with | (KTopItem.Law l) => (do let __k_arg_43 ← (KayoLift.kLift (__kayo_fn_v2_law_using l)); KayoLift.kLift (__kayo_fn_v2_check_using __k_arg_43 scope)) | (KTopItem.LawGroup _ _ ls) => (KayoLift.kLift (__kayo_fn_v2_check_laws ls scope)) | (KTopItem.Abi _ _ its) => (do let __k_arg_48 ← (do let __k_fl_44 ← (pure its); let __k_fi_45 ← (pure ([] : List KLawDecl)); __k_fl_44.foldlM (fun __fold_acc_2 __fold_el_3 => (let ai := __fold_el_3; (do let __k_scrut_47 ← (match ai with | (KAbiItem.Law l) => (pure (Option.some l)) | _ => (pure Option.none)); (match __k_scrut_47 with | (Option.some __fm_val_4) => (pure (__fold_acc_2 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_2))))) __k_fi_45); KayoLift.kLift (__kayo_fn_v2_check_laws __k_arg_48 scope)) | (KTopItem.Effect _ _ hs) => (do let __k_arg_53 ← (do let __k_fl_49 ← (pure hs); let __k_fi_50 ← (pure ([] : List KLawDecl)); __k_fl_49.foldlM (fun __fold_acc_5 __fold_el_6 => (let h := __fold_el_6; (do let __k_scrut_52 ← (match h with | (KHookItem.Law l) => (pure (Option.some l)) | _ => (pure Option.none)); (match __k_scrut_52 with | (Option.some __fm_val_7) => (pure (__fold_acc_5 ++ [__fm_val_7])) | Option.none => (pure __fold_acc_5))))) __k_fi_50); KayoLift.kLift (__kayo_fn_v2_check_laws __k_arg_53 scope)) | (KTopItem.Refinement _ g imp spec fs us) => (do let __k_lv_55 ← (do let __k_tr_54 ← (KayoBody.lift (__kayo_fn_v2_check_refinement g imp spec fs d)); KayoBody.err __k_tr_54); (KayoLift.kLift (__kayo_fn_v2_check_using us scope))) | _ => (pure (Except.ok ()))))) __k_fi_40)))))))))))))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] section
inductive kayo_type_instancesIn where
  | call_type_instances (decl : String) (t : KType) (env : CheckEnv)
inductive kayo_type_instancesOut where
  | ret_type_instances : (List ElabCall) → kayo_type_instancesOut
abbrev __kayo_req_type_instances {ε : Type} (decl : String) (t : KType) (env : CheckEnv) : KayoBody kayo_type_instancesIn kayo_type_instancesOut ε (List ElabCall) :=
  KayoBody.bind (KayoBody.request (.call_type_instances decl t env)) fun
    | .ret_type_instances v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_type_instances (decl : String) (t : KType) (env : CheckEnv) : KayoBody kayo_type_instancesIn kayo_type_instancesOut Empty (List ElabCall) :=
  (do let __k_lv_0 ← (match t with | (KType.Generic n ts) => (if (KayoSet.contains (env).declared_machines n) then (pure [({ decl := decl, callee := n, args := (__kayo_fn_type_list_vec ts) } : ElabCall)]) else (pure ([] : List ElabCall))) | _ => (pure ([] : List ElabCall))); (let own := __k_lv_0; (do let __k_fl_1 ← (pure (__kayo_fn_type_children t)); let __k_fi_2 ← (pure own); __k_fl_1.foldlM (fun acc u => (do let __k_b_3 ← ((__kayo_req_type_instances decl u env)); pure (KayoConcat.kConcat acc __k_b_3))) __k_fi_2)))
def kayo_type_instances_body : kayo_type_instancesIn → KayoBody kayo_type_instancesIn kayo_type_instancesOut Empty kayo_type_instancesOut
  | .call_type_instances decl t env => do let v ← __kayo_body_type_instances decl t env; pure (.ret_type_instances v)
def kayo_type_instances_step (r : kayo_type_instancesIn → Outcome kayo_type_instancesOut) (s : kayo_type_instancesIn) := (kayo_type_instances_body s).run r
theorem kayo_type_instances_fuel_mono : FuelMono (runFuel kayo_type_instances_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_type_instances_body)
def __kayo_fn_type_instances_fuel (fuel : Nat) (decl : String) (t : KType) (env : CheckEnv) : Outcome (List ElabCall) := do
  match ← runFuel kayo_type_instances_step fuel (.call_type_instances decl t env) with
  | .ret_type_instances v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_type_instances := @__kayo_fn_type_instances_fuel
def __kayo_fn_type_instances (decl : String) (t : KType) (env : CheckEnv) : Outcome (List ElabCall) := __kayo_fn_type_instances_fuel defaultFuel decl t env
end
def __kayo_fn_held_instances (it : KTopItem) (env : CheckEnv) : Outcome (List ElabCall) :=
  ((do let __k_lv_8 ← (match it with | (KTopItem.Fn fd) => (pure (((__kayo_fn_fn_parts fd)).name, (__kayo_fn_all_params ((__kayo_fn_fn_parts fd)).params))) | (KTopItem.Machine md) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_machine_parts md)); (let __k_p1_4 := (__k_lv_0).1; let __k_p2_5 := (__k_lv_0).2; (let n := __k_p1_4; (let __k_p1_6 := (__k_p2_5).1; let __k_p2_7 := (__k_p2_5).2; (let event := __k_p1_6; (let items := __k_p2_7; (do let __k_t2_3 ← (do let __k_b_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_machine_item_types items)); pure (__kayo_fn_v2_opt_type event __k_arg_1)); pure (KayoConcat.kConcat (__kayo_fn_field_types (KayoMap.getOr ((env).typing).machines n ([] : List KFieldDecl))) __k_b_2)); pure (n, __k_t2_3)))))))) | _ => (pure ("", ([] : List KType)))); (let __k_p1_12 := (__k_lv_8).1; let __k_p2_13 := (__k_lv_8).2; (let n := __k_p1_12; (let ts := __k_p2_13; (do let __k_fl_9 ← (pure ts); let __k_fi_10 ← (pure ([] : List ElabCall)); __k_fl_9.foldlM (fun acc t => (do let __k_b_11 ← (KayoBody.lift (__kayo_fn_type_instances n t env)); pure (KayoConcat.kConcat acc __k_b_11))) __k_fi_10))))) : KayoBody Unit Unit Empty (List ElabCall)).run (fun _ => .timeout)
def __kayo_fn_module_calls (items : (List KTopItem)) (decls : (List KTopItem)) («elab» : KProgram) (env : CheckEnv) : Outcome ModuleCalls :=
  ((do let __k_sf_3 ← (do let __k_fl_0 ← (KayoLift.kLift (__kayo_fn_strip_pub (__kayo_fn_program_items «elab»))); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String KTopItem)); __k_fl_0.foldlM (fun acc it => (match it with | (KTopItem.Fn _) | (KTopItem.Machine _) => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_top_item_name it)); (match __k_scrut_2 with | (Option.some n) => (pure (KayoMap.insert acc n it)) | Option.none => (pure acc))) | _ => (pure acc))) __k_fi_1); let __k_sf_9 ← (do let __k_a_4 ← (KayoBody.lift (__kayo_fn_elab_calls_in decls «elab»)); let __k_b_8 ← (do let __k_fl_5 ← (pure items); let __k_fi_6 ← (pure ([] : List ElabCall)); __k_fl_5.foldlM (fun acc it => (do let __k_b_7 ← (KayoBody.lift (__kayo_fn_held_instances it env)); pure (KayoConcat.kConcat acc __k_b_7))) __k_fi_6); pure (KayoConcat.kConcat __k_a_4 __k_b_8)); let __k_sf_14 ← (do let __k_fl_10 ← (pure items); let __k_fi_11 ← (pure (KayoMap.empty : KayoMap String String)); __k_fl_10.foldlM (fun acc it => (match it with | (KTopItem.Import m ids) => (do let __k_fl_12 ← (pure (__kayo_fn_id_list_vec ids)); let __k_fi_13 ← (pure acc); __k_fl_12.foldlM (fun names n => (pure (KayoMap.insert names n m))) __k_fi_13) | _ => (pure acc))) __k_fi_11); pure ({ env := env, items := __k_sf_3, calls := __k_sf_9, imports := __k_sf_14 } : ModuleCalls)) : KayoBody Unit Unit Empty ModuleCalls).run (fun _ => .timeout)
def __kayo_fn_imported_keys (items : (List KTopItem)) (mods : (List (String × KProgram))) : KayoRes (List String) :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun keys item => (match item with | (KTopItem.Import m ids) => (do let __k_b_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_module_items m mods)); KayoLift.kLift (__kayo_fn_pub_keys_named __k_arg_2 (__kayo_fn_id_list_vec ids))); pure (keys ++ __k_b_3)) | _ => (pure keys))) __k_fi_1)
def __kayo_fn_private_decls (items : (List KTopItem)) (acc : (KayoMap String Bool)) : KayoRes (KayoMap String Bool) :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun keys item => (do let __k_fl_2 ← (KayoLift.kLift (__kayo_fn_private_keys item)); let __k_fi_3 ← (pure keys); __k_fl_2.foldlM (fun all_keys key => (pure (KayoMap.insert all_keys key true))) __k_fi_3)) __k_fi_1)
@[expose] def __kayo_fn_private_siblings (name : String) (items : (List KTopItem)) (mods : (List (String × KProgram))) : KayoRes (KayoMap String Bool) :=
  (do let __k_lv_3 ← (do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String Bool)); __k_fl_0.foldlM (fun acc m => (match m with | (other, prog) => (if (other == name) then (pure acc) else (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_strip_pub (__kayo_fn_program_items prog))); KayoLift.kLift (__kayo_fn_private_decls __k_arg_2 acc))))) __k_fi_1); (let others := __k_lv_3; (do let __k_lv_7 ← (do let __k_fl_4 ← (KayoLift.kLift (__kayo_fn_strip_pub items)); let __k_fi_5 ← (pure ([] : List String)); __k_fl_4.foldlM (fun keys item => (do let __k_b_6 ← (KayoLift.kLift (__kayo_fn_private_keys item)); pure (keys ++ __k_b_6))) __k_fi_5); (let own := __k_lv_7; (do let __k_fl_8 ← (do let __k_b_10 ← (KayoLift.kLift (__kayo_fn_imported_keys items mods)); pure (own ++ __k_b_10)); let __k_fi_9 ← (pure others); __k_fl_8.foldlM (fun acc key => (pure (KayoMap.remove acc key))) __k_fi_9)))))
def __kayo_fn_module_envs (todo : (List (String × KProgram))) (mods : (List (String × KProgram))) : Outcome (Except String (List (String × CheckEnv))) :=
  (KayoBody.finish ((match todo with | [] => (pure (Except.ok ([] : List (String × CheckEnv)))) | ((name, prog) :: rest) => (let items := (__kayo_fn_program_items prog); (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoLift.kLift (__kayo_fn_check_imports_visible items mods)); KayoBody.err __k_tr_1); (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_private_siblings name items mods)); (let «private» := __k_lv_3; (do let __k_lv_8 ← (do let __k_fl_4 ← (pure mods); let __k_fi_5 ← (KayoLift.kLift (__kayo_fn_empty_check_env )); __k_fl_4.foldlM (fun acc m => (match m with | (other_name, other) => (if (other_name == name) then (pure acc) else (do let __k_lv_6 ← (KayoLift.kLift (__kayo_fn_strip_pub (__kayo_fn_program_items other))); (let other_items := __k_lv_6; (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_collect_decls other_items acc)); KayoLift.kLift (__kayo_fn_collect_imported_seen other_items __k_arg_7))))))) __k_fi_5); (let others := __k_lv_8; (do let __k_lv_9 ← (KayoLift.kLift (__kayo_fn_v2_module_decls mods)); (let decls := __k_lv_9; (do let __k_lv_10 ← (KayoLift.kLift (__kayo_fn_strip_pub items)); (let own := __k_lv_10; (do let __k_lv_11 ← (KayoBody.lift (__kayo_fn_v2_imported_resolved name own decls)); (let imported := __k_lv_11; (do let __k_lv_12 ← (KayoBody.lift (__kayo_fn_v2_shadowed_decls name own decls)); (let shadowed := __k_lv_12; (do let __k_lv_13 ← (KayoLift.kLift (__kayo_fn_collect_decls shadowed others)); (let base := __k_lv_13; (do let __k_lv_15 ← (do let __k_arg_14 ← (KayoLift.kLift (__kayo_fn_collect_decls imported base)); KayoLift.kLift (__kayo_fn_collect_decls own __k_arg_14)); (let shared := __k_lv_15; (do let __k_lv_20 ← (do let __k_tr_16 ← (do let __k_arg_19 ← (do let __k_sf_18 ← (do let __k_arg_17 ← (KayoBody.lift (__kayo_fn_module_scope name own decls)); KayoLift.kLift (__kayo_fn_verify_env __k_arg_17)); pure ({ shared with private_items := «private», typing := __k_sf_18 } : CheckEnv)); KayoBody.lift (__kayo_fn_check_in_scope prog __k_arg_19)); KayoBody.err __k_tr_16); (let env := __k_lv_20; (do let __k_arg_23 ← (do let __k_b_22 ← (do let __k_tr_21 ← (KayoBody.lift (__kayo_fn_module_envs rest mods)); KayoBody.err __k_tr_21); pure (KayoConcat.kConcat [(name, env)] __k_b_22)); pure (Except.ok __k_arg_23))))))))))))))))))))))) : KayoBody Unit Unit String (Except String (List (String × CheckEnv)))) Except.error : KayoBody Unit Unit Empty (Except String (List (String × CheckEnv)))).run (fun _ => .timeout)
@[expose] section
inductive kayo_evaluated_namesIn where
  | call_evaluated_names (it : KTopItem)
inductive kayo_evaluated_namesOut where
  | ret_evaluated_names : (KayoSet String) → kayo_evaluated_namesOut
abbrev __kayo_req_evaluated_names {ε : Type} (it : KTopItem) : KayoBody kayo_evaluated_namesIn kayo_evaluated_namesOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_evaluated_names it)) fun
    | .ret_evaluated_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_evaluated_names (it : KTopItem) : KayoBody kayo_evaluated_namesIn kayo_evaluated_namesOut Empty (KayoSet String) :=
  (match it with | (KTopItem.Const _ _ e) => (KayoBody.lift (__kayo_fn_v2_expr_names e (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String))) | (KTopItem.Fn (KFnDecl.Fn attrs _ g ps _ req body)) | (KTopItem.Fn (KFnDecl.TransparentFn attrs _ g ps _ req body)) | (KTopItem.Fn (KFnDecl.PartialFn attrs _ g ps _ req body)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn attrs _ g ps _ req body)) => (do let __k_lv_2 ← (do let __k_fl_0 ← (KayoLift.kLift (__kayo_fn_v2_param_names (__kayo_fn_v2_generic_params g))); let __k_fi_1 ← (KayoLift.kLift (__kayo_fn_bind_params_names_set ps (KayoSet.empty : KayoSet String))); __k_fl_0.foldlM (fun s n => (pure (KayoSet.insert s n))) __k_fi_1); (let bound := __k_lv_2; (KayoBody.lift (__kayo_fn_v2_fn_names attrs req body bound (KayoSet.empty : KayoSet String))))) | (KTopItem.Grammar _ _ _ ds) => (KayoBody.lift (__kayo_fn_v2_grammar_names ds (KayoSet.empty : KayoSet String))) | _ => (pure (KayoSet.empty : KayoSet String)))
def kayo_evaluated_names_body : kayo_evaluated_namesIn → KayoBody kayo_evaluated_namesIn kayo_evaluated_namesOut Empty kayo_evaluated_namesOut
  | .call_evaluated_names it => do let v ← __kayo_body_evaluated_names it; pure (.ret_evaluated_names v)
def kayo_evaluated_names_step (r : kayo_evaluated_namesIn → Outcome kayo_evaluated_namesOut) (s : kayo_evaluated_namesIn) := (kayo_evaluated_names_body s).run r
theorem kayo_evaluated_names_fuel_mono : FuelMono (runFuel kayo_evaluated_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_evaluated_names_body)
def __kayo_fn_evaluated_names_fuel (fuel : Nat) (it : KTopItem) : Outcome (KayoSet String) := do
  match ← runFuel kayo_evaluated_names_step fuel (.call_evaluated_names it) with
  | .ret_evaluated_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_evaluated_names := @__kayo_fn_evaluated_names_fuel
def __kayo_fn_evaluated_names (it : KTopItem) : Outcome (KayoSet String) := __kayo_fn_evaluated_names_fuel defaultFuel it
end
@[expose] section
inductive kayo_evaluation_graphIn where
  | call_evaluation_graph (mods : (List (String × (List KTopItem))))
inductive kayo_evaluation_graphOut where
  | ret_evaluation_graph : (KayoMap String (List String)) → kayo_evaluation_graphOut
abbrev __kayo_req_evaluation_graph {ε : Type} (mods : (List (String × (List KTopItem)))) : KayoBody kayo_evaluation_graphIn kayo_evaluation_graphOut ε (KayoMap String (List String)) :=
  KayoBody.bind (KayoBody.request (.call_evaluation_graph mods)) fun
    | .ret_evaluation_graph v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_evaluation_graph (mods : (List (String × (List KTopItem)))) : KayoBody kayo_evaluation_graphIn kayo_evaluation_graphOut Empty (KayoMap String (List String)) :=
  (do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String (List String))); __k_fl_0.foldlM (fun g0 m => (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_const_scope (m).fst (m).snd mods)); (let scope := __k_lv_2; (let targets := (scope).entries; (do let __k_fl_4 ← (pure (m).snd); let __k_fi_5 ← (pure g0); __k_fl_4.foldlM (fun g it => (do let __k_lv_6 ← (KayoBody.lift (__kayo_fn_evaluated_names it)); (let names := __k_lv_6; (do let __k_lv_13 ← (do let __k_fl_7 ← (pure targets); let __k_fi_8 ← (pure ([] : List String)); __k_fl_7.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_scrut_12 ← (do let __k_lv_11 ← (let __k_scrut_10 := ((kayoStrStripPrefix (e).fst "const:"), (kayoStrStripPrefix (e).fst "fn:")); (match __k_scrut_10 with | ((Option.some n), _) => (pure (KayoSet.contains names (KayoConcat.kConcat "value:" n))) | (_, (Option.some n)) => (if (KayoSet.contains names (KayoConcat.kConcat "call:" n)) then pure true else (if (KayoSet.contains names (KayoConcat.kConcat "value:" n)) then (pure (!(KayoMap.contains scope (KayoConcat.kConcat "const:" n)))) else pure false)) | _ => (pure false))); (let read := __k_lv_11; (if read then (pure (Option.some (e).snd)) else (pure Option.none)))); (match __k_scrut_12 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_8); (let reads := __k_lv_13; (do let __k_fl_14 ← (KayoLift.kLift (__kayo_fn_private_keys it)); let __k_fi_15 ← (pure g); __k_fl_14.foldlM (fun acc k => (pure (KayoMap.insert acc (KayoConcat.kConcat (KayoConcat.kConcat (m).fst "::") k) reads))) __k_fi_15)))))) __k_fi_5))))) __k_fi_1)
def kayo_evaluation_graph_body : kayo_evaluation_graphIn → KayoBody kayo_evaluation_graphIn kayo_evaluation_graphOut Empty kayo_evaluation_graphOut
  | .call_evaluation_graph mods => do let v ← __kayo_body_evaluation_graph mods; pure (.ret_evaluation_graph v)
def kayo_evaluation_graph_step (r : kayo_evaluation_graphIn → Outcome kayo_evaluation_graphOut) (s : kayo_evaluation_graphIn) := (kayo_evaluation_graph_body s).run r
theorem kayo_evaluation_graph_fuel_mono : FuelMono (runFuel kayo_evaluation_graph_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_evaluation_graph_body)
def __kayo_fn_evaluation_graph_fuel (fuel : Nat) (mods : (List (String × (List KTopItem)))) : Outcome (KayoMap String (List String)) := do
  match ← runFuel kayo_evaluation_graph_step fuel (.call_evaluation_graph mods) with
  | .ret_evaluation_graph v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_evaluation_graph := @__kayo_fn_evaluation_graph_fuel
def __kayo_fn_evaluation_graph (mods : (List (String × (List KTopItem)))) : Outcome (KayoMap String (List String)) := __kayo_fn_evaluation_graph_fuel defaultFuel mods
end
@[expose] section
inductive kayo_read_constsIn where
  | call_read_consts (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String))
inductive kayo_read_constsOut where
  | ret_read_consts : (List String) → kayo_read_constsOut
abbrev __kayo_req_read_consts {ε : Type} (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String)) : KayoBody kayo_read_constsIn kayo_read_constsOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_read_consts todo graph consts seen found)) fun
    | .ret_read_consts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_read_consts (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String)) : KayoBody kayo_read_constsIn kayo_read_constsOut Empty (List String) :=
  (match todo with | [] => (pure found) | (k :: rest) => (if (KayoSet.contains seen k) then ((__kayo_req_read_consts rest graph consts seen found)) else (if (KayoSet.contains consts k) then ((__kayo_req_read_consts rest graph consts (KayoSet.insert seen k) (found ++ [k]))) else ((__kayo_req_read_consts ((KayoMap.getOr graph k ([] : List String)) ++ rest) graph consts (KayoSet.insert seen k) found)))))
def kayo_read_consts_body : kayo_read_constsIn → KayoBody kayo_read_constsIn kayo_read_constsOut Empty kayo_read_constsOut
  | .call_read_consts todo graph consts seen found => do let v ← __kayo_body_read_consts todo graph consts seen found; pure (.ret_read_consts v)
def kayo_read_consts_step (r : kayo_read_constsIn → Outcome kayo_read_constsOut) (s : kayo_read_constsIn) := (kayo_read_consts_body s).run r
theorem kayo_read_consts_fuel_mono : FuelMono (runFuel kayo_read_consts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_read_consts_body)
def __kayo_fn_read_consts_fuel (fuel : Nat) (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String)) : Outcome (List String) := do
  match ← runFuel kayo_read_consts_step fuel (.call_read_consts todo graph consts seen found) with
  | .ret_read_consts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_read_consts := @__kayo_fn_read_consts_fuel
def __kayo_fn_read_consts (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String)) : Outcome (List String) := __kayo_fn_read_consts_fuel defaultFuel todo graph consts seen found
end
@[expose] section
inductive kayo_ordered_constsIn where
  | call_ordered_consts (mods : (List (String × (List KTopItem))))
inductive kayo_ordered_constsOut where
  | ret_ordered_consts : (Except String (List (String × (KTopItem × (KayoMap String String))))) → kayo_ordered_constsOut
abbrev __kayo_req_ordered_consts {ε : Type} (mods : (List (String × (List KTopItem)))) : KayoBody kayo_ordered_constsIn kayo_ordered_constsOut ε (Except String (List (String × (KTopItem × (KayoMap String String))))) :=
  KayoBody.bind (KayoBody.request (.call_ordered_consts mods)) fun
    | .ret_ordered_consts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ordered_consts (mods : (List (String × (List KTopItem)))) : KayoBody kayo_ordered_constsIn kayo_ordered_constsOut Empty (Except String (List (String × (KTopItem × (KayoMap String String))))) :=
  (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_const_decls mods)); (let decls := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_evaluation_graph mods)); (let graph := __k_lv_1; (do let __k_lv_4 ← (do let __k_fl_2 ← (pure decls); let __k_fi_3 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_2.foldlM (fun s d => (pure (KayoSet.insert s (d).fst))) __k_fi_3); (let consts := __k_lv_4; (do let __k_arg_8 ← (do let __k_fl_5 ← (pure decls); let __k_fi_6 ← (pure (KayoMap.empty : KayoMap String (List String))); __k_fl_5.foldlM (fun m d => (do let __k_v_7 ← (KayoBody.lift (__kayo_fn_read_consts (KayoMap.getOr graph (d).fst ([] : List String)) graph consts (KayoSet.empty : KayoSet String) ([] : List String))); pure (KayoMap.insert m (d).fst __k_v_7))) __k_fi_6); KayoBody.lift (__kayo_fn_consts_in_order decls __k_arg_8))))))))
def kayo_ordered_consts_body : kayo_ordered_constsIn → KayoBody kayo_ordered_constsIn kayo_ordered_constsOut Empty kayo_ordered_constsOut
  | .call_ordered_consts mods => do let v ← __kayo_body_ordered_consts mods; pure (.ret_ordered_consts v)
def kayo_ordered_consts_step (r : kayo_ordered_constsIn → Outcome kayo_ordered_constsOut) (s : kayo_ordered_constsIn) := (kayo_ordered_consts_body s).run r
theorem kayo_ordered_consts_fuel_mono : FuelMono (runFuel kayo_ordered_consts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ordered_consts_body)
def __kayo_fn_ordered_consts_fuel (fuel : Nat) (mods : (List (String × (List KTopItem)))) : Outcome (Except String (List (String × (KTopItem × (KayoMap String String))))) := do
  match ← runFuel kayo_ordered_consts_step fuel (.call_ordered_consts mods) with
  | .ret_ordered_consts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ordered_consts := @__kayo_fn_ordered_consts_fuel
def __kayo_fn_ordered_consts (mods : (List (String × (List KTopItem)))) : Outcome (Except String (List (String × (KTopItem × (KayoMap String String))))) := __kayo_fn_ordered_consts_fuel defaultFuel mods
end
def __kayo_fn_v2_nat_form_at_least (form : NatForm_m5check) (min : Int) (bounds : (KayoMap String Int)) : Bool :=
  Id.run ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure (form).terms); let __k_fi_1 ← (pure (form).constant); __k_fl_0.foldlM (fun sum e => (pure ((sum : Int) + (((e).snd : Int) * (KayoMap.getOr bounds (e).fst (0 : Int)))))) __k_fi_1); (let least := __k_lv_2; (do let __k_fl_3 ← (pure (form).terms); let __k_fi_4 ← (if (decide (min <= least)) then (pure (decide ((form).constant <= (9223372036854775807 : Int)))) else pure false); __k_fl_3.foldlM (fun ok e => (do let __k_sc_5 ← (if ok then (pure (decide ((0 : Int) <= (e).snd))) else pure false); if __k_sc_5 then (pure (decide ((e).snd <= (9223372036854775807 : Int)))) else pure false)) __k_fi_4))) : Id Bool)
def __kayo_checked_v2_nat_form_at_least (form : NatForm_m5check) (min : Int) (bounds : (KayoMap String Int)) : KayoRes Bool :=
  (do let __k_lv_3 ← (do let __k_fl_0 ← (pure (form).terms); let __k_fi_1 ← (pure (form).constant); __k_fl_0.foldlM (fun sum e => (do let __k_b_2 ← (KayoLift.kLift (KayoInt.kMul (e).snd (KayoMap.getOr bounds (e).fst (0 : Int)))); KayoLift.kLift (KayoInt.kAdd sum __k_b_2))) __k_fi_1); (let least := __k_lv_3; (do let __k_fl_4 ← (pure (form).terms); let __k_fi_5 ← (if (decide (min <= least)) then (pure (decide ((form).constant <= (9223372036854775807 : Int)))) else pure false); __k_fl_4.foldlM (fun ok e => (do let __k_sc_6 ← (if ok then (pure (decide ((0 : Int) <= (e).snd))) else pure false); if __k_sc_6 then (pure (decide ((e).snd <= (9223372036854775807 : Int)))) else pure false)) __k_fi_5)))
@[expose] section
inductive kayo_v2_args_at_leastIn where
  | call_v2_args_at_least (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int))
inductive kayo_v2_args_at_leastOut where
  | ret_v2_args_at_least : Bool → kayo_v2_args_at_leastOut
abbrev __kayo_req_v2_args_at_least {ε : Type} (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int)) : KayoBody kayo_v2_args_at_leastIn kayo_v2_args_at_leastOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_v2_args_at_least ps args bounds)) fun
    | .ret_v2_args_at_least v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_args_at_least (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int)) : KayoBody kayo_v2_args_at_leastIn kayo_v2_args_at_leastOut Empty Bool :=
  (let __k_scrut_0 := (ps, args); (match __k_scrut_0 with | ((p :: pr), (a :: ar)) => (do let __k_sc_4 ← (do let __k_scrut_3 ← (do let __k_t1_1 ← (KayoLift.kLift (__kayo_fn_v2_param_min p)); let __k_t2_2 ← (KayoBody.lift (__kayo_fn_v2_nat_form a)); pure (__k_t1_1, __k_t2_2)); (match __k_scrut_3 with | ((Option.some min), (Option.some form)) => (KayoLift.kLift (__kayo_checked_v2_nat_form_at_least form min bounds)) | _ => (pure true))); if __k_sc_4 then ((__kayo_req_v2_args_at_least pr ar bounds)) else pure false) | _ => (pure true)))
def kayo_v2_args_at_least_body : kayo_v2_args_at_leastIn → KayoBody kayo_v2_args_at_leastIn kayo_v2_args_at_leastOut Empty kayo_v2_args_at_leastOut
  | .call_v2_args_at_least ps args bounds => do let v ← __kayo_body_v2_args_at_least ps args bounds; pure (.ret_v2_args_at_least v)
def kayo_v2_args_at_least_step (r : kayo_v2_args_at_leastIn → Outcome kayo_v2_args_at_leastOut) (s : kayo_v2_args_at_leastIn) := (kayo_v2_args_at_least_body s).run r
theorem kayo_v2_args_at_least_fuel_mono : FuelMono (runFuel kayo_v2_args_at_least_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_args_at_least_body)
def __kayo_fn_v2_args_at_least_fuel (fuel : Nat) (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int)) : Outcome Bool := do
  match ← runFuel kayo_v2_args_at_least_step fuel (.call_v2_args_at_least ps args bounds) with
  | .ret_v2_args_at_least v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_args_at_least := @__kayo_fn_v2_args_at_least_fuel
def __kayo_fn_v2_args_at_least (ps : (List KGenericParam)) (args : (List KType)) (bounds : (KayoMap String Int)) : Outcome Bool := __kayo_fn_v2_args_at_least_fuel defaultFuel ps args bounds
end
@[expose] section
inductive kayo_v2_nat_in_rangeIn where
  | call_v2_nat_in_range (t : KType) (min : Int) (bounds : (KayoMap String Int))
inductive kayo_v2_nat_in_rangeOut where
  | ret_v2_nat_in_range : Bool → kayo_v2_nat_in_rangeOut
abbrev __kayo_req_v2_nat_in_range {ε : Type} (t : KType) (min : Int) (bounds : (KayoMap String Int)) : KayoBody kayo_v2_nat_in_rangeIn kayo_v2_nat_in_rangeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_v2_nat_in_range t min bounds)) fun
    | .ret_v2_nat_in_range v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_nat_in_range (t : KType) (min : Int) (bounds : (KayoMap String Int)) : KayoBody kayo_v2_nat_in_rangeIn kayo_v2_nat_in_rangeOut Empty Bool :=
  (do let __k_sc_2 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_v2_nat_differences t)); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun ok d => (if ok then (KayoLift.kLift (__kayo_checked_v2_nat_not_negative d bounds)) else pure false)) __k_fi_1); if __k_sc_2 then (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_v2_nat_form t)); (match __k_scrut_3 with | (Option.some form) => (KayoLift.kLift (__kayo_checked_v2_nat_form_at_least form min bounds)) | Option.none => (pure false))) else pure false)
def kayo_v2_nat_in_range_body : kayo_v2_nat_in_rangeIn → KayoBody kayo_v2_nat_in_rangeIn kayo_v2_nat_in_rangeOut Empty kayo_v2_nat_in_rangeOut
  | .call_v2_nat_in_range t min bounds => do let v ← __kayo_body_v2_nat_in_range t min bounds; pure (.ret_v2_nat_in_range v)
def kayo_v2_nat_in_range_step (r : kayo_v2_nat_in_rangeIn → Outcome kayo_v2_nat_in_rangeOut) (s : kayo_v2_nat_in_rangeIn) := (kayo_v2_nat_in_range_body s).run r
theorem kayo_v2_nat_in_range_fuel_mono : FuelMono (runFuel kayo_v2_nat_in_range_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_nat_in_range_body)
def __kayo_fn_v2_nat_in_range_fuel (fuel : Nat) (t : KType) (min : Int) (bounds : (KayoMap String Int)) : Outcome Bool := do
  match ← runFuel kayo_v2_nat_in_range_step fuel (.call_v2_nat_in_range t min bounds) with
  | .ret_v2_nat_in_range v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_nat_in_range := @__kayo_fn_v2_nat_in_range_fuel
def __kayo_fn_v2_nat_in_range (t : KType) (min : Int) (bounds : (KayoMap String Int)) : Outcome Bool := __kayo_fn_v2_nat_in_range_fuel defaultFuel t min bounds
end
@[expose] section
inductive kayo_v2_check_written_natsIn where
  | call_v2_check_written_nats (ts : (List KType)) (bounds : (KayoMap String Int))
inductive kayo_v2_check_written_natsOut where
  | ret_v2_check_written_nats : (Except String Unit) → kayo_v2_check_written_natsOut
abbrev __kayo_req_v2_check_written_nats {ε : Type} (ts : (List KType)) (bounds : (KayoMap String Int)) : KayoBody kayo_v2_check_written_natsIn kayo_v2_check_written_natsOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_v2_check_written_nats ts bounds)) fun
    | .ret_v2_check_written_nats v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_check_written_nats (ts : (List KType)) (bounds : (KayoMap String Int)) : KayoBody kayo_v2_check_written_natsIn kayo_v2_check_written_natsOut Empty (Except String Unit) :=
  KayoBody.finish ((do let __k_fl_0 ← (pure ts); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev t => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (match t with | (KType.Generic _ args) => ((__kayo_req_v2_check_written_nats (__kayo_fn_type_list_vec args) bounds)) | (KType.Tuple a rest) => ((__kayo_req_v2_check_written_nats ((__kayo_fn_type_list_vec rest) ++ [a]) bounds)) | (KType.MachineStates m _) => ((__kayo_req_v2_check_written_nats [m] bounds)) | (KType.NatLit _) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_v2_nat_in_range t (0 : Int) bounds)); if __k_if_4 then (pure (Except.ok ())) else (pure (Except.error "const-nat-out-of-range"))) | _ => (pure (Except.ok ()))))) __k_fi_1) : KayoBody kayo_v2_check_written_natsIn kayo_v2_check_written_natsOut String (Except String Unit)) Except.error
def kayo_v2_check_written_nats_body : kayo_v2_check_written_natsIn → KayoBody kayo_v2_check_written_natsIn kayo_v2_check_written_natsOut Empty kayo_v2_check_written_natsOut
  | .call_v2_check_written_nats ts bounds => do let v ← __kayo_body_v2_check_written_nats ts bounds; pure (.ret_v2_check_written_nats v)
def kayo_v2_check_written_nats_step (r : kayo_v2_check_written_natsIn → Outcome kayo_v2_check_written_natsOut) (s : kayo_v2_check_written_natsIn) := (kayo_v2_check_written_nats_body s).run r
theorem kayo_v2_check_written_nats_fuel_mono : FuelMono (runFuel kayo_v2_check_written_nats_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_check_written_nats_body)
def __kayo_fn_v2_check_written_nats_fuel (fuel : Nat) (ts : (List KType)) (bounds : (KayoMap String Int)) : Outcome (Except String Unit) := do
  match ← runFuel kayo_v2_check_written_nats_step fuel (.call_v2_check_written_nats ts bounds) with
  | .ret_v2_check_written_nats v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_check_written_nats := @__kayo_fn_v2_check_written_nats_fuel
def __kayo_fn_v2_check_written_nats (ts : (List KType)) (bounds : (KayoMap String Int)) : Outcome (Except String Unit) := __kayo_fn_v2_check_written_nats_fuel defaultFuel ts bounds
end
def __kayo_fn_v2_mentions (t : KType) (params : (List String)) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_v2_type_names t (KayoSet.empty : KayoSet String))); (let names := __k_lv_0; (do let __k_fl_1 ← (pure params); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun found p => (if found then pure true else (pure (KayoSet.contains names p)))) __k_fi_2))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_v2_closed_apps (apps : (List (String × (List KType)))) (params : (List String)) : Outcome (List (String × (List KType))) :=
  ((do let __k_fl_0 ← (pure apps); let __k_fi_1 ← (pure ([] : List (String × (List KType)))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_scrut_15 ← (do let __k_lv_7 ← (do let __k_fl_3 ← (pure (e).snd); let __k_fi_4 ← (pure ([] : List KType)); __k_fl_3.foldlM (fun __fold_acc_2 __fold_el_3 => (let t := __fold_el_3; (do let __k_e_6 ← (KayoBody.lift (__kayo_fn_v2_normal_type t)); pure (__fold_acc_2 ++ [__k_e_6])))) __k_fi_4); (let args := __k_lv_7; (do let __k_lv_10 ← (do let __k_fl_8 ← (pure args); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun found t => (if found then pure true else (KayoBody.lift (__kayo_fn_v2_mentions t params)))) __k_fi_9); (let «open» := __k_lv_10; (do let __k_if_14 ← (if «open» then pure true else (if ((e).fst == "") then (do let __k_nb_13 ← (do let __k_fl_11 ← (pure args); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun found t => (if found then pure true else (KayoBody.lift (__kayo_fn_v2_is_nat_form t (KayoMap.empty : KayoMap String Int))))) __k_fi_12); pure (!__k_nb_13)) else pure false)); if __k_if_14 then (pure Option.none) else (pure (Option.some ((e).fst, args)))))))); (match __k_scrut_15 with | (Option.some __fm_val_4) => (pure (__fold_acc_0 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : KayoBody Unit Unit Empty (List (String × (List KType)))).run (fun _ => .timeout)
def __kayo_fn_v2_declares_node (items : (List KTopItem)) (n : String) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found it => (if found then pure true else (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_v2_inst_node it)); (match __k_scrut_2 with | (Option.some (m, _)) => (pure (m == n)) | Option.none => (pure false))))) __k_fi_1)
def __kayo_fn_v2_node_key (name : String) (items : (List KTopItem)) (n : String) (mods : (List (String × (List KTopItem)))) : KayoRes String :=
  (do let __k_if_0 ← (KayoLift.kLift (__kayo_fn_v2_declares_node items n)); if __k_if_0 then (pure (KayoConcat.kConcat (KayoConcat.kConcat name "::") n)) else (do let __k_fl_1 ← (pure items); let __k_fi_2 ← (pure ""); __k_fl_1.foldlM (fun found it => (match it with | (KTopItem.Import m ids) => (do let __k_if_4 ← (do let __k_sc_3 ← (if (found == "") then (KayoLift.kLift (__kayo_fn_list_contains_str (__kayo_fn_id_list_vec ids) n)) else pure false); if __k_sc_3 then (KayoLift.kLift (__kayo_fn_v2_declares_node (__kayo_fn_v2_items_of m mods) n)) else pure false); if __k_if_4 then (pure (KayoConcat.kConcat (KayoConcat.kConcat m "::") n)) else (pure found)) | _ => (pure found))) __k_fi_2))
@[expose] section
inductive kayo_v2_type_appsIn where
  | call_v2_type_apps (t : KType) (acc : (List (String × (List KType))))
inductive kayo_v2_type_appsOut where
  | ret_v2_type_apps : (List (String × (List KType))) → kayo_v2_type_appsOut
abbrev __kayo_req_v2_type_apps {ε : Type} (t : KType) (acc : (List (String × (List KType)))) : KayoBody kayo_v2_type_appsIn kayo_v2_type_appsOut ε (List (String × (List KType))) :=
  KayoBody.bind (KayoBody.request (.call_v2_type_apps t acc)) fun
    | .ret_v2_type_apps v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_type_apps (t : KType) (acc : (List (String × (List KType)))) : KayoBody kayo_v2_type_appsIn kayo_v2_type_appsOut Empty (List (String × (List KType))) :=
  (match t with | (KType.Named n) => (pure (acc ++ [(n, ([] : List KType))])) | (KType.Generic n ts) => (do let __k_fl_0 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_1 ← (pure (acc ++ [(n, (__kayo_fn_type_list_vec ts))])); __k_fl_0.foldlM (fun s x => ((__kayo_req_v2_type_apps x s))) __k_fi_1) | (KType.Tuple a ts) => (do let __k_fl_2 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_3 ← ((__kayo_req_v2_type_apps a acc)); __k_fl_2.foldlM (fun s x => ((__kayo_req_v2_type_apps x s))) __k_fi_3) | (KType.MachineStates m _) => ((__kayo_req_v2_type_apps m acc)) | _ => (pure acc))
def kayo_v2_type_apps_body : kayo_v2_type_appsIn → KayoBody kayo_v2_type_appsIn kayo_v2_type_appsOut Empty kayo_v2_type_appsOut
  | .call_v2_type_apps t acc => do let v ← __kayo_body_v2_type_apps t acc; pure (.ret_v2_type_apps v)
def kayo_v2_type_apps_step (r : kayo_v2_type_appsIn → Outcome kayo_v2_type_appsOut) (s : kayo_v2_type_appsIn) := (kayo_v2_type_apps_body s).run r
theorem kayo_v2_type_apps_fuel_mono : FuelMono (runFuel kayo_v2_type_apps_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_type_apps_body)
def __kayo_fn_v2_type_apps_fuel (fuel : Nat) (t : KType) (acc : (List (String × (List KType)))) : Outcome (List (String × (List KType))) := do
  match ← runFuel kayo_v2_type_apps_step fuel (.call_v2_type_apps t acc) with
  | .ret_v2_type_apps v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_type_apps := @__kayo_fn_v2_type_apps_fuel
def __kayo_fn_v2_type_apps (t : KType) (acc : (List (String × (List KType)))) : Outcome (List (String × (List KType))) := __kayo_fn_v2_type_apps_fuel defaultFuel t acc
end
def __kayo_fn_v2_inst_graph (mods : (List (String × (List KTopItem)))) : Outcome (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType)))))) :=
  ((do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))); __k_fl_0.foldlM (fun g0 m => (do let __k_lv_2 ← (pure m); (let __k_p1_25 := (__k_lv_2).1; let __k_p2_26 := (__k_lv_2).2; (let name := __k_p1_25; (let items := __k_p2_26; (do let __k_lv_5 ← (do let __k_arg_4 ← (do let __k_a_3 ← (KayoLift.kLift (__kayo_fn_v2_imported items mods)); pure (__k_a_3 ++ items)); pure (__kayo_fn_v2_tape_groups __k_arg_4)); (let groups := __k_lv_5; (do let __k_fl_6 ← (pure items); let __k_fi_7 ← (pure g0); __k_fl_6.foldlM (fun g it => (do let __k_scrut_8 ← (KayoLift.kLift (__kayo_fn_v2_inst_node it)); (match __k_scrut_8 with | Option.none => (pure g) | (Option.some (n, is_machine)) => (do let __k_lv_9 ← (KayoBody.lift (__kayo_fn_v2_interface it groups)); (let __k_p1_23 := (__k_lv_9).1; let __k_p2_24 := (__k_lv_9).2; (let generics := __k_p1_23; (let types := __k_p2_24; (do let __k_lv_22 ← (do let __k_fl_10 ← (do let __k_fl_12 ← (pure types); let __k_fi_13 ← (pure ([] : List (String × (List KType)))); __k_fl_12.foldlM (fun acc t => (KayoBody.lift (__kayo_fn_v2_type_apps t acc))) __k_fi_13); let __k_fi_11 ← (pure ([] : List (String × (List KType)))); __k_fl_10.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_e_21 ← (do let __k_t1_15 ← (KayoLift.kLift (__kayo_fn_v2_node_key name items (e).fst mods)); let __k_t2_20 ← (do let __k_fl_16 ← (pure (e).snd); let __k_fi_17 ← (pure ([] : List KType)); __k_fl_16.foldlM (fun __fold_acc_2 __fold_el_3 => (let t := __fold_el_3; (do let __k_e_19 ← (KayoBody.lift (__kayo_fn_v2_normal_type t)); pure (__fold_acc_2 ++ [__k_e_19])))) __k_fi_17); pure (__k_t1_15, __k_t2_20)); pure (__fold_acc_0 ++ [__k_e_21])))) __k_fi_11); (let edges := __k_lv_22; (pure (KayoMap.insert g (KayoConcat.kConcat (KayoConcat.kConcat name "::") n) (is_machine, (generics, edges))))))))))))) __k_fi_7)))))))) __k_fi_1) : KayoBody Unit Unit Empty (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))).run (fun _ => .timeout)
@[expose] section
inductive kayo_v2_walk_instancesIn where
  | call_v2_walk_instances (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType))))
inductive kayo_v2_walk_instancesOut where
  | ret_v2_walk_instances : (Except String Unit) → kayo_v2_walk_instancesOut
abbrev __kayo_req_v2_walk_instances {ε : Type} (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) : KayoBody kayo_v2_walk_instancesIn kayo_v2_walk_instancesOut ε (Except String Unit) :=
  KayoBody.bind (KayoBody.request (.call_v2_walk_instances todo g seen)) fun
    | .ret_v2_walk_instances v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_walk_instances (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) : KayoBody kayo_v2_walk_instancesIn kayo_v2_walk_instancesOut Empty (Except String Unit) :=
  KayoBody.finish ((match todo with | [] => (pure (Except.ok ())) | (app :: rest) => (do let __k_if_2 ← (do let __k_fl_0 ← (pure seen); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found x => (if found then pure true else (pure (x == app)))) __k_fi_1); if __k_if_2 then ((__kayo_req_v2_walk_instances rest g seen)) else (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_v2_check_nats (app).snd)); KayoBody.err __k_tr_3); (do let __k_lv_5 ← (pure (KayoMap.getOr g (app).fst (false, (([] : List KGenericParam), ([] : List (String × (List KType))))))); (let __k_p1_20 := (__k_lv_5).1; let __k_p2_21 := (__k_lv_5).2; (let __k_p1_22 := (__k_p2_21).1; let __k_p2_23 := (__k_p2_21).2; (let params := __k_p1_22; (let edges := __k_p2_23; (do let __k_lv_7 ← (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_v2_param_names params)); KayoBody.lift (__kayo_fn_v2_bind __k_arg_6 (app).snd (KayoMap.empty : KayoMap String KType))); (let m := __k_lv_7; (do let __k_lv_17 ← (do let __k_fl_8 ← (pure edges); let __k_fi_9 ← (pure ([] : List (String × (List KType)))); __k_fl_8.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_e_16 ← (do let __k_t2_15 ← (do let __k_fl_11 ← (pure (e).snd); let __k_fi_12 ← (pure ([] : List KType)); __k_fl_11.foldlM (fun __fold_acc_2 __fold_el_3 => (let t := __fold_el_3; (do let __k_e_14 ← (KayoBody.lift (__kayo_fn_v2_subst t m)); pure (__fold_acc_2 ++ [__k_e_14])))) __k_fi_12); pure ((e).fst, __k_t2_15)); pure (__fold_acc_0 ++ [__k_e_16])))) __k_fi_9); (let next := __k_lv_17; (do let __k_arg_19 ← (do let __k_a_18 ← (KayoBody.lift (__kayo_fn_v2_closed_apps next ([] : List String))); pure (__k_a_18 ++ rest)); (__kayo_req_v2_walk_instances __k_arg_19 g (seen ++ [app]))))))))))))))) : KayoBody kayo_v2_walk_instancesIn kayo_v2_walk_instancesOut String (Except String Unit)) Except.error
def kayo_v2_walk_instances_body : kayo_v2_walk_instancesIn → KayoBody kayo_v2_walk_instancesIn kayo_v2_walk_instancesOut Empty kayo_v2_walk_instancesOut
  | .call_v2_walk_instances todo g seen => do let v ← __kayo_body_v2_walk_instances todo g seen; pure (.ret_v2_walk_instances v)
def kayo_v2_walk_instances_step (r : kayo_v2_walk_instancesIn → Outcome kayo_v2_walk_instancesOut) (s : kayo_v2_walk_instancesIn) := (kayo_v2_walk_instances_body s).run r
theorem kayo_v2_walk_instances_fuel_mono : FuelMono (runFuel kayo_v2_walk_instances_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_walk_instances_body)
def __kayo_fn_v2_walk_instances_fuel (fuel : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) : Outcome (Except String Unit) := do
  match ← runFuel kayo_v2_walk_instances_step fuel (.call_v2_walk_instances todo g seen) with
  | .ret_v2_walk_instances v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_walk_instances := @__kayo_fn_v2_walk_instances_fuel
def __kayo_fn_v2_walk_instances (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) : Outcome (Except String Unit) := __kayo_fn_v2_walk_instances_fuel defaultFuel todo g seen
end
def __kayo_fn_v2_written_types (it : KTopItem) (groups : (KayoMap String (List KTapeDecl))) : Outcome ((List KGenericParam) × (List KType)) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_v2_interface it groups)); (let __k_p1_7 := (__k_lv_0).1; let __k_p2_8 := (__k_lv_0).2; (let params := __k_p1_7; (let types := __k_p2_8; (match it with | (KTopItem.Refinement _ g imp spec _ _) => (pure ((__kayo_fn_v2_generic_params g), ([imp, spec] ++ (__kayo_fn_v2_bound_types (__kayo_fn_v2_generic_params g))))) | _ => (do let __k_t2_6 ← (do let __k_b_5 ← (do let __k_fl_1 ← (pure (__kayo_fn_v2_all_laws [it])); let __k_fi_2 ← (pure ([] : List KType)); __k_fl_1.foldlM (fun acc l => (do let __k_scrut_4 ← (do let __k_fb_3 ← (KayoLift.kLift (__kayo_fn_law_parts l)); pure (__k_fb_3).snd); (match __k_scrut_4 with | (KLawBody.ForallVals ps _) => (pure (__kayo_fn_v2_param_types ps acc)) | _ => (pure acc)))) __k_fi_2); pure (KayoConcat.kConcat (KayoConcat.kConcat types (__kayo_fn_v2_bound_types params)) __k_b_5)); pure (params, __k_t2_6))))))) : KayoBody Unit Unit Empty ((List KGenericParam) × (List KType))).run (fun _ => .timeout)
def __kayo_fn_v2_check_nat_ranges (mods : (List (String × (List KTopItem)))) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_v2_inst_graph mods)); (let g := __k_lv_0; (do let __k_lv_34 ← (do let __k_tr_1 ← (do let __k_fl_2 ← (pure mods); let __k_fi_3 ← (pure (Except.ok ([] : List (String × (List KType))))); __k_fl_2.foldlM (fun prev m => (do let __k_lv_4 ← (pure m); (let __k_p1_32 := (__k_lv_4).1; let __k_p2_33 := (__k_lv_4).2; (let name := __k_p1_32; (let items := __k_p2_33; (do let __k_lv_7 ← (do let __k_arg_6 ← (do let __k_a_5 ← (KayoLift.kLift (__kayo_fn_v2_imported items mods)); pure (__k_a_5 ++ items)); pure (__kayo_fn_v2_tape_groups __k_arg_6)); (let groups := __k_lv_7; (do let __k_fl_8 ← (pure items); let __k_fi_9 ← (pure prev); __k_fl_8.foldlM (fun acc0 it => (do let __k_lv_11 ← (do let __k_tr_10 ← (pure acc0); KayoBody.err __k_tr_10); (let acc := __k_lv_11; (do let __k_lv_12 ← (KayoBody.lift (__kayo_fn_v2_written_types it groups)); (let __k_p1_30 := (__k_lv_12).1; let __k_p2_31 := (__k_lv_12).2; (let params := __k_p1_30; (let types := __k_p2_31; (do let __k_lv_13 ← (KayoLift.kLift (__kayo_fn_v2_nat_bounds params)); (let bounds := __k_lv_13; (do let __k_lv_15 ← (do let __k_tr_14 ← (KayoBody.lift (__kayo_fn_v2_check_written_nats types bounds)); KayoBody.err __k_tr_14); (do let __k_lv_23 ← (do let __k_fl_16 ← (do let __k_fl_18 ← (pure types); let __k_fi_19 ← (pure ([] : List (String × (List KType)))); __k_fl_18.foldlM (fun a t => (KayoBody.lift (__kayo_fn_v2_type_apps t a))) __k_fi_19); let __k_fi_17 ← (pure ([] : List (String × (List KType)))); __k_fl_16.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_e_22 ← (do let __k_t1_21 ← (KayoLift.kLift (__kayo_fn_v2_node_key name items (e).fst mods)); pure (__k_t1_21, (e).snd)); pure (__fold_acc_0 ++ [__k_e_22])))) __k_fi_17); (let apps := __k_lv_23; (do let __k_if_26 ← (do let __k_fl_24 ← (pure apps); let __k_fi_25 ← (pure true); __k_fl_24.foldlM (fun ok e => (if ok then (KayoBody.lift (__kayo_fn_v2_args_at_least (((KayoMap.getOr g (e).fst (false, (([] : List KGenericParam), ([] : List (String × (List KType))))))).snd).fst (e).snd bounds)) else pure false)) __k_fi_25); if __k_if_26 then (do let __k_arg_29 ← (do let __k_b_28 ← (do let __k_arg_27 ← (KayoLift.kLift (__kayo_fn_v2_param_names params)); KayoBody.lift (__kayo_fn_v2_closed_apps apps __k_arg_27)); pure (acc ++ __k_b_28)); pure (Except.ok __k_arg_29)) else (pure (Except.error "const-nat-out-of-range"))))))))))))))) __k_fi_9)))))))) __k_fi_3); KayoBody.err __k_tr_1); (let roots := __k_lv_34; (KayoBody.lift (__kayo_fn_v2_walk_instances roots g ([] : List (String × (List KType))))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_v2_grows (t : KType) (params : (List String)) : Outcome Bool :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_v2_normal_type t)); (match __k_scrut_0 with | (KType.Named _) => (pure false) | n => (KayoBody.lift (__kayo_fn_v2_mentions n params)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_v2_mutual (reach : (KayoMap String (KayoSet String))) (a : String) (b : String) : Bool :=
  Id.run ((if (KayoSet.contains (KayoMap.getOr reach a (KayoSet.empty : KayoSet String)) b) then (pure (KayoSet.contains (KayoMap.getOr reach b (KayoSet.empty : KayoSet String)) a)) else pure false) : Id Bool)
@[expose] section
inductive kayo_v2_reachIn where
  | call_v2_reach (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String))
inductive kayo_v2_reachOut where
  | ret_v2_reach : (KayoSet String) → kayo_v2_reachOut
abbrev __kayo_req_v2_reach {ε : Type} (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) : KayoBody kayo_v2_reachIn kayo_v2_reachOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_v2_reach todo g seen)) fun
    | .ret_v2_reach v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_v2_reach (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) : KayoBody kayo_v2_reachIn kayo_v2_reachOut Empty (KayoSet String) :=
  (match todo with | [] => (pure seen) | (n :: rest) => (do let __k_lv_5 ← (do let __k_fl_0 ← (pure (((KayoMap.getOr g n (false, (([] : List KGenericParam), ([] : List (String × (List KType))))))).snd).snd); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_scrut_4 ← (do let __k_if_3 ← (if (KayoMap.contains g (e).fst) then (pure (!(KayoSet.contains seen (e).fst))) else pure false); if __k_if_3 then (pure (Option.some (e).fst)) else (pure Option.none)); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); (let next := __k_lv_5; (do let __k_arg_8 ← (do let __k_fl_6 ← (pure next); let __k_fi_7 ← (pure seen); __k_fl_6.foldlM (fun s x => (pure (KayoSet.insert s x))) __k_fi_7); (__kayo_req_v2_reach (rest ++ next) g __k_arg_8)))))
def kayo_v2_reach_body : kayo_v2_reachIn → KayoBody kayo_v2_reachIn kayo_v2_reachOut Empty kayo_v2_reachOut
  | .call_v2_reach todo g seen => do let v ← __kayo_body_v2_reach todo g seen; pure (.ret_v2_reach v)
def kayo_v2_reach_step (r : kayo_v2_reachIn → Outcome kayo_v2_reachOut) (s : kayo_v2_reachIn) := (kayo_v2_reach_body s).run r
theorem kayo_v2_reach_fuel_mono : FuelMono (runFuel kayo_v2_reach_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_v2_reach_body)
def __kayo_fn_v2_reach_fuel (fuel : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_v2_reach_step fuel (.call_v2_reach todo g seen) with
  | .ret_v2_reach v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_v2_reach := @__kayo_fn_v2_reach_fuel
def __kayo_fn_v2_reach (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_v2_reach_fuel defaultFuel todo g seen
end
def __kayo_fn_v2_check_recursion (mods : (List (String × (List KTopItem)))) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_v2_inst_graph mods)); (let g := __k_lv_0; (do let __k_lv_4 ← (do let __k_fl_1 ← (pure (g).entries); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (pure (__fold_acc_0 ++ [(e).fst])))) __k_fi_2); (let names := __k_lv_4; (do let __k_lv_8 ← (do let __k_fl_5 ← (pure names); let __k_fi_6 ← (pure (KayoMap.empty : KayoMap String (KayoSet String))); __k_fl_5.foldlM (fun m n => (do let __k_v_7 ← (KayoBody.lift (__kayo_fn_v2_reach [n] g (KayoSet.empty : KayoSet String))); pure (KayoMap.insert m n __k_v_7))) __k_fi_6); (let reach := __k_lv_8; (do let __k_fl_9 ← (pure names); let __k_fi_10 ← (pure (Except.ok ())); __k_fl_9.foldlM (fun prev a => (do let __k_lv_12 ← (do let __k_tr_11 ← (pure prev); KayoBody.err __k_tr_11); (do let __k_lv_13 ← (pure (KayoMap.getOr g a (false, (([] : List KGenericParam), ([] : List (String × (List KType))))))); (let __k_p1_20 := (__k_lv_13).1; let __k_p2_21 := (__k_lv_13).2; (let __k_p1_22 := (__k_p2_21).1; let __k_p2_23 := (__k_p2_21).2; (let gps := __k_p1_22; (let edges := __k_p2_23; (do let __k_lv_14 ← (KayoLift.kLift (__kayo_fn_v2_param_names gps)); (let params := __k_lv_14; (do let __k_lv_19 ← (do let __k_fl_15 ← (pure edges); let __k_fi_16 ← (pure false); __k_fl_15.foldlM (fun bad e => (if bad then pure true else (if (__kayo_fn_v2_mutual reach a (e).fst) then (do let __k_fl_17 ← (pure (e).snd); let __k_fi_18 ← (pure false); __k_fl_17.foldlM (fun b2 arg => (if b2 then pure true else (KayoBody.lift (__kayo_fn_v2_grows arg params)))) __k_fi_18) else pure false))) __k_fi_16); (let grows := __k_lv_19; (if grows then (pure (Except.error "polymorphic-recursion")) else (pure (Except.ok ())))))))))))))) __k_fi_10))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_verify_modules (decls : (List (String × (List KTopItem)))) (mods : (List (String × KProgram))) (done : (List KChecked)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((match mods with | [] => (match done with | [] => (pure (Except.ok ())) | _ => (pure (Except.error "elab-verify-failed"))) | (m :: mr) => (match done with | [] => (pure (Except.error "elab-verify-failed")) | (c :: cr) => (do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_strip_pub (__kayo_fn_program_items (m).snd))); KayoBody.lift (__kayo_fn_module_scope (m).fst __k_arg_0 decls)); (let scope := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_accept_elaborated scope (((c).env).typing).entries (c).prog (m).snd)); KayoBody.err __k_tr_2); (KayoBody.lift (__kayo_fn_verify_modules decls mr cr))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_check_resolved_modules (mods : (List (String × KProgram))) (written : (List (String × KProgram))) : Outcome (Except String (List KChecked)) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_v2_module_decls mods)); (let decls := __k_lv_0; (do let __k_lv_8 ← (do let __k_tr_1 ← (do let __k_fl_2 ← (pure decls); let __k_fi_3 ← (pure (Except.ok ())); __k_fl_2.foldlM (fun prev m => (do let __k_lv_5 ← (do let __k_tr_4 ← (pure prev); KayoBody.err __k_tr_4); (do let __k_lv_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_check_callable_names (m).snd)); KayoBody.err __k_tr_6); (KayoLift.kLift (__kayo_fn_check_scope_slots (m).fst (m).snd mods))))) __k_fi_3); KayoBody.err __k_tr_1); (do let __k_lv_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_v2_check_recursion decls)); KayoBody.err __k_tr_9); (do let __k_lv_13 ← (do let __k_fl_11 ← (pure decls); let __k_fi_12 ← (pure ([] : List KTopItem)); __k_fl_11.foldlM (fun acc m => (pure (acc ++ (m).snd))) __k_fi_12); (let items := __k_lv_13; (do let __k_lv_20 ← (do let __k_tr_14 ← (do let __k_fl_15 ← (pure mods); let __k_fi_16 ← (pure (Except.ok ())); __k_fl_15.foldlM (fun prev m => (do let __k_lv_18 ← (do let __k_tr_17 ← (pure prev); KayoBody.err __k_tr_17); (do let __k_arg_19 ← (KayoLift.kLift (__kayo_fn_module_items (m).fst written)); KayoBody.lift (__kayo_fn_check_v2_module (m).fst (m).snd __k_arg_19 items mods)))) __k_fi_16); KayoBody.err __k_tr_14); (do let __k_lv_24 ← (do let __k_fl_21 ← (do let __k_tr_23 ← (KayoBody.lift (__kayo_fn_module_envs mods mods)); KayoBody.err __k_tr_23); let __k_fi_22 ← (pure (KayoMap.empty : KayoMap String CheckEnv)); __k_fl_21.foldlM (fun acc e => (pure (KayoMap.insert acc (e).fst (e).snd))) __k_fi_22); (let envs := __k_lv_24; (do let __k_lv_40 ← (do let __k_tr_25 ← (do let __k_fl_26 ← (pure mods); let __k_fi_27 ← (pure (Except.ok (([] : List ((String × KProgram) × ((List KTopItem) × KChecked))), Option.none))); __k_fl_26.foldlM (fun prev m => (do let __k_lv_28 ← (KayoLift.kLift (__kayo_fn_strip_pub (__kayo_fn_program_items (m).snd))); (let own := __k_lv_28; (do let __k_lv_29 ← (KayoBody.lift (__kayo_fn_module_scope (m).fst own decls)); (let scope := __k_lv_29; (do let __k_lv_31 ← (do let __k_d_30 ← (KayoLift.kLift (__kayo_fn_empty_check_env )); pure (KayoMap.getOr envs (m).fst __k_d_30)); (let env := __k_lv_31; (do let __k_arg_33 ← (do let __k_tr_32 ← (pure prev); KayoBody.err __k_tr_32); let __k_arg_39 ← (do let __k_scrut_34 ← (KayoBody.lift (__kayo_fn_check_types scope env (m).snd)); (match __k_scrut_34 with | (Except.ok checked) => (do let __k_lv_36 ← (do let __k_tr_35 ← (KayoBody.lift (__kayo_fn_check_layout (m).fst own env decls)); KayoBody.err __k_tr_35); (pure (Except.ok (m, (scope, checked))))) | (Except.error code) => (do let __k_lv_38 ← (do let __k_tr_37 ← (if (__kayo_fn_is_late code) then (KayoBody.lift (__kayo_fn_check_layout (m).fst own env decls)) else (pure (Except.ok ()))); KayoBody.err __k_tr_37); (pure (Except.error code))))); pure (__kayo_fn_collected __k_arg_33 __k_arg_39))))))))) __k_fi_27); KayoBody.err __k_tr_25); (let __k_p1_65 := (__k_lv_40).1; let __k_p2_66 := (__k_lv_40).2; (let elabs := __k_p1_65; (let late := __k_p2_66; (do let __k_lv_42 ← (do let __k_tr_41 ← (KayoBody.lift (__kayo_fn_ordered_consts decls)); KayoBody.err __k_tr_41); (do let __k_lv_44 ← (do let __k_tr_43 ← (match late with | (Option.some code) => (pure (Except.error code)) | Option.none => (pure (Except.ok ()))); KayoBody.err __k_tr_43); (do let __k_lv_46 ← (do let __k_tr_45 ← (KayoBody.lift (__kayo_fn_v2_check_nat_ranges decls)); KayoBody.err __k_tr_45); (do let __k_lv_50 ← (do let __k_fl_47 ← (pure elabs); let __k_fi_48 ← (pure ([] : List KChecked)); __k_fl_47.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (pure (__fold_acc_0 ++ [((e).snd).snd])))) __k_fi_48); (let done := __k_lv_50; (do let __k_lv_52 ← (do let __k_tr_51 ← (KayoBody.lift (__kayo_fn_verify_modules decls mods done)); KayoBody.err __k_tr_51); (do let __k_lv_64 ← (do let __k_tr_53 ← (do let __k_arg_63 ← (do let __k_fl_54 ← (pure elabs); let __k_fi_55 ← (pure (KayoMap.empty : KayoMap String ModuleCalls)); __k_fl_54.foldlM (fun acc e => (do let __k_lv_56 ← (pure e); (let __k_p1_59 := (__k_lv_56).1; let __k_p2_60 := (__k_lv_56).2; (let m := __k_p1_59; (let __k_p1_61 := (__k_p2_60).1; let __k_p2_62 := (__k_p2_60).2; (let scope := __k_p1_61; (let checked := __k_p2_62; (do let __k_v_58 ← (do let __k_arg_57 ← (KayoLift.kLift (__kayo_fn_strip_pub (__kayo_fn_program_items (m).snd))); KayoBody.lift (__kayo_fn_module_calls __k_arg_57 scope (checked).prog (checked).env)); pure (KayoMap.insert acc (m).fst __k_v_58))))))))) __k_fi_55); KayoBody.lift (__kayo_fn_check_generic_resources __k_arg_63)); KayoBody.err __k_tr_53); (pure (Except.ok done)))))))))))))))))))))) : KayoBody Unit Unit String (Except String (List KChecked))) Except.error : KayoBody Unit Unit Empty (Except String (List KChecked))).run (fun _ => .timeout)
@[expose] section
inductive kayo_qualify_importIn where
  | call_qualify_import («prefix» : String) (it : KTopItem)
inductive kayo_qualify_importOut where
  | ret_qualify_import : KTopItem → kayo_qualify_importOut
abbrev __kayo_req_qualify_import {ε : Type} («prefix» : String) (it : KTopItem) : KayoBody kayo_qualify_importIn kayo_qualify_importOut ε KTopItem :=
  KayoBody.bind (KayoBody.request (.call_qualify_import «prefix» it)) fun
    | .ret_qualify_import v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_qualify_import («prefix» : String) (it : KTopItem) : KayoBody kayo_qualify_importIn kayo_qualify_importOut Empty KTopItem :=
  (match it with | (KTopItem.Import m ids) => (pure (KTopItem.Import (KayoConcat.kConcat «prefix» m) ids)) | (KTopItem.ImportPkg p m ids) => (pure (KTopItem.Import (KayoConcat.kConcat (KayoConcat.kConcat p "::") m) ids)) | (KTopItem.UseLawGroup (m :: [g]) v) => (pure (KTopItem.UseLawGroup [(KayoConcat.kConcat «prefix» m), g] v)) | (KTopItem.Pub inner) => (do let __k_ca_0 ← ((__kayo_req_qualify_import «prefix» inner)); pure (KTopItem.Pub __k_ca_0)) | _ => (pure it))
def kayo_qualify_import_body : kayo_qualify_importIn → KayoBody kayo_qualify_importIn kayo_qualify_importOut Empty kayo_qualify_importOut
  | .call_qualify_import «prefix» it => do let v ← __kayo_body_qualify_import «prefix» it; pure (.ret_qualify_import v)
def kayo_qualify_import_step (r : kayo_qualify_importIn → Outcome kayo_qualify_importOut) (s : kayo_qualify_importIn) := (kayo_qualify_import_body s).run r
theorem kayo_qualify_import_fuel_mono : FuelMono (runFuel kayo_qualify_import_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_qualify_import_body)
def __kayo_fn_qualify_import_fuel (fuel : Nat) («prefix» : String) (it : KTopItem) : Outcome KTopItem := do
  match ← runFuel kayo_qualify_import_step fuel (.call_qualify_import «prefix» it) with
  | .ret_qualify_import v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_qualify_import := @__kayo_fn_qualify_import_fuel
def __kayo_fn_qualify_import («prefix» : String) (it : KTopItem) : Outcome KTopItem := __kayo_fn_qualify_import_fuel defaultFuel «prefix» it
end
def __kayo_fn_qualify_module (m : (String × KProgram)) : Outcome (String × KProgram) :=
  ((do let __k_lv_0 ← (pure m); (let __k_p1_9 := (__k_lv_0).1; let __k_p2_10 := (__k_lv_0).2; (let name := __k_p1_9; (let prog := __k_p2_10; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_ctor_enum_name name (0 : UInt64) (UInt64.ofNat (name).utf8ByteSize))); (let package := __k_lv_1; (do let __k_lv_2 ← (if (package == "") then (pure "") else (pure (KayoConcat.kConcat package "::"))); (let «prefix» := __k_lv_2; (match prog with | (KProgram.Program items tests) => (do let __k_t2_8 ← (do let __k_ca_7 ← (do let __k_fl_3 ← (pure items); let __k_fi_4 ← (pure ([] : List KTopItem)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_e_6 ← (KayoBody.lift (__kayo_fn_qualify_import «prefix» it)); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_4); pure (KProgram.Program __k_ca_7 tests)); pure (name, __k_t2_8))))))))))) : KayoBody Unit Unit Empty (String × KProgram)).run (fun _ => .timeout)
def __kayo_fn_reexport_source (items : (List KTopItem)) (n : String) : KayoRes (Option String) :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun found it => (match found with | (Option.some _) => (pure found) | Option.none => (match it with | (KTopItem.Pub (KTopItem.Import m ids)) => (do let __k_if_2 ← (KayoLift.kLift (__kayo_fn_list_contains_str (__kayo_fn_id_list_vec ids) n)); if __k_if_2 then (pure (Option.some m)) else (pure Option.none)) | _ => (pure Option.none)))) __k_fi_1)
def __kayo_fn_export_origin (m : String) (n : String) (mods : (List (String × KProgram))) (fuel : (List (String × KProgram))) : KayoRes String :=
  (match fuel with | [] => (pure m) | (_ :: rest) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_module_items m mods)); (let items := __k_lv_0; (do let __k_if_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_pub_names items)); KayoLift.kLift (__kayo_fn_list_contains_str __k_arg_1 n)); if __k_if_2 then (pure m) else (do let __k_scrut_3 ← (KayoLift.kLift (__kayo_fn_reexport_source items n)); (match __k_scrut_3 with | (Option.some src) => (KayoLift.kLift (__kayo_fn_export_origin src n mods rest)) | Option.none => (pure m)))))))
def __kayo_fn_resolve_import (it : KTopItem) (mods : (List (String × KProgram))) : KayoRes (List KTopItem) :=
  (match it with | (KTopItem.Import m ids) | (KTopItem.Pub (KTopItem.Import m ids)) => (let names := (__kayo_fn_id_list_vec ids); (do let __k_if_4 ← (do let __k_fl_1 ← (pure names); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun all n => (if all then (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_fn_export_origin m n mods mods)); pure (__k_cmp_3 == m)) else pure false)) __k_fi_2); if __k_if_4 then (pure [(KTopItem.Import m ids)]) else (do let __k_fl_5 ← (pure names); let __k_fi_6 ← (pure ([] : List KTopItem)); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let n := __fold_el_1; (do let __k_e_9 ← (do let __k_ca_8 ← (KayoLift.kLift (__kayo_fn_export_origin m n mods mods)); pure (KTopItem.Import __k_ca_8 (KIdList.Single n))); pure (__fold_acc_0 ++ [__k_e_9])))) __k_fi_6))) | (KTopItem.Pub (KTopItem.ImportPkg p m ids)) => (pure [(KTopItem.ImportPkg p m ids)]) | _ => (pure [it]))
@[expose] def __kayo_fn_resolve_reexports (mods : (List (String × KProgram))) : KayoRes (List (String × KProgram)) :=
  (do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure ([] : List (String × KProgram))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let m := __fold_el_1; (do let __k_e_9 ← (let __k_scrut_3 := (m).snd; (match __k_scrut_3 with | (KProgram.Program items tests) => (do let __k_t2_8 ← (do let __k_ca_7 ← (do let __k_fl_4 ← (pure items); let __k_fi_5 ← (pure ([] : List KTopItem)); __k_fl_4.foldlM (fun acc it => (do let __k_b_6 ← (KayoLift.kLift (__kayo_fn_resolve_import it mods)); pure (acc ++ __k_b_6))) __k_fi_5); pure (KProgram.Program __k_ca_7 tests)); pure ((m).fst, __k_t2_8)))); pure (__fold_acc_0 ++ [__k_e_9])))) __k_fi_1)
@[expose] def __kayo_fn_check_module_imports (unqualified : (List (String × KProgram))) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_5 ← (do let __k_tr_0 ← (do let __k_fl_1 ← (pure unqualified); let __k_fi_2 ← (pure (Except.ok ())); __k_fl_1.foldlM (fun prev m => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure prev); KayoBody.err __k_tr_3); (KayoBody.lift (__kayo_fn_check_parse_parity (m).snd)))) __k_fi_2); KayoBody.err __k_tr_0); (do let __k_lv_10 ← (do let __k_fl_6 ← (pure unqualified); let __k_fi_7 ← (pure ([] : List (String × KProgram))); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let m := __fold_el_1; (do let __k_e_9 ← (KayoBody.lift (__kayo_fn_qualify_module m)); pure (__fold_acc_0 ++ [__k_e_9])))) __k_fi_7); (let srcs := __k_lv_10; (do let __k_lv_16 ← (do let __k_tr_11 ← (do let __k_fl_12 ← (pure srcs); let __k_fi_13 ← (pure (Except.ok ())); __k_fl_12.foldlM (fun prev m => (do let __k_lv_15 ← (do let __k_tr_14 ← (pure prev); KayoBody.err __k_tr_14); (KayoLift.kLift (__kayo_fn_check_imports_visible (__kayo_fn_program_items (m).snd) srcs)))) __k_fi_13); KayoBody.err __k_tr_11); (do let __k_lv_17 ← (KayoLift.kLift (__kayo_fn_resolve_reexports srcs)); (let written := __k_lv_17; (do let __k_lv_23 ← (do let __k_tr_18 ← (do let __k_fl_19 ← (pure written); let __k_fi_20 ← (pure (Except.ok ())); __k_fl_19.foldlM (fun prev m => (do let __k_lv_22 ← (do let __k_tr_21 ← (pure prev); KayoBody.err __k_tr_21); (KayoLift.kLift (__kayo_fn_check_param_minimums (m).snd)))) __k_fi_20); KayoBody.err __k_tr_18); (do let __k_lv_27 ← (do let __k_tr_24 ← (do let __k_arg_26 ← (do let __k_tr_25 ← (KayoBody.lift (__kayo_fn_resolve_modules written)); KayoBody.err __k_tr_25); KayoBody.lift (__kayo_fn_check_resolved_modules __k_arg_26 written)); KayoBody.err __k_tr_24); (pure (Except.ok ())))))))))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_program_typed (prog : KProgram) : Outcome (Except String KChecked) :=
  (KayoBody.finish ((let written := [("", prog)]; (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_parse_parity prog)); KayoBody.err __k_tr_1); (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoLift.kLift (__kayo_fn_check_imports_visible (__kayo_fn_program_items prog) ([] : List (String × KProgram)))); KayoBody.err __k_tr_3); (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoLift.kLift (__kayo_fn_check_param_minimums prog)); KayoBody.err __k_tr_5); (do let __k_scrut_10 ← (do let __k_tr_7 ← (do let __k_arg_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_resolve_modules written)); KayoBody.err __k_tr_8); KayoBody.lift (__kayo_fn_check_resolved_modules __k_arg_9 written)); KayoBody.err __k_tr_7); (match __k_scrut_10 with | (checked :: _) => (pure (Except.ok checked)) | [] => (pure (Except.error "type-mismatch")))))))) : KayoBody Unit Unit String (Except String KChecked)) Except.error : KayoBody Unit Unit Empty (Except String KChecked)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_program (prog : KProgram) : Outcome (Except String KProgram) :=
  (KayoBody.finish ((do let __k_lv_2 ← (do let __k_fb_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_program_typed prog)); KayoBody.err __k_tr_0); pure (__k_fb_1).prog); (match __k_lv_2 with | KProgram.Program __k_cv_5 __k_cv_6 => (let items := __k_cv_5; (let tests := __k_cv_6; (do let __k_arg_4 ← (do let __k_ca_3 ← (KayoLift.kLift (__kayo_fn_strip_pub items)); pure (KProgram.Program __k_ca_3 tests)); pure (Except.ok __k_arg_4)))))) : KayoBody Unit Unit String (Except String KProgram)) Except.error : KayoBody Unit Unit Empty (Except String KProgram)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_part (decls : (List KTopItem)) (env : CheckEnv) (prog : KProgram) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_check_types decls env prog)); KayoBody.err __k_tr_0); (let checked := __k_lv_1; (KayoBody.lift (__kayo_fn_accept_elaborated decls (((checked).env).typing).entries (checked).prog prog)))) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] section
inductive kayo_const_eval_orderIn where
  | call_const_eval_order (items : (List KTopItem))
inductive kayo_const_eval_orderOut where
  | ret_const_eval_order : (Except String (List KTopItem)) → kayo_const_eval_orderOut
abbrev __kayo_req_const_eval_order {ε : Type} (items : (List KTopItem)) : KayoBody kayo_const_eval_orderIn kayo_const_eval_orderOut ε (Except String (List KTopItem)) :=
  KayoBody.bind (KayoBody.request (.call_const_eval_order items)) fun
    | .ret_const_eval_order v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_const_eval_order (items : (List KTopItem)) : KayoBody kayo_const_eval_orderIn kayo_const_eval_orderOut Empty (Except String (List KTopItem)) :=
  KayoBody.finish ((do let __k_arg_4 ← (do let __k_fl_0 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_ordered_consts [("", items)])); KayoBody.err __k_tr_2); let __k_fi_1 ← (pure ([] : List KTopItem)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (pure (__fold_acc_0 ++ [((d).snd).fst])))) __k_fi_1); pure (Except.ok __k_arg_4)) : KayoBody kayo_const_eval_orderIn kayo_const_eval_orderOut String (Except String (List KTopItem))) Except.error
def kayo_const_eval_order_body : kayo_const_eval_orderIn → KayoBody kayo_const_eval_orderIn kayo_const_eval_orderOut Empty kayo_const_eval_orderOut
  | .call_const_eval_order items => do let v ← __kayo_body_const_eval_order items; pure (.ret_const_eval_order v)
def kayo_const_eval_order_step (r : kayo_const_eval_orderIn → Outcome kayo_const_eval_orderOut) (s : kayo_const_eval_orderIn) := (kayo_const_eval_order_body s).run r
theorem kayo_const_eval_order_fuel_mono : FuelMono (runFuel kayo_const_eval_order_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_const_eval_order_body)
def __kayo_fn_const_eval_order_fuel (fuel : Nat) (items : (List KTopItem)) : Outcome (Except String (List KTopItem)) := do
  match ← runFuel kayo_const_eval_order_step fuel (.call_const_eval_order items) with
  | .ret_const_eval_order v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_const_eval_order := @__kayo_fn_const_eval_order_fuel
def __kayo_fn_const_eval_order (items : (List KTopItem)) : Outcome (Except String (List KTopItem)) := __kayo_fn_const_eval_order_fuel defaultFuel items
end
@[expose] def __kayo_fn_document_scope (name : String) (prog : KProgram) (mods : (List (String × KProgram))) : Outcome NatScope :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_v2_module_decls mods)); (let decls := __k_lv_0; (do let __k_lv_2 ← (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_linear_consts decls)); (match __k_scrut_1 with | (Except.ok vs) => (pure vs) | (Except.error _) => (pure (KayoMap.empty : KayoMap String Int)))); (let values := __k_lv_2; (KayoLift.kLift (__kayo_fn_nat_scope name (__kayo_fn_program_items prog) decls values)))))) : KayoBody Unit Unit Empty NatScope).run (fun _ => .timeout)
@[expose] def __kayo_fn_float_type (n : String) : (Option KType) :=
  (match n with | "F32" => (Option.some (KType.F32 )) | "F64" => (Option.some (KType.F64 )) | _ => Option.none)
@[expose] def __kayo_fn_integer_type (n : String) : (Option KType) :=
  (match n with | "U8" => (Option.some (KType.U8 )) | "U16" => (Option.some (KType.U16 )) | "U32" => (Option.some (KType.U32 )) | "U64" => (Option.some (KType.U64 )) | "I64" => (Option.some (KType.I64 )) | "U256" => (Option.some (KType.U256 )) | "Int" => (Option.some (KType.Int )) | _ => Option.none)
def __kayo_fn_is_fixed_width_op_m5check (op : String) : Bool :=
  Id.run ((do let __k_sc_13 ← (do let __k_sc_12 ← (do let __k_sc_11 ← (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (op == "clz") then pure true else (pure (op == "ctz"))); if __k_sc_0 then pure true else (pure (op == "popcnt"))); if __k_sc_1 then pure true else (pure (op == "rotl"))); if __k_sc_2 then pure true else (pure (op == "rotr"))); if __k_sc_3 then pure true else (pure (op == "lt_s"))); if __k_sc_4 then pure true else (pure (op == "le_s"))); if __k_sc_5 then pure true else (pure (op == "gt_s"))); if __k_sc_6 then pure true else (pure (op == "ge_s"))); if __k_sc_7 then pure true else (pure (op == "div_s"))); if __k_sc_8 then pure true else (pure (op == "rem_s"))); if __k_sc_9 then pure true else (pure (op == "checked_div_s"))); if __k_sc_10 then pure true else (pure (op == "checked_rem_s"))); if __k_sc_11 then pure true else (pure (op == "shr_s_masked"))); if __k_sc_12 then pure true else (pure (op == "shr_s_sat"))); if __k_sc_13 then pure true else (pure (op == "sext"))) : Id Bool)
@[expose] section
inductive kayo_resolve_document_itemIn where
  | call_resolve_document_item (it : KTopItem) (cs : NatScope)
inductive kayo_resolve_document_itemOut where
  | ret_resolve_document_item : (Except String KTopItem) → kayo_resolve_document_itemOut
abbrev __kayo_req_resolve_document_item {ε : Type} (it : KTopItem) (cs : NatScope) : KayoBody kayo_resolve_document_itemIn kayo_resolve_document_itemOut ε (Except String KTopItem) :=
  KayoBody.bind (KayoBody.request (.call_resolve_document_item it cs)) fun
    | .ret_resolve_document_item v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_document_item (it : KTopItem) (cs : NatScope) : KayoBody kayo_resolve_document_itemIn kayo_resolve_document_itemOut Empty (Except String KTopItem) :=
  KayoBody.finish ((do let __k_lv_5 ← (do let __k_fl_0 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_desugar_top_items_pipes [it] cs)); KayoBody.err __k_tr_2); let __k_fi_1 ← (pure it); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_3 ← (pure __fold_acc); (let x := __fold_elem; (pure x)))) __k_fi_1); (let out := __k_lv_5; (do let __k_arg_6 ← (if (out == it) then (pure it) else (pure out)); pure (Except.ok __k_arg_6)))) : KayoBody kayo_resolve_document_itemIn kayo_resolve_document_itemOut String (Except String KTopItem)) Except.error
def kayo_resolve_document_item_body : kayo_resolve_document_itemIn → KayoBody kayo_resolve_document_itemIn kayo_resolve_document_itemOut Empty kayo_resolve_document_itemOut
  | .call_resolve_document_item it cs => do let v ← __kayo_body_resolve_document_item it cs; pure (.ret_resolve_document_item v)
def kayo_resolve_document_item_step (r : kayo_resolve_document_itemIn → Outcome kayo_resolve_document_itemOut) (s : kayo_resolve_document_itemIn) := (kayo_resolve_document_item_body s).run r
theorem kayo_resolve_document_item_fuel_mono : FuelMono (runFuel kayo_resolve_document_item_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_document_item_body)
def __kayo_fn_resolve_document_item_fuel (fuel : Nat) (it : KTopItem) (cs : NatScope) : Outcome (Except String KTopItem) := do
  match ← runFuel kayo_resolve_document_item_step fuel (.call_resolve_document_item it cs) with
  | .ret_resolve_document_item v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_document_item := @__kayo_fn_resolve_document_item_fuel
def __kayo_fn_resolve_document_item (it : KTopItem) (cs : NatScope) : Outcome (Except String KTopItem) := __kayo_fn_resolve_document_item_fuel defaultFuel it cs
end
@[expose] section
inductive kayo_resolve_document_testIn where
  | call_resolve_document_test (t : KTestDecl) (cs : NatScope)
inductive kayo_resolve_document_testOut where
  | ret_resolve_document_test : (Except String KTestDecl) → kayo_resolve_document_testOut
abbrev __kayo_req_resolve_document_test {ε : Type} (t : KTestDecl) (cs : NatScope) : KayoBody kayo_resolve_document_testIn kayo_resolve_document_testOut ε (Except String KTestDecl) :=
  KayoBody.bind (KayoBody.request (.call_resolve_document_test t cs)) fun
    | .ret_resolve_document_test v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_document_test (t : KTestDecl) (cs : NatScope) : KayoBody kayo_resolve_document_testIn kayo_resolve_document_testOut Empty (Except String KTestDecl) :=
  KayoBody.finish ((do let __k_lv_5 ← (do let __k_fl_0 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_desugar_tests_pipes [t] cs)); KayoBody.err __k_tr_2); let __k_fi_1 ← (pure t); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_3 ← (pure __fold_acc); (let x := __fold_elem; (pure x)))) __k_fi_1); (let out := __k_lv_5; (do let __k_arg_6 ← (if (out == t) then (pure t) else (pure out)); pure (Except.ok __k_arg_6)))) : KayoBody kayo_resolve_document_testIn kayo_resolve_document_testOut String (Except String KTestDecl)) Except.error
def kayo_resolve_document_test_body : kayo_resolve_document_testIn → KayoBody kayo_resolve_document_testIn kayo_resolve_document_testOut Empty kayo_resolve_document_testOut
  | .call_resolve_document_test t cs => do let v ← __kayo_body_resolve_document_test t cs; pure (.ret_resolve_document_test v)
def kayo_resolve_document_test_step (r : kayo_resolve_document_testIn → Outcome kayo_resolve_document_testOut) (s : kayo_resolve_document_testIn) := (kayo_resolve_document_test_body s).run r
theorem kayo_resolve_document_test_fuel_mono : FuelMono (runFuel kayo_resolve_document_test_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_document_test_body)
def __kayo_fn_resolve_document_test_fuel (fuel : Nat) (t : KTestDecl) (cs : NatScope) : Outcome (Except String KTestDecl) := do
  match ← runFuel kayo_resolve_document_test_step fuel (.call_resolve_document_test t cs) with
  | .ret_resolve_document_test v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_document_test := @__kayo_fn_resolve_document_test_fuel
def __kayo_fn_resolve_document_test (t : KTestDecl) (cs : NatScope) : Outcome (Except String KTestDecl) := __kayo_fn_resolve_document_test_fuel defaultFuel t cs
end

end KayoSpec
