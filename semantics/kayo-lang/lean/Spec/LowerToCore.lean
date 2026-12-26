module
public import Spec.LowerToCoreDecls
public import Spec.LowerToCoreCmp
public import Spec.LowerToCoreCanon
public import Spec.Types
public import Spec.Ast
public import IrSpec.CoreAst
public import Spec.Syntax
public import Spec.Check
public import Spec.Tyforms
public import Spec.Verify
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.IrSpec
open KayoSpec.RegexSpec
def __kayo_fn_with_types (env : CheckEnv) (binds : (KayoMap String KType)) : KayoRes CheckEnv :=
  (do let __k_sf_0 ← (KayoLift.kLift (__kayo_fn_bind_vars (env).typing binds)); pure ({ env with typing := __k_sf_0 } : CheckEnv))
def __kayo_fn_bind_fresh (ctx : LowerCtx) (name : String) (ty : KType) : KayoRes (Int × LowerCtx) :=
  (let id := (ctx).next_id; (do let __k_t2_3 ← (do let __k_sf_1 ← (KayoLift.kLift (__kayo_fn_with_types (ctx).env (KayoMap.insert (KayoMap.empty : KayoMap String KType) name ty))); let __k_sf_2 ← (KayoLift.kLift (KayoInt.kAdd id (1 : Int))); pure ({ ctx with vars := (KayoMap.insert (ctx).vars name id), env := __k_sf_1, next_id := __k_sf_2 } : LowerCtx)); pure (id, __k_t2_3)))
def __kayo_fn_bool_name (b : Bool) : String :=
  (if b then "true" else "false")
def __kayo_fn_join_space (xs : (List String)) : String :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ""); __k_fl_0.foldlM (fun acc s => (if (acc == "") then (pure s) else (if (s == "") then (pure acc) else (pure (KayoConcat.kConcat (KayoConcat.kConcat acc " ") s))))) __k_fi_1) : Id String)
def __kayo_fn_bracket (xs : (List String)) : String :=
  Id.run ((pure (KayoConcat.kConcat (KayoConcat.kConcat "[" (__kayo_fn_join_space xs)) "]")) : Id String)
def __kayo_fn_infer (e : KExpr) (ctx : LowerCtx) : KayoRes (Option KType) :=
  (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_verify_expr ((ctx).env).typing e Option.none)); (match __k_scrut_0 with | (Except.ok t) => (pure (Option.some t)) | (Except.error _) => (pure Option.none)))
def __kayo_fn_expected_or_inferred (e : KExpr) (ctx : LowerCtx) : KayoRes (Option KType) :=
  (let __k_scrut_0 := (ctx).expected; (match __k_scrut_0 with | (Option.some _) => (pure (ctx).expected) | Option.none => (KayoLift.kLift (__kayo_fn_infer e ctx))))
def __kayo_fn_built_ty (n : String) (e : KExpr) (ctx : LowerCtx) : KayoRes KType :=
  (if (!(KayoMap.contains ((ctx).env).type_params n)) then (pure (KType.Named n)) else (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_expected_or_inferred e ctx)); (match __k_scrut_0 with | (Option.some (KType.Generic m ts)) => (if (m == n) then (pure (KType.Generic n ts)) else (pure (KType.Named n))) | _ => (pure (KType.Named n)))))
def __kayo_fn_unwrap_pub (item : KTopItem) : KTopItem :=
  (match item with | (KTopItem.Pub inner) => (__kayo_fn_unwrap_pub inner) | other => other)
termination_by structural item
def __kayo_fn_collect_consts (items : (List KTopItem)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun names raw => (let __k_scrut_2 := (__kayo_fn_unwrap_pub raw); (match __k_scrut_2 with | (KTopItem.Const n _ _) => (pure (KayoSet.insert names n)) | _ => (pure names)))) __k_fi_1) : Id (KayoSet String))
def __kayo_fn_const_param (n : String) (min : Int) : ParamName :=
  (if (min == (0 : Int)) then (ParamName.ConstNat n) else (ParamName.ConstNatMin n min))
def __kayo_fn_core_x (ty : String) (node : Node) : CoreExpr :=
  (CoreExpr.Typed (CoreTy.Atom ty) node)
def __kayo_fn_core_num (ty : String) (n : Int) : CoreExpr :=
  (__kayo_fn_core_x ty (Node.Num (Signed.Positive n)))
def __kayo_fn_core_p (x : CoreExpr) : CoreExpr :=
  (CoreExpr.Typed (CoreTy.App "Struct" [(CoreTy.Atom "P")]) (Node.Record "P" (MaybeExpr.Absent ) [(FieldExpr.Field "x" x)]))
def __kayo_fn_core_var (ty : String) (id : Int) : CoreExpr :=
  (__kayo_fn_core_x ty (Node.Var (VarId.Id id)))
def __kayo_fn_lv2_abi_laws (its : (List KAbiItem)) : (List KLawDecl) :=
  Id.run ((do let __k_fl_0 ← (pure its); let __k_fi_1 ← (pure ([] : List KLawDecl)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_3 ← (match it with | (KAbiItem.Law l) => (pure (Option.some l)) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List KLawDecl))
def __kayo_fn_lv2_names (xs : (List String)) : String :=
  Id.run ((pure (KayoConcat.kConcat (KayoConcat.kConcat "[" (__kayo_fn_join_space xs)) "]")) : Id String)
def __kayo_fn_lv2_crash_refs (rs : (List CoreCrashRuleRef)) : String :=
  Id.run ((do let __k_arg_3 ← (do let __k_fl_0 ← (pure rs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let r := __fold_el_1; (pure (__fold_acc_0 ++ [(KayoConcat.kConcat (KayoConcat.kConcat (r).tape ".") (r).rule)])))) __k_fi_1); pure (__kayo_fn_lv2_names __k_arg_3)) : Id String)
def __kayo_fn_lv2_crash (crash : (Option CoreCrashClause)) : String :=
  Id.run ((match crash with | Option.none => (pure "") | (Option.some c) => (do let __k_a_2 ← (do let __k_b_1 ← (let __k_scrut_0 := (c).reboot; (match __k_scrut_0 with | (Option.some s) => (pure s) | Option.none => (pure "_"))); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(crash " (__kayo_fn_lv2_crash_refs (c).persist)) " ") (__kayo_fn_lv2_crash_refs (c).faults)) " ") (__kayo_fn_lv2_crash_refs (c).barrier)) " ") __k_b_1)); pure (KayoConcat.kConcat __k_a_2 ") "))) : Id String)
def __kayo_fn_lv2_const_param (n : String) (min : Int) : String :=
  Id.run ((if (min == (0 : Int)) then (pure (KayoConcat.kConcat (KayoConcat.kConcat "(const " n) ")")) else (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(const " n) " >= ") (toString (min : Int))) ")"))) : Id String)
def __kayo_fn_is_container (n : String) : Bool :=
  Id.run ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (n == "List") then pure true else (pure (n == "Option"))); if __k_sc_0 then pure true else (pure (n == "Set"))); if __k_sc_1 then pure true else (pure (n == "Map"))); if __k_sc_2 then pure true else (pure (n == "Result"))) : Id Bool)
def __kayo_fn_paren (xs : (List String)) : String :=
  Id.run ((pure (KayoConcat.kConcat (KayoConcat.kConcat "(" (__kayo_fn_join_space xs)) ")")) : Id String)
def __kayo_fn_render_signed (n : Signed) : String :=
  Id.run ((match n with | (Signed.Positive k) => (pure (toString (k : Int))) | (Signed.Negative k) => (pure (KayoConcat.kConcat "- " (toString (k : Int))))) : Id String)
def __kayo_fn_render_nat_term (t : NatTerm) : String :=
  (match t with | (NatTerm.Term n k) => (__kayo_fn_paren [n, (__kayo_fn_render_signed k)]))
@[expose] section
inductive kayo_render_tyIn where
  | call_render_ty (t : CoreTy)
inductive kayo_render_tyOut where
  | ret_render_ty : String → kayo_render_tyOut
abbrev __kayo_req_render_ty {ε : Type} (t : CoreTy) : KayoBody kayo_render_tyIn kayo_render_tyOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_ty t)) fun
    | .ret_render_ty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_render_ty (t : CoreTy) : KayoBody kayo_render_tyIn kayo_render_tyOut Empty String :=
  (match t with | (CoreTy.Atom n) => (pure n) | (CoreTy.App n ts) => (do let __k_arg_5 ← (do let __k_b_4 ← (do let __k_fl_0 ← (pure ts); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_render_ty x)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (KayoConcat.kConcat [n] __k_b_4)); pure (__kayo_fn_bracket __k_arg_5)) | (CoreTy.Nat c ts) => (do let __k_arg_10 ← (do let __k_b_9 ← (do let __k_fl_6 ← (pure ts); let __k_fi_7 ← (pure ([] : List String)); __k_fl_6.foldlM (fun __fold_acc_2 __fold_el_3 => (let t := __fold_el_3; (pure (__fold_acc_2 ++ [(__kayo_fn_render_nat_term t)])))) __k_fi_7); pure (KayoConcat.kConcat ["nat", (__kayo_fn_render_signed c)] __k_b_9)); pure (__kayo_fn_paren __k_arg_10)))
def kayo_render_ty_body : kayo_render_tyIn → KayoBody kayo_render_tyIn kayo_render_tyOut Empty kayo_render_tyOut
  | .call_render_ty t => do let v ← __kayo_body_render_ty t; pure (.ret_render_ty v)
def kayo_render_ty_step (r : kayo_render_tyIn → Outcome kayo_render_tyOut) (s : kayo_render_tyIn) := (kayo_render_ty_body s).run r
theorem kayo_render_ty_fuel_mono : FuelMono (runFuel kayo_render_ty_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_render_ty_body)
def __kayo_fn_render_ty_fuel (fuel : Nat) (t : CoreTy) : Outcome String := do
  match ← runFuel kayo_render_ty_step fuel (.call_render_ty t) with
  | .ret_render_ty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_ty := @__kayo_fn_render_ty_fuel
def __kayo_fn_render_ty (t : CoreTy) : Outcome String := __kayo_fn_render_ty_fuel defaultFuel t
end
def __kayo_fn_lower_signed (n : Int) : Signed :=
  Id.run ((if (decide (n < (0 : Int))) then (pure (Signed.Negative (((0 : Int) : Int) - n))) else (pure (Signed.Positive n))) : Id Signed)
def __kayo_checked_lower_signed (n : Int) : KayoRes Signed :=
  (if (decide (n < (0 : Int))) then (do let __k_ca_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) n)); pure (Signed.Negative __k_ca_0)) else (pure (Signed.Positive n)))
def __kayo_fn_nat_ty (t : KType) : Outcome CoreTy :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_v2_nat_form t)); (match __k_scrut_0 with | (Option.some form) => (do let __k_ca_1 ← (KayoLift.kLift (__kayo_checked_lower_signed (form).constant)); let __k_ca_7 ← (do let __k_fl_2 ← (pure (form).terms); let __k_fi_3 ← (pure ([] : List NatTerm)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (do let __k_e_6 ← (do let __k_ca_5 ← (KayoLift.kLift (__kayo_checked_lower_signed (e).snd)); pure (NatTerm.Term (e).fst __k_ca_5)); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_3); pure (CoreTy.Nat __k_ca_1 __k_ca_7)) | Option.none => (pure (CoreTy.Atom "Unknown")))) : KayoBody Unit Unit Empty CoreTy).run (fun _ => .timeout)
@[expose] section
inductive kayo_pair_tyIn where
  | call_pair_ty (xs : (List CoreTy))
inductive kayo_pair_tyOut where
  | ret_pair_ty : CoreTy → kayo_pair_tyOut
abbrev __kayo_req_pair_ty {ε : Type} (xs : (List CoreTy)) : KayoBody kayo_pair_tyIn kayo_pair_tyOut ε CoreTy :=
  KayoBody.bind (KayoBody.request (.call_pair_ty xs)) fun
    | .ret_pair_ty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_pair_ty (xs : (List CoreTy)) : KayoBody kayo_pair_tyIn kayo_pair_tyOut Empty CoreTy :=
  (match xs with | [] => (pure (CoreTy.Atom "Unit")) | [x] => (pure x) | (x :: rest) => (do let __k_ca_1 ← (do let __k_el_0 ← ((__kayo_req_pair_ty rest)); pure [x, __k_el_0]); pure (CoreTy.App "Pair" __k_ca_1)))
def kayo_pair_ty_body : kayo_pair_tyIn → KayoBody kayo_pair_tyIn kayo_pair_tyOut Empty kayo_pair_tyOut
  | .call_pair_ty xs => do let v ← __kayo_body_pair_ty xs; pure (.ret_pair_ty v)
def kayo_pair_ty_step (r : kayo_pair_tyIn → Outcome kayo_pair_tyOut) (s : kayo_pair_tyIn) := (kayo_pair_ty_body s).run r
theorem kayo_pair_ty_fuel_mono : FuelMono (runFuel kayo_pair_ty_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pair_ty_body)
def __kayo_fn_pair_ty_fuel (fuel : Nat) (xs : (List CoreTy)) : Outcome CoreTy := do
  match ← runFuel kayo_pair_ty_step fuel (.call_pair_ty xs) with
  | .ret_pair_ty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pair_ty := @__kayo_fn_pair_ty_fuel
def __kayo_fn_pair_ty (xs : (List CoreTy)) : Outcome CoreTy := __kayo_fn_pair_ty_fuel defaultFuel xs
end
def __kayo_fn_width_name (t : KType) : (Option String) :=
  (match t with | (KType.U8 ) => (Option.some "U8") | (KType.U16 ) => (Option.some "U16") | (KType.U32 ) => (Option.some "U32") | (KType.U64 ) => (Option.some "U64") | (KType.I64 ) => (Option.some "I64") | (KType.U256 ) => (Option.some "U256") | (KType.Int ) => (Option.some "Int") | (KType.F32 ) => (Option.some "F32") | (KType.F64 ) => (Option.some "F64") | _ => Option.none)
def __kayo_fn_scalar_atom (t : KType) : (Option String) :=
  (match t with | (KType.Bool ) => (Option.some "Bool") | (KType.Str ) => (Option.some "Str") | (KType.Bytes ) => (Option.some "Bytes") | (KType.Unit ) => (Option.some "Unit") | _ => (__kayo_fn_width_name t))
@[expose] section
inductive kayo_sig_tyIn where
  | call_sig_ty (t : KType) (nats : (KayoMap String Int))
inductive kayo_sig_tyOut where
  | ret_sig_ty : CoreTy → kayo_sig_tyOut
abbrev __kayo_req_sig_ty {ε : Type} (t : KType) (nats : (KayoMap String Int)) : KayoBody kayo_sig_tyIn kayo_sig_tyOut ε CoreTy :=
  KayoBody.bind (KayoBody.request (.call_sig_ty t nats)) fun
    | .ret_sig_ty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_sig_ty (t : KType) (nats : (KayoMap String Int)) : KayoBody kayo_sig_tyIn kayo_sig_tyOut Empty CoreTy :=
  (let __k_scrut_0 := (__kayo_fn_scalar_atom t); (match __k_scrut_0 with | (Option.some a) => (pure (CoreTy.Atom a)) | Option.none => (match t with | (KType.NatLit _) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (KayoBody.lift (__kayo_fn_nat_ty t)) | (KType.Named n) => (if (KayoMap.contains nats n) then (KayoBody.lift (__kayo_fn_nat_ty t)) else (pure (CoreTy.App "Named" [(CoreTy.Atom n)]))) | (KType.Generic n args) => (do let __k_lv_5 ← (do let __k_fl_1 ← (pure (__kayo_fn_type_list_vec args)); let __k_fi_2 ← (pure ([] : List CoreTy)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_e_4 ← ((__kayo_req_sig_ty a nats)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_2); (let xs := __k_lv_5; (if (__kayo_fn_is_container n) then (pure (CoreTy.App n xs)) else (pure (CoreTy.App "Named" (KayoConcat.kConcat [(CoreTy.Atom n)] xs)))))) | (KType.Tuple first rest) => (do let __k_arg_10 ← (do let __k_fl_6 ← (pure (KayoConcat.kConcat [first] (__kayo_fn_type_list_vec rest))); let __k_fi_7 ← (pure ([] : List CoreTy)); __k_fl_6.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_9 ← ((__kayo_req_sig_ty x nats)); pure (__fold_acc_2 ++ [__k_e_9])))) __k_fi_7); KayoBody.lift (__kayo_fn_pair_ty __k_arg_10)) | (KType.MachineStates m _) => ((__kayo_req_sig_ty m nats)) | _ => (pure (CoreTy.Atom "Unknown")))))
def kayo_sig_ty_body : kayo_sig_tyIn → KayoBody kayo_sig_tyIn kayo_sig_tyOut Empty kayo_sig_tyOut
  | .call_sig_ty t nats => do let v ← __kayo_body_sig_ty t nats; pure (.ret_sig_ty v)
def kayo_sig_ty_step (r : kayo_sig_tyIn → Outcome kayo_sig_tyOut) (s : kayo_sig_tyIn) := (kayo_sig_ty_body s).run r
theorem kayo_sig_ty_fuel_mono : FuelMono (runFuel kayo_sig_ty_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_sig_ty_body)
def __kayo_fn_sig_ty_fuel (fuel : Nat) (t : KType) (nats : (KayoMap String Int)) : Outcome CoreTy := do
  match ← runFuel kayo_sig_ty_step fuel (.call_sig_ty t nats) with
  | .ret_sig_ty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sig_ty := @__kayo_fn_sig_ty_fuel
def __kayo_fn_sig_ty (t : KType) (nats : (KayoMap String Int)) : Outcome CoreTy := __kayo_fn_sig_ty_fuel defaultFuel t nats
end
@[expose] section
inductive kayo_lv2_tyIn where
  | call_lv2_ty (t : KType)
inductive kayo_lv2_tyOut where
  | ret_lv2_ty : String → kayo_lv2_tyOut
abbrev __kayo_req_lv2_ty {ε : Type} (t : KType) : KayoBody kayo_lv2_tyIn kayo_lv2_tyOut ε String :=
  KayoBody.bind (KayoBody.request (.call_lv2_ty t)) fun
    | .ret_lv2_ty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lv2_ty (t : KType) : KayoBody kayo_lv2_tyIn kayo_lv2_tyOut Empty String :=
  (match t with | (KType.NatLit n) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "(nat " (toString (n : Int))) ")")) | (KType.NatAdd a b) => (do let __k_a_4 ← (do let __k_a_2 ← (do let __k_a_1 ← (do let __k_b_0 ← ((__kayo_req_lv2_ty a)); pure (KayoConcat.kConcat "(+ " __k_b_0)); pure (KayoConcat.kConcat __k_a_1 " ")); let __k_b_3 ← ((__kayo_req_lv2_ty b)); pure (KayoConcat.kConcat __k_a_2 __k_b_3)); pure (KayoConcat.kConcat __k_a_4 ")")) | (KType.NatSub a b) => (do let __k_a_9 ← (do let __k_a_7 ← (do let __k_a_6 ← (do let __k_b_5 ← ((__kayo_req_lv2_ty a)); pure (KayoConcat.kConcat "(- " __k_b_5)); pure (KayoConcat.kConcat __k_a_6 " ")); let __k_b_8 ← ((__kayo_req_lv2_ty b)); pure (KayoConcat.kConcat __k_a_7 __k_b_8)); pure (KayoConcat.kConcat __k_a_9 ")")) | (KType.NatMul a b) => (do let __k_a_14 ← (do let __k_a_12 ← (do let __k_a_11 ← (do let __k_b_10 ← ((__kayo_req_lv2_ty a)); pure (KayoConcat.kConcat "(* " __k_b_10)); pure (KayoConcat.kConcat __k_a_11 " ")); let __k_b_13 ← ((__kayo_req_lv2_ty b)); pure (KayoConcat.kConcat __k_a_12 __k_b_13)); pure (KayoConcat.kConcat __k_a_14 ")")) | (KType.MachineStates m _) => ((__kayo_req_lv2_ty m)) | (KType.Generic n args) => (do let __k_a_24 ← (do let __k_b_23 ← (do let __k_arg_22 ← (do let __k_a_16 ← (do let __k_el_15 ← (if (__kayo_fn_is_container n) then (pure n) else (pure (KayoConcat.kConcat "Named " n))); pure [__k_el_15]); let __k_b_21 ← (do let __k_fl_17 ← (pure (__kayo_fn_type_list_vec args)); let __k_fi_18 ← (pure ([] : List String)); __k_fl_17.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_e_20 ← ((__kayo_req_lv2_ty a)); pure (__fold_acc_0 ++ [__k_e_20])))) __k_fi_18); pure (KayoConcat.kConcat __k_a_16 __k_b_21)); pure (__kayo_fn_join_space __k_arg_22)); pure (KayoConcat.kConcat "[" __k_b_23)); pure (KayoConcat.kConcat __k_a_24 "]")) | _ => (do let __k_arg_25 ← (KayoBody.lift (__kayo_fn_sig_ty t (KayoMap.empty : KayoMap String Int))); KayoBody.lift (__kayo_fn_render_ty __k_arg_25)))
def kayo_lv2_ty_body : kayo_lv2_tyIn → KayoBody kayo_lv2_tyIn kayo_lv2_tyOut Empty kayo_lv2_tyOut
  | .call_lv2_ty t => do let v ← __kayo_body_lv2_ty t; pure (.ret_lv2_ty v)
def kayo_lv2_ty_step (r : kayo_lv2_tyIn → Outcome kayo_lv2_tyOut) (s : kayo_lv2_tyIn) := (kayo_lv2_ty_body s).run r
theorem kayo_lv2_ty_fuel_mono : FuelMono (runFuel kayo_lv2_ty_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lv2_ty_body)
def __kayo_fn_lv2_ty_fuel (fuel : Nat) (t : KType) : Outcome String := do
  match ← runFuel kayo_lv2_ty_step fuel (.call_lv2_ty t) with
  | .ret_lv2_ty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lv2_ty := @__kayo_fn_lv2_ty_fuel
def __kayo_fn_lv2_ty (t : KType) : Outcome String := __kayo_fn_lv2_ty_fuel defaultFuel t
end
def __kayo_fn_lv2_generic_params (g : KGenericParams) : Outcome String :=
  ((do let __k_a_13 ← (do let __k_b_12 ← (do let __k_arg_11 ← (do let __k_fl_0 ← (pure (__kayo_fn_v2_generic_params g)); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_10 ← (match p with | (KGenericParam.Type n) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "(type " n) ")")) | (KGenericParam.Bound n b) => (do let __k_a_4 ← (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_lv2_ty b)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(type " n) " ") __k_b_3)); pure (KayoConcat.kConcat __k_a_4 ")")) | (KGenericParam.RefBound n i sp) => (do let __k_a_9 ← (do let __k_a_7 ← (do let __k_a_6 ← (do let __k_b_5 ← (KayoBody.lift (__kayo_fn_lv2_ty i)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(refines " n) " ") __k_b_5)); pure (KayoConcat.kConcat __k_a_6 " ")); let __k_b_8 ← (KayoBody.lift (__kayo_fn_lv2_ty sp)); pure (KayoConcat.kConcat __k_a_7 __k_b_8)); pure (KayoConcat.kConcat __k_a_9 ")")) | (KGenericParam.ConstNat n) => (pure (__kayo_fn_lv2_const_param n (0 : Int))) | (KGenericParam.ConstNatGe n min) => (pure (__kayo_fn_lv2_const_param n min))); pure (__fold_acc_0 ++ [__k_e_10])))) __k_fi_1); pure (__kayo_fn_join_space __k_arg_11)); pure (KayoConcat.kConcat "[" __k_b_12)); pure (KayoConcat.kConcat __k_a_13 "]")) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_lv2_has_flag (attrs : (List KAttr)) (flag : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found a => (match a with | (KAttr.Flag f) => (if found then pure true else (pure (f == flag))) | _ => (pure found))) __k_fi_1) : Id Bool)
def __kayo_fn_lv2_using (u : KUsing) : String :=
  Id.run ((match u with | (KUsing.None ) => (pure "[]") | (KUsing.Groups gs) => (do let __k_a_6 ← (do let __k_b_5 ← (do let __k_arg_4 ← (do let __k_fl_0 ← (pure gs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let g := __fold_el_1; (do let __k_e_3 ← (match g with | (KUsingGroup.Group n v) => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" n) " ") v) " [])")) | (KUsingGroup.Except n v ids) => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" n) " ") v) " ") (__kayo_fn_lv2_names (__kayo_fn_id_list_vec ids))) ")"))); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (__kayo_fn_join_space __k_arg_4)); pure (KayoConcat.kConcat "[" __k_b_5)); pure (KayoConcat.kConcat __k_a_6 "]"))) : Id String)
def __kayo_fn_lv2_law (l : KLawDecl) : String :=
  Id.run ((match l with | (KLawDecl.Law n _) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "(law " n) " [])")) | (KLawDecl.LawUsing n _ u) => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(law " n) " ") (__kayo_fn_lv2_using u)) ")")) | (KLawDecl.Premise n _ u) => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(premise " n) " ") (__kayo_fn_lv2_using u)) ")"))) : Id String)
def __kayo_fn_lv2_module_path (segs : (List String)) : (String × String) :=
  Id.run ((do let __k_fl_0 ← (pure segs); let __k_fi_1 ← (pure ("", "")); __k_fl_0.foldlM (fun acc seg => (do let __k_lv_2 ← (pure acc); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let «prefix» := __k_p1_3; (let last := __k_p2_4; (if (last == "") then (pure («prefix», seg)) else (if («prefix» == "") then (pure (last, seg)) else (pure ((KayoConcat.kConcat (KayoConcat.kConcat «prefix» "::") last), seg))))))))) __k_fi_1) : Id (String × String))
def __kayo_fn_lv2_opt_ty (t : (Option KType)) : Outcome String :=
  ((match t with | (Option.some x) => (KayoBody.lift (__kayo_fn_lv2_ty x)) | Option.none => (pure "_")) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_lv2_params (ps : (List KParam)) : Outcome String :=
  ((do let __k_a_8 ← (do let __k_b_7 ← (do let __k_arg_6 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_5 ← (match p with | (KParam.Param n t) => (do let __k_a_4 ← (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_lv2_ty t)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" n) " ") __k_b_3)); pure (KayoConcat.kConcat __k_a_4 ")"))); pure (__fold_acc_0 ++ [__k_e_5])))) __k_fi_1); pure (__kayo_fn_join_space __k_arg_6)); pure (KayoConcat.kConcat "[" __k_b_7)); pure (KayoConcat.kConcat __k_a_8 "]")) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_lower_crash_refs (rs : (List (String × String))) : (List CoreCrashRuleRef) :=
  Id.run ((do let __k_fl_0 ← (pure rs); let __k_fi_1 ← (pure ([] : List CoreCrashRuleRef)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let r := __fold_el_1; (pure (__fold_acc_0 ++ [({ tape := (r).fst, rule := (r).snd } : CoreCrashRuleRef)])))) __k_fi_1) : Id (List CoreCrashRuleRef))
def __kayo_fn_lower_crash (fs : KCrashFields) : CoreCrashClause :=
  Id.run ((let p := (__kayo_fn_crash_parts fs); (pure ({ persist := (__kayo_fn_lower_crash_refs (p).persist), faults := (__kayo_fn_lower_crash_refs (p).faults), barrier := (__kayo_fn_lower_crash_refs (p).barrier), reboot := (p).reboot } : CoreCrashClause))) : Id CoreCrashClause)
def __kayo_fn_lv2_refine_fields (fs : (List KRefineField)) : KayoRes (String × ((List String) × ((List String) × (Option CoreCrashClause)))) :=
  (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ("_", (([] : List String), (([] : List String), Option.none)))); __k_fl_0.foldlM (fun acc f => (do let __k_lv_2 ← (pure acc); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let map := __k_p1_3; (let __k_p1_5 := (__k_p2_4).1; let __k_p2_6 := (__k_p2_4).2; (let observes := __k_p1_5; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (let undefs := __k_p1_7; (let crash := __k_p2_8; (match f with | (KRefineField.Map (KExpr.Var r)) => (pure (r, (observes, (undefs, crash)))) | (KRefineField.Map _) => (pure ("?", (observes, (undefs, crash)))) | (KRefineField.Observes ids) => (pure (map, ((observes ++ (__kayo_fn_id_list_vec ids)), (undefs, crash)))) | (KRefineField.AllowUndef ids) => (pure (map, (observes, ((undefs ++ (__kayo_fn_id_list_vec ids)), crash)))) | (KRefineField.Crash cs) => (pure (map, (observes, (undefs, (Option.some (__kayo_fn_lower_crash cs)))))))))))))))) __k_fi_1)
def __kayo_fn_lower_v2_item (item : KTopItem) : Outcome (List String) :=
  ((let __k_scrut_0 := (__kayo_fn_unwrap_pub item); (match __k_scrut_0 with | (KTopItem.Abi n g its) => (do let __k_lv_11 ← (do let __k_fl_1 ← (pure its); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_10 ← (match it with | (KAbiItem.FnSig f ps rt) => (do let __k_arg_9 ← (do let __k_a_8 ← (do let __k_a_6 ← (do let __k_a_5 ← (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_lv2_params ps)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(fn " f) " ") __k_b_4)); pure (KayoConcat.kConcat __k_a_5 " ")); let __k_b_7 ← (KayoBody.lift (__kayo_fn_lv2_ty rt)); pure (KayoConcat.kConcat __k_a_6 __k_b_7)); pure (KayoConcat.kConcat __k_a_8 ")")); pure (Option.some __k_arg_9)) | _ => (pure Option.none)); (match __k_scrut_10 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_2); (let fns := __k_lv_11; (do let __k_lv_22 ← (do let __k_fl_12 ← (pure its); let __k_fi_13 ← (pure ([] : List String)); __k_fl_12.foldlM (fun __fold_acc_3 __fold_el_4 => (let it := __fold_el_4; (do let __k_scrut_21 ← (match it with | (KAbiItem.RuleSig r ps rt) => (do let __k_arg_20 ← (do let __k_a_19 ← (do let __k_a_17 ← (do let __k_a_16 ← (do let __k_b_15 ← (KayoBody.lift (__kayo_fn_lv2_params ps)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(rule " r) " ") __k_b_15)); pure (KayoConcat.kConcat __k_a_16 " ")); let __k_b_18 ← (KayoBody.lift (__kayo_fn_lv2_opt_ty rt)); pure (KayoConcat.kConcat __k_a_17 __k_b_18)); pure (KayoConcat.kConcat __k_a_19 ")")); pure (Option.some __k_arg_20)) | _ => (pure Option.none)); (match __k_scrut_21 with | (Option.some __fm_val_5) => (pure (__fold_acc_3 ++ [__fm_val_5])) | Option.none => (pure __fold_acc_3))))) __k_fi_13); (let rules := __k_lv_22; (do let __k_el_36 ← (do let __k_a_35 ← (do let __k_a_29 ← (do let __k_a_28 ← (do let __k_a_27 ← (do let __k_a_26 ← (do let __k_a_25 ← (do let __k_a_24 ← (do let __k_b_23 ← (KayoBody.lift (__kayo_fn_lv2_generic_params g)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "abi " n) " ") __k_b_23)); pure (KayoConcat.kConcat __k_a_24 " [")); pure (KayoConcat.kConcat __k_a_25 (__kayo_fn_join_space fns))); pure (KayoConcat.kConcat __k_a_26 "] [")); pure (KayoConcat.kConcat __k_a_27 (__kayo_fn_join_space rules))); pure (KayoConcat.kConcat __k_a_28 "] [")); let __k_b_34 ← (do let __k_arg_33 ← (do let __k_fl_30 ← (pure (__kayo_fn_lv2_abi_laws its)); let __k_fi_31 ← (pure ([] : List String)); __k_fl_30.foldlM (fun __fold_acc_6 __fold_el_7 => (let l := __fold_el_7; (pure (__fold_acc_6 ++ [(__kayo_fn_lv2_law l)])))) __k_fi_31); pure (__kayo_fn_join_space __k_arg_33)); pure (KayoConcat.kConcat __k_a_29 __k_b_34)); pure (KayoConcat.kConcat __k_a_35 "]")); pure [__k_el_36]))))) | (KTopItem.LawGroup n v ls) => (do let __k_el_43 ← (do let __k_a_42 ← (do let __k_b_41 ← (do let __k_arg_40 ← (do let __k_fl_37 ← (pure ls); let __k_fi_38 ← (pure ([] : List String)); __k_fl_37.foldlM (fun __fold_acc_8 __fold_el_9 => (let l := __fold_el_9; (pure (__fold_acc_8 ++ [(__kayo_fn_lv2_law l)])))) __k_fi_38); pure (__kayo_fn_join_space __k_arg_40)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "law_group " n) " ") v) " [") __k_b_41)); pure (KayoConcat.kConcat __k_a_42 "]")); pure [__k_el_43]) | (KTopItem.UseLawGroup path v) => (do let __k_lv_44 ← (pure (__kayo_fn_lv2_module_path path)); (let __k_p1_51 := (__k_lv_44).1; let __k_p2_52 := (__k_lv_44).2; (let module := __k_p1_51; (let n := __k_p2_52; (do let __k_el_50 ← (do let __k_a_49 ← (do let __k_a_48 ← (do let __k_a_47 ← (do let __k_a_46 ← (do let __k_b_45 ← (if (module == "") then (pure "_") else (pure module)); pure (KayoConcat.kConcat "use_law_group " __k_b_45)); pure (KayoConcat.kConcat __k_a_46 " ")); pure (KayoConcat.kConcat __k_a_47 n)); pure (KayoConcat.kConcat __k_a_48 " ")); pure (KayoConcat.kConcat __k_a_49 v)); pure [__k_el_50]))))) | (KTopItem.Relation attrs n ps) => (do let __k_el_57 ← (do let __k_a_55 ← (do let __k_a_54 ← (do let __k_b_53 ← (if (__kayo_fn_lv2_has_flag attrs "proof_only") then (pure "true") else (pure "false")); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "relation " n) " ") __k_b_53)); pure (KayoConcat.kConcat __k_a_54 " ")); let __k_b_56 ← (KayoBody.lift (__kayo_fn_lv2_params ps)); pure (KayoConcat.kConcat __k_a_55 __k_b_56)); pure [__k_el_57]) | (KTopItem.Refinement n g imp spec fs u) => (do let __k_lv_58 ← (KayoLift.kLift (__kayo_fn_lv2_refine_fields fs)); (let __k_p1_76 := (__k_lv_58).1; let __k_p2_77 := (__k_lv_58).2; (let map := __k_p1_76; (let __k_p1_78 := (__k_p2_77).1; let __k_p2_79 := (__k_p2_77).2; (let observes := __k_p1_78; (let __k_p1_80 := (__k_p2_79).1; let __k_p2_81 := (__k_p2_79).2; (let undefs := __k_p1_80; (let crash := __k_p2_81; (do let __k_el_75 ← (do let __k_a_74 ← (do let __k_a_73 ← (do let __k_a_72 ← (do let __k_a_71 ← (do let __k_a_70 ← (do let __k_a_69 ← (do let __k_a_68 ← (do let __k_a_67 ← (do let __k_a_66 ← (do let __k_a_64 ← (do let __k_a_63 ← (do let __k_a_61 ← (do let __k_a_60 ← (do let __k_b_59 ← (KayoBody.lift (__kayo_fn_lv2_generic_params g)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "refinement " n) " ") __k_b_59)); pure (KayoConcat.kConcat __k_a_60 " ")); let __k_b_62 ← (KayoBody.lift (__kayo_fn_lv2_ty imp)); pure (KayoConcat.kConcat __k_a_61 __k_b_62)); pure (KayoConcat.kConcat __k_a_63 " ")); let __k_b_65 ← (KayoBody.lift (__kayo_fn_lv2_ty spec)); pure (KayoConcat.kConcat __k_a_64 __k_b_65)); pure (KayoConcat.kConcat __k_a_66 " ")); pure (KayoConcat.kConcat __k_a_67 map)); pure (KayoConcat.kConcat __k_a_68 " ")); pure (KayoConcat.kConcat __k_a_69 (__kayo_fn_lv2_names observes))); pure (KayoConcat.kConcat __k_a_70 " ")); pure (KayoConcat.kConcat __k_a_71 (__kayo_fn_lv2_names undefs))); pure (KayoConcat.kConcat __k_a_72 " ")); pure (KayoConcat.kConcat __k_a_73 (__kayo_fn_lv2_crash crash))); pure (KayoConcat.kConcat __k_a_74 (__kayo_fn_lv2_using u))); pure [__k_el_75]))))))))) | (KTopItem.Fn (KFnDecl.TransparentFn _ n _ _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ n _ _ _ _ _)) => (pure [(KayoConcat.kConcat "transparent " n)]) | (KTopItem.Law (KLawDecl.LawUsing n b u)) => (pure [(__kayo_fn_lv2_law (KLawDecl.LawUsing n b u))]) | (KTopItem.Law (KLawDecl.Premise n b u)) => (pure [(__kayo_fn_lv2_law (KLawDecl.Premise n b u))]) | (KTopItem.Machine (KMachineDecl.Typed _ n sig _ _ _)) => (do let __k_lv_82 ← (match sig with | (KMachineSig.Generic ps) => (pure ((KGenericParams.Some ps), ([] : List KType))) | (KMachineSig.GenericAbi ps xs) => (pure ((KGenericParams.Some ps), xs)) | (KMachineSig.Abi xs) => (pure (KGenericParams.None, xs))); (let __k_p1_95 := (__k_lv_82).1; let __k_p2_96 := (__k_lv_82).2; (let g := __k_p1_95; (let abis := __k_p2_96; (do let __k_lv_90 ← (match abis with | [] => (pure "_") | [a] => (KayoBody.lift (__kayo_fn_lv2_ty a)) | _ => (do let __k_a_89 ← (do let __k_b_88 ← (do let __k_arg_87 ← (do let __k_fl_83 ← (pure abis); let __k_fi_84 ← (pure ([] : List String)); __k_fl_83.foldlM (fun __fold_acc_10 __fold_el_11 => (let a := __fold_el_11; (do let __k_e_86 ← (KayoBody.lift (__kayo_fn_lv2_ty a)); pure (__fold_acc_10 ++ [__k_e_86])))) __k_fi_84); pure (__kayo_fn_join_space __k_arg_87)); pure (KayoConcat.kConcat "[" __k_b_88)); pure (KayoConcat.kConcat __k_a_89 "]"))); (let abi_str := __k_lv_90; (do let __k_el_94 ← (do let __k_a_93 ← (do let __k_a_92 ← (do let __k_b_91 ← (KayoBody.lift (__kayo_fn_lv2_generic_params g)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "machine_header " n) " ") __k_b_91)); pure (KayoConcat.kConcat __k_a_92 " ")); pure (KayoConcat.kConcat __k_a_93 abi_str)); pure [__k_el_94]))))))) | _ => (pure ([] : List String)))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_lower_program_to_v2_dump (checked : KChecked) : Outcome (Except String String) :=
  ((do let __k_lv_0 ← (pure (checked).prog); (match __k_lv_0 with | KProgram.Program __k_cv_7 __k_cv_8 => (let items := __k_cv_7; (do let __k_arg_6 ← (do let __k_arg_5 ← (do let __k_b_4 ← (do let __k_fl_1 ← (pure items); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun acc item => (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_lower_v2_item item)); pure (acc ++ __k_b_3))) __k_fi_2); pure (KayoConcat.kConcat ["core1-v2"] __k_b_4)); pure (__kayo_fn_join_space __k_arg_5)); pure (Except.ok __k_arg_6))))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_lower_kayo_to_v2_dump (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((let __k_scrut_0 := (__kayo_fn_KayoLang_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some prog) => (do let __k_arg_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_program_typed prog)); KayoBody.err __k_tr_1); KayoBody.lift (__kayo_fn_lower_program_to_v2_dump __k_arg_2)))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_fn_crash_dump (body : String) : Outcome (Except String String) :=
  ((KayoBody.lift (__kayo_fn_lower_kayo_to_v2_dump (KayoConcat.kConcat (KayoConcat.kConcat "machine Disk { tapes { n: U8 } rule lose(k: U8) { n: _ => k } rule cuts() -> List<U8> { n: a } where { [a] } rule sync() { n: a => a } } machine Wal { tapes { disk: Disk } states { Scan } } machine Kv { tapes { v: U8 } } refinement R : Wal => Kv { " body) " }"))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_fn_data_ty (n : String) (args : (List CoreTy)) (ctx : LowerCtx) : CoreTy :=
  Id.run ((do let __k_lv_0 ← (if (KayoMap.contains ((ctx).env).struct_fields n) then (pure "Struct") else (if (KayoMap.contains ((ctx).env).variants n) then (pure "Enum") else (pure "Param"))); (let head := __k_lv_0; (pure (CoreTy.App head (KayoConcat.kConcat [(CoreTy.Atom n)] args))))) : Id CoreTy)
def __kayo_fn_expecting (ctx : LowerCtx) (t : (Option KType)) : LowerCtx :=
  Id.run ((pure ({ ctx with expected := t } : LowerCtx)) : Id LowerCtx)
def __kayo_fn_expecting_ty (ctx : LowerCtx) (t : KType) : LowerCtx :=
  (__kayo_fn_expecting ctx (Option.some t))
@[expose] section
inductive kayo_expr_tyIn where
  | call_expr_ty (t : (Option KType)) (ctx : LowerCtx)
inductive kayo_expr_tyOut where
  | ret_expr_ty : CoreTy → kayo_expr_tyOut
abbrev __kayo_req_expr_ty {ε : Type} (t : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_expr_tyIn kayo_expr_tyOut ε CoreTy :=
  KayoBody.bind (KayoBody.request (.call_expr_ty t ctx)) fun
    | .ret_expr_ty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_expr_ty (t : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_expr_tyIn kayo_expr_tyOut Empty CoreTy :=
  (match t with | Option.none => (pure (CoreTy.Atom "Unknown")) | (Option.some ty) => (let __k_scrut_0 := (__kayo_fn_scalar_atom ty); (match __k_scrut_0 with | (Option.some a) => (pure (CoreTy.Atom a)) | Option.none => (match ty with | (KType.NatLit _) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (KayoBody.lift (__kayo_fn_nat_ty ty)) | (KType.Named n) => (if (KayoMap.contains ((ctx).env).nat_bounds n) then (KayoBody.lift (__kayo_fn_nat_ty ty)) else (pure (__kayo_fn_data_ty n ([] : List CoreTy) ctx))) | (KType.Generic n args) => (if (__kayo_fn_is_container n) then (do let __k_ca_5 ← (do let __k_fl_1 ← (pure (__kayo_fn_type_list_vec args)); let __k_fi_2 ← (pure ([] : List CoreTy)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_e_4 ← ((__kayo_req_expr_ty (Option.some a) ctx)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_2); pure (CoreTy.App n __k_ca_5)) else (do let __k_arg_10 ← (do let __k_fl_6 ← (pure (__kayo_fn_type_list_vec args)); let __k_fi_7 ← (pure ([] : List CoreTy)); __k_fl_6.foldlM (fun __fold_acc_2 __fold_el_3 => (let a := __fold_el_3; (do let __k_e_9 ← ((__kayo_req_expr_ty (Option.some a) ctx)); pure (__fold_acc_2 ++ [__k_e_9])))) __k_fi_7); pure (__kayo_fn_data_ty n __k_arg_10 ctx))) | (KType.Tuple first rest) => (do let __k_arg_15 ← (do let __k_fl_11 ← (pure (KayoConcat.kConcat [first] (__kayo_fn_type_list_vec rest))); let __k_fi_12 ← (pure ([] : List CoreTy)); __k_fl_11.foldlM (fun __fold_acc_4 __fold_el_5 => (let x := __fold_el_5; (do let __k_e_14 ← ((__kayo_req_expr_ty (Option.some x) ctx)); pure (__fold_acc_4 ++ [__k_e_14])))) __k_fi_12); KayoBody.lift (__kayo_fn_pair_ty __k_arg_15)) | (KType.MachineStates m _) => ((__kayo_req_expr_ty (Option.some m) ctx)) | _ => (pure (CoreTy.Atom "Unknown"))))))
def kayo_expr_ty_body : kayo_expr_tyIn → KayoBody kayo_expr_tyIn kayo_expr_tyOut Empty kayo_expr_tyOut
  | .call_expr_ty t ctx => do let v ← __kayo_body_expr_ty t ctx; pure (.ret_expr_ty v)
def kayo_expr_ty_step (r : kayo_expr_tyIn → Outcome kayo_expr_tyOut) (s : kayo_expr_tyIn) := (kayo_expr_ty_body s).run r
theorem kayo_expr_ty_fuel_mono : FuelMono (runFuel kayo_expr_ty_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_expr_ty_body)
def __kayo_fn_expr_ty_fuel (fuel : Nat) (t : (Option KType)) (ctx : LowerCtx) : Outcome CoreTy := do
  match ← runFuel kayo_expr_ty_step fuel (.call_expr_ty t ctx) with
  | .ret_expr_ty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_expr_ty := @__kayo_fn_expr_ty_fuel
def __kayo_fn_expr_ty (t : (Option KType)) (ctx : LowerCtx) : Outcome CoreTy := __kayo_fn_expr_ty_fuel defaultFuel t ctx
end
@[expose] section
inductive kayo_field_decl_sigsIn where
  | call_field_decl_sigs (fs : (List KFieldDecl)) (nats : (KayoMap String Int))
inductive kayo_field_decl_sigsOut where
  | ret_field_decl_sigs : (List FieldTy) → kayo_field_decl_sigsOut
abbrev __kayo_req_field_decl_sigs {ε : Type} (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) : KayoBody kayo_field_decl_sigsIn kayo_field_decl_sigsOut ε (List FieldTy) :=
  KayoBody.bind (KayoBody.request (.call_field_decl_sigs fs nats)) fun
    | .ret_field_decl_sigs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_field_decl_sigs (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) : KayoBody kayo_field_decl_sigsIn kayo_field_decl_sigsOut Empty (List FieldTy) :=
  (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List FieldTy)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let fd := __fold_el_1; (do let __k_e_7 ← (do let __k_lv_3 ← (pure fd); (match __k_lv_3 with | KFieldDecl.Field __k_cv_5 __k_cv_6 => (let fnm := __k_cv_5; (let fty := __k_cv_6; (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_sig_ty fty nats)); pure (FieldTy.Field fnm __k_ca_4)))))); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_1)
def kayo_field_decl_sigs_body : kayo_field_decl_sigsIn → KayoBody kayo_field_decl_sigsIn kayo_field_decl_sigsOut Empty kayo_field_decl_sigsOut
  | .call_field_decl_sigs fs nats => do let v ← __kayo_body_field_decl_sigs fs nats; pure (.ret_field_decl_sigs v)
def kayo_field_decl_sigs_step (r : kayo_field_decl_sigsIn → Outcome kayo_field_decl_sigsOut) (s : kayo_field_decl_sigsIn) := (kayo_field_decl_sigs_body s).run r
theorem kayo_field_decl_sigs_fuel_mono : FuelMono (runFuel kayo_field_decl_sigs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_field_decl_sigs_body)
def __kayo_fn_field_decl_sigs_fuel (fuel : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) : Outcome (List FieldTy) := do
  match ← runFuel kayo_field_decl_sigs_step fuel (.call_field_decl_sigs fs nats) with
  | .ret_field_decl_sigs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_field_decl_sigs := @__kayo_fn_field_decl_sigs_fuel
def __kayo_fn_field_decl_sigs (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) : Outcome (List FieldTy) := __kayo_fn_field_decl_sigs_fuel defaultFuel fs nats
end
def __kayo_fn_typed (ty : String) (node : Node) : CoreExpr :=
  (CoreExpr.Typed (CoreTy.Atom ty) node)
def __kayo_fn_field_node (name : String) (x : CoreExpr) : CoreExpr :=
  Id.run ((pure (__kayo_fn_typed "Unknown" (Node.Field (KayoConcat.kConcat (KayoConcat.kConcat "\"" name) "\"") x))) : Id CoreExpr)
def __kayo_fn_find_decreases (attrs : (List KAttr)) : KayoRes (Option KExpr) :=
  (match attrs with | [] => (pure Option.none) | ((KAttr.Decreases e) :: _) => (pure (Option.some e)) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_find_decreases rest)))
def __kayo_fn_float_builtin (w : String) (op : String) : (Option BuiltinOp) :=
  (match op with | "from_bits" => (Option.some (BuiltinOp.FloatFromBits w)) | "to_bits" => (Option.some (BuiltinOp.FloatToBits w)) | "is_nan" => (Option.some (BuiltinOp.FloatIsNaN w)) | "is_infinite" => (Option.some (BuiltinOp.FloatIsInfinite w)) | "neg" => (Option.some (BuiltinOp.FloatNeg w)) | "abs" => (Option.some (BuiltinOp.FloatAbs w)) | "sqrt" => (Option.some (BuiltinOp.FloatSqrt w)) | "add" => (Option.some (BuiltinOp.FloatAdd w)) | "sub" => (Option.some (BuiltinOp.FloatSub w)) | "mul" => (Option.some (BuiltinOp.FloatMul w)) | "div" => (Option.some (BuiltinOp.FloatDiv w)) | "rem" => (Option.some (BuiltinOp.FloatRem w)) | "ieee_eq" => (Option.some (BuiltinOp.FloatIeeeEq w)) | "ieee_lt" => (Option.some (BuiltinOp.FloatIeeeLt w)) | "ieee_le" => (Option.some (BuiltinOp.FloatIeeeLe w)) | "ieee_gt" => (Option.some (BuiltinOp.FloatIeeeGt w)) | "ieee_ge" => (Option.some (BuiltinOp.FloatIeeeGe w)) | "to_f64" => (if (w == "F32") then (Option.some (BuiltinOp.FloatCast "F32" "F64")) else Option.none) | "to_f32" => (if (w == "F64") then (Option.some (BuiltinOp.FloatCast "F64" "F32")) else Option.none) | _ => Option.none)
def __kayo_fn_float_is_f32 (s : String) (hint : (Option KType)) : Bool :=
  Id.run ((if (kayoStrEndsWith s "f32") then (pure true) else (if (kayoStrEndsWith s "f64") then (pure false) else (pure (hint == (Option.some KType.F32))))) : Id Bool)
def __kayo_fn_float_parts (s : String) (hint : (Option KType)) : Outcome (String × Int) :=
  ((let is32 := (__kayo_fn_float_is_f32 s hint); (do let __k_t1_1 ← (if is32 then (pure "F32") else (pure "F64")); let __k_t2_2 ← (KayoBody.lift (__kayo_fn_parse_float_lit_bits s is32)); pure (__k_t1_1, __k_t2_2))) : KayoBody Unit Unit Empty (String × Int)).run (fun _ => .timeout)
def __kayo_fn_float_node (s : String) (hint : (Option KType)) : Outcome CoreExpr :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_float_parts s hint)); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let w := __k_p1_1; (let bits := __k_p2_2; (pure (__kayo_fn_typed w (Node.Float w bits))))))) : KayoBody Unit Unit Empty CoreExpr).run (fun _ => .timeout)
def __kayo_fn_has_guard (arms : (List KMatchArm)) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure arms); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc arm => (match arm with | (KMatchArm.Arm _ (Option.some _) _) => (pure true) | (KMatchArm.Arm _ Option.none _) => (pure acc))) __k_fi_1)
def __kayo_fn_has_spread (items : (List KListElem)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc el => (match el with | (KListElem.Spread _) => (pure true) | (KListElem.Expr _) => (pure acc))) __k_fi_1) : Id Bool)
def __kayo_fn_head_ty (ts : (List KType)) : KayoRes (Option KType) :=
  (match ts with | (t :: _) => (pure (Option.some t)) | [] => (pure Option.none))
def __kayo_fn_int_builtin (w : String) (op : String) : (Option BuiltinOp) :=
  (match op with | "wrapping_add" => (Option.some (BuiltinOp.IntWrappingAdd w)) | "wrapping_sub" => (Option.some (BuiltinOp.IntWrappingSub w)) | "wrapping_mul" => (Option.some (BuiltinOp.IntWrappingMul w)) | "checked_add" => (Option.some (BuiltinOp.IntCheckedAdd w)) | "checked_sub" => (Option.some (BuiltinOp.IntCheckedSub w)) | "checked_mul" => (Option.some (BuiltinOp.IntCheckedMul w)) | "checked_div" => (Option.some (BuiltinOp.IntCheckedDiv w)) | "checked_rem" => (Option.some (BuiltinOp.IntCheckedRem w)) | "trunc_div" => (Option.some (BuiltinOp.IntTruncDiv w)) | "trunc_rem" => (Option.some (BuiltinOp.IntTruncRem w)) | "saturating_add" => (Option.some (BuiltinOp.IntSaturatingAdd w)) | "saturating_sub" => (Option.some (BuiltinOp.IntSaturatingSub w)) | "saturating_mul" => (Option.some (BuiltinOp.IntSaturatingMul w)) | "to_str" => (Option.some (BuiltinOp.IntToStr w)) | "clz" => (Option.some (BuiltinOp.IntClz w)) | "ctz" => (Option.some (BuiltinOp.IntCtz w)) | "popcnt" => (Option.some (BuiltinOp.IntPopcnt w)) | "rotl" => (Option.some (BuiltinOp.IntRotl w)) | "rotr" => (Option.some (BuiltinOp.IntRotr w)) | "lt_s" => (Option.some (BuiltinOp.IntLtS w)) | "le_s" => (Option.some (BuiltinOp.IntLeS w)) | "gt_s" => (Option.some (BuiltinOp.IntGtS w)) | "ge_s" => (Option.some (BuiltinOp.IntGeS w)) | "div_s" => (Option.some (BuiltinOp.IntDivS w)) | "rem_s" => (Option.some (BuiltinOp.IntRemS w)) | "checked_div_s" => (Option.some (BuiltinOp.IntCheckedDivS w)) | "checked_rem_s" => (Option.some (BuiltinOp.IntCheckedRemS w)) | "shr_s_masked" => (Option.some (BuiltinOp.IntShrSMasked w)) | "shr_s_sat" => (Option.some (BuiltinOp.IntShrSSat w)) | "sext" => (Option.some (BuiltinOp.IntSext w)) | "to_u8" => (Option.some (BuiltinOp.IntCast w "U8")) | "to_u16" => (Option.some (BuiltinOp.IntCast w "U16")) | "to_u32" => (Option.some (BuiltinOp.IntCast w "U32")) | "to_u64" => (Option.some (BuiltinOp.IntCast w "U64")) | "to_i64" => (Option.some (BuiltinOp.IntCast w "I64")) | "to_u256" => (Option.some (BuiltinOp.IntCast w "U256")) | "to_int" => (Option.some (BuiltinOp.IntCast w "Int")) | _ => Option.none)
def __kayo_fn_literal_ty (expected : (Option KType)) : KType :=
  Id.run ((match expected with | (Option.some t) => (do let __k_if_0 ← (if (__kayo_fn_is_fixed t) then pure true else (pure (t == KType.Int))); if __k_if_0 then (pure t) else (pure KType.Int)) | Option.none => (pure KType.Int)) : Id KType)
def __kayo_fn_needed_m13lower_to_core {T : Type} [BEq T] [KayoCanon T] [KayoKeyOrd T] [KayoCmp T] (x : (Option T)) (code : String) : (Except String T) :=
  (match x with | (Option.some v) => (Except.ok v) | Option.none => (Except.error code))
def __kayo_fn_pat_binder (name : String) (ps : PatScope) : (Bool × (Int × PatScope)) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get (ps).binders name); (match __k_scrut_0 with | (Option.some id) => (pure (true, (id, ps))) | Option.none => (do let __k_lv_2 ← (let __k_scrut_1 := (KayoMap.get (ps).seed name); (match __k_scrut_1 with | (Option.some sid) => (pure (sid, (ps).outer)) | Option.none => (pure (((ps).outer).next_id, ({ (ps).outer with next_id := ((((ps).outer).next_id : Int) + (1 : Int)) } : LowerCtx))))); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let id := __k_p1_3; (let outer := __k_p2_4; (pure (false, (id, ({ ps with outer := outer, binders := (KayoMap.insert (ps).binders name id) } : PatScope)))))))))) : Id (Bool × (Int × PatScope)))
def __kayo_checked_pat_binder (name : String) (ps : PatScope) : KayoRes (Bool × (Int × PatScope)) :=
  (let __k_scrut_0 := (KayoMap.get (ps).binders name); (match __k_scrut_0 with | (Option.some id) => (pure (true, (id, ps))) | Option.none => (do let __k_lv_4 ← (let __k_scrut_1 := (KayoMap.get (ps).seed name); (match __k_scrut_1 with | (Option.some sid) => (pure (sid, (ps).outer)) | Option.none => (do let __k_t2_3 ← (do let __k_sf_2 ← (KayoLift.kLift (KayoInt.kAdd ((ps).outer).next_id (1 : Int))); pure ({ (ps).outer with next_id := __k_sf_2 } : LowerCtx)); pure (((ps).outer).next_id, __k_t2_3)))); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let id := __k_p1_5; (let outer := __k_p2_6; (pure (false, (id, ({ ps with outer := outer, binders := (KayoMap.insert (ps).binders name id) } : PatScope))))))))))
def __kayo_fn_lower_bit_parts (bfs : (List KBitField)) (ps : PatScope) (acc : (List BitPart)) : Outcome (Except String ((List BitPart) × PatScope)) :=
  ((match bfs with | [] => (pure (Except.ok (acc, ps))) | ((KBitField.Lit n w) :: rest) => (KayoBody.lift (__kayo_fn_lower_bit_parts rest ps (acc ++ [(BitPart.Lit n w)]))) | ((KBitField.HexLit h w) :: rest) => (do let __k_arg_2 ← (do let __k_e_1 ← (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_hex_integer h)); pure (BitPart.Lit __k_ca_0 w)); pure (acc ++ [__k_e_1])); KayoBody.lift (__kayo_fn_lower_bit_parts rest ps __k_arg_2)) | ((KBitField.Var name w) :: rest) => (do let __k_lv_3 ← (KayoLift.kLift (__kayo_checked_pat_binder name ps)); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let seen := __k_p1_4; (let __k_p1_6 := (__k_p2_5).1; let __k_p2_7 := (__k_p2_5).2; (let id := __k_p1_6; (let ps1 := __k_p2_7; (if seen then (pure (Except.error "unsupported:repeated-bits-binder")) else (KayoBody.lift (__kayo_fn_lower_bit_parts rest ps1 (acc ++ [(BitPart.Take (VarId.Id id) w)]))))))))))) : KayoBody Unit Unit Empty (Except String ((List BitPart) × PatScope))).run (fun _ => .timeout)
def __kayo_fn_tail_tys (ts : (List KType)) : KayoRes (List KType) :=
  (match ts with | (_ :: rest) => (pure rest) | [] => (pure ([] : List KType)))
def __kayo_fn_wrap_pat (tag : String) (p : CorePat) : CorePat :=
  (match tag with | "some" => (CorePat.Some p) | "ok" => (CorePat.Ok p) | _ => (CorePat.Err p))
def __kayo_fn_struct_fields (t : (Option KType)) (env : CheckEnv) : KayoRes (List KFieldDecl) :=
  (match t with | (Option.some x) => (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_record_fields (env).typing x)); (match __k_scrut_0 with | (Option.some ds) => (pure ds) | Option.none => (pure ([] : List KFieldDecl)))) | Option.none => (pure ([] : List KFieldDecl)))
def __kayo_fn_tuple_parts (t : (Option KType)) : (List KType) :=
  Id.run ((match t with | (Option.some (KType.Tuple first rest)) => (pure (KayoConcat.kConcat [first] (__kayo_fn_type_list_vec rest))) | _ => (pure ([] : List KType))) : Id (List KType))
def __kayo_fn_type_arg (t : (Option KType)) (i : UInt64) : KayoRes (Option KType) :=
  kayoFinishOpt ((do let __k_l_3 ← (do let __k_fb_2 ← (do let __k_arg_1 ← (do let __k_tr_0 ← (pure t); kayoUnwrapOpt __k_tr_0); pure (__kayo_fn_ty_head __k_arg_1)); pure (__k_fb_2).snd); pure (kayoListGet __k_l_3 i)) : KayoOpt (Option KType))
def __kayo_fn_variant_payload (t : (Option KType)) (n : String) (tag : String) (env : CheckEnv) : KayoRes (Option Payload) :=
  kayoFinishOpt ((do let __k_arg_1 ← (do let __k_tr_0 ← (pure t); kayoUnwrapOpt __k_tr_0); KayoLift.kLift (__kayo_fn_payload_at (env).typing __k_arg_1 n tag)) : KayoOpt (Option Payload))
def __kayo_fn_variant_fields (t : (Option KType)) (n : String) (tag : String) (env : CheckEnv) : KayoRes (List KFieldDecl) :=
  (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_variant_payload t n tag env)); (match __k_scrut_0 with | (Option.some (Payload.Record ds)) => (pure ds) | _ => (pure ([] : List KFieldDecl))))
def __kayo_fn_variant_types_m13lower_to_core (t : (Option KType)) (n : String) (tag : String) (env : CheckEnv) : KayoRes (List KType) :=
  (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_variant_payload t n tag env)); (match __k_scrut_0 with | (Option.some (Payload.Tuple ts)) => (pure ts) | _ => (pure ([] : List KType))))
@[expose] section
inductive kayo_lower_field_pat_seqIn where
  | call_lower_field_pat_seq (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat))
  | call_lower_field_pats (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope)
  | call_lower_pat_in (p : KPat) (hint : (Option KType)) (ps : PatScope)
  | call_lower_pat_list (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope)
  | call_lower_pat_seq (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat))
  | call_lower_pat_tuple (items : (List KPat)) (tys : (List KType)) (ps : PatScope)
  | call_lower_pat_wrap (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope)
inductive kayo_lower_field_pat_seqOut where
  | ret_lower_field_pat_seq : (Except String ((List FieldPat) × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_field_pats : (Except String ((List FieldPat) × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_pat_in : (Except String (CorePat × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_pat_list : (Except String (CorePat × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_pat_seq : (Except String ((List CorePat) × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_pat_tuple : (Except String (CorePat × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_pat_wrap : (Except String (CorePat × PatScope)) → kayo_lower_field_pat_seqOut
abbrev __kayo_req_lower_field_pat_seq {ε : Type} (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String ((List FieldPat) × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_field_pat_seq fs decls ps acc)) fun
    | .ret_lower_field_pat_seq v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_field_pats {ε : Type} (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String ((List FieldPat) × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_field_pats fps decls ps)) fun
    | .ret_lower_field_pats v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_pat_in {ε : Type} (p : KPat) (hint : (Option KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String (CorePat × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pat_in p hint ps)) fun
    | .ret_lower_pat_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_pat_list {ε : Type} (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String (CorePat × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pat_list elems elem whole ps)) fun
    | .ret_lower_pat_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_pat_seq {ε : Type} (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String ((List CorePat) × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pat_seq items tys ps acc)) fun
    | .ret_lower_pat_seq v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_pat_tuple {ε : Type} (items : (List KPat)) (tys : (List KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String (CorePat × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pat_tuple items tys ps)) fun
    | .ret_lower_pat_tuple v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_pat_wrap {ε : Type} (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String (CorePat × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pat_wrap tag items inner ps)) fun
    | .ret_lower_pat_wrap v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_field_pat_seq (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String ((List FieldPat) × PatScope)) :=
  KayoBody.finish ((match fs with | [] => (pure (Except.ok (acc, ps))) | ((KFieldPat.Shorthand f) :: rest) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_find_field decls f)); (__kayo_req_lower_pat_in (KPat.Var f) __k_arg_1 ps)); KayoBody.err __k_tr_0); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let s := __k_p1_3; (let ps1 := __k_p2_4; ((__kayo_req_lower_field_pat_seq rest decls ps1 (acc ++ [(FieldPat.Field f s)]))))))) | ((KFieldPat.Field f x) :: rest) => (do let __k_lv_7 ← (do let __k_tr_5 ← (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_find_field decls f)); (__kayo_req_lower_pat_in x __k_arg_6 ps)); KayoBody.err __k_tr_5); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let s := __k_p1_8; (let ps1 := __k_p2_9; ((__kayo_req_lower_field_pat_seq rest decls ps1 (acc ++ [(FieldPat.Field f s)])))))))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String ((List FieldPat) × PatScope))) Except.error
def __kayo_body_lower_field_pats (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String ((List FieldPat) × PatScope)) :=
  KayoBody.finish ((do let __k_lv_0 ← (pure (__kayo_fn_field_pat_list_unpack fps)); (let __k_p1_7 := (__k_lv_0).1; let __k_p2_8 := (__k_lv_0).2; (let fields := __k_p1_7; (let rest := __k_p2_8; (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_lower_field_pat_seq fields decls ps ([] : List FieldPat))); KayoBody.err __k_tr_1); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let parts := __k_p1_5; (let ps1 := __k_p2_6; (do let __k_arg_4 ← (do let __k_t1_3 ← (if rest then (pure (parts ++ [FieldPat.Rest])) else (pure parts)); pure (__k_t1_3, ps1)); pure (Except.ok __k_arg_4)))))))))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String ((List FieldPat) × PatScope))) Except.error
def __kayo_body_lower_pat_in (p : KPat) (hint : (Option KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String (CorePat × PatScope)) :=
  KayoBody.finish ((match p with | (KPat.Wild ) | (KPat.Unit ) => (pure (Except.ok (CorePat.Wild, ps))) | (KPat.Var name) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_pat_binder name ps)); (let __k_p1_3 := (__k_lv_0).1; let __k_p2_4 := (__k_lv_0).2; (let seen := __k_p1_3; (let __k_p1_5 := (__k_p2_4).1; let __k_p2_6 := (__k_p2_4).2; (let id := __k_p1_5; (let ps1 := __k_p2_6; (do let __k_arg_2 ← (do let __k_t1_1 ← (if seen then (pure (CorePat.EqVar (VarId.Id id))) else (pure (CorePat.Bind (VarId.Id id)))); pure (__k_t1_1, ps1)); pure (Except.ok __k_arg_2)))))))) | (KPat.IntLit n) | (KPat.DecLit n) => (do let __k_arg_9 ← (do let __k_t1_8 ← (do let __k_ca_7 ← (KayoLift.kLift (__kayo_checked_lower_signed n)); pure (CorePat.Num __k_ca_7)); pure (__k_t1_8, ps)); pure (Except.ok __k_arg_9)) | (KPat.HexLit h) => (do let __k_arg_13 ← (do let __k_t1_12 ← (do let __k_ca_11 ← (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_hex_integer h)); KayoLift.kLift (__kayo_checked_lower_signed __k_arg_10)); pure (CorePat.Num __k_ca_11)); pure (__k_t1_12, ps)); pure (Except.ok __k_arg_13)) | (KPat.FloatLit s) => (do let __k_lv_14 ← (KayoBody.lift (__kayo_fn_float_parts s hint)); (let __k_p1_15 := (__k_lv_14).1; let __k_p2_16 := (__k_lv_14).2; (let w := __k_p1_15; (let bits := __k_p2_16; (pure (Except.ok ((CorePat.Float w bits), ps))))))) | (KPat.NegDecLit _) | (KPat.NegHexLit _) | (KPat.NegFloatLit _) => (do let __k_arg_17 ← (KayoBody.lift (__kayo_fn_signed_pat p)); (__kayo_req_lower_pat_in __k_arg_17 hint ps)) | (KPat.BoolTrue ) => (pure (Except.ok (CorePat.True, ps))) | (KPat.BoolFalse ) => (pure (Except.ok (CorePat.False, ps))) | (KPat.StrLit s) => (pure (Except.ok ((CorePat.Text s), ps))) | (KPat.Tuple first rest) => ((__kayo_req_lower_pat_tuple (KayoConcat.kConcat [first] (__kayo_fn_pat_list_vec rest)) (__kayo_fn_tuple_parts hint) ps)) | (KPat.List elems) => (do let __k_arg_18 ← (KayoLift.kLift (__kayo_fn_type_arg hint (0 : UInt64))); (__kayo_req_lower_pat_list (__kayo_fn_list_pat_elem_list_vec elems) __k_arg_18 hint ps)) | (KPat.CtorUnit en vn) => (do let __k_if_19 ← (if (en == "Option") then (pure (vn == "None")) else pure false); if __k_if_19 then (pure (Except.ok (CorePat.None, ps))) else (pure (Except.ok ((CorePat.Ctor en vn ([] : List CorePat)), ps)))) | (KPat.CtorTuple en vn items_l) => (let items := (__kayo_fn_pat_list_vec items_l); (do let __k_if_21 ← (if (en == "Option") then (pure (vn == "Some")) else pure false); if __k_if_21 then (do let __k_arg_22 ← (KayoLift.kLift (__kayo_fn_type_arg hint (0 : UInt64))); (__kayo_req_lower_pat_wrap "some" items __k_arg_22 ps)) else (do let __k_if_23 ← (if (en == "Result") then (pure (vn == "Ok")) else pure false); if __k_if_23 then (do let __k_arg_24 ← (KayoLift.kLift (__kayo_fn_type_arg hint (0 : UInt64))); (__kayo_req_lower_pat_wrap "ok" items __k_arg_24 ps)) else (do let __k_if_25 ← (if (en == "Result") then (pure (vn == "Err")) else pure false); if __k_if_25 then (do let __k_arg_26 ← (KayoLift.kLift (__kayo_fn_type_arg hint (1 : UInt64))); (__kayo_req_lower_pat_wrap "err" items __k_arg_26 ps)) else (do let __k_lv_29 ← (do let __k_tr_27 ← (do let __k_arg_28 ← (KayoLift.kLift (__kayo_fn_variant_types_m13lower_to_core hint en vn ((ps).outer).env)); (__kayo_req_lower_pat_seq items __k_arg_28 ps ([] : List CorePat))); KayoBody.err __k_tr_27); (let __k_p1_30 := (__k_lv_29).1; let __k_p2_31 := (__k_lv_29).2; (let parts := __k_p1_30; (let ps1 := __k_p2_31; (pure (Except.ok ((CorePat.Ctor en vn parts), ps1))))))))))) | (KPat.CtorStruct en vn fps) => (do let __k_lv_34 ← (do let __k_tr_32 ← (do let __k_arg_33 ← (KayoLift.kLift (__kayo_fn_variant_fields hint en vn ((ps).outer).env)); (__kayo_req_lower_field_pats fps __k_arg_33 ps)); KayoBody.err __k_tr_32); (let __k_p1_35 := (__k_lv_34).1; let __k_p2_36 := (__k_lv_34).2; (let parts := __k_p1_35; (let ps1 := __k_p2_36; (pure (Except.ok ((CorePat.Variant en vn parts), ps1))))))) | (KPat.Struct sn fps) => (do let __k_lv_39 ← (do let __k_tr_37 ← (do let __k_arg_38 ← (KayoLift.kLift (__kayo_fn_struct_fields hint ((ps).outer).env)); (__kayo_req_lower_field_pats fps __k_arg_38 ps)); KayoBody.err __k_tr_37); (let __k_p1_40 := (__k_lv_39).1; let __k_p2_41 := (__k_lv_39).2; (let parts := __k_p1_40; (let ps1 := __k_p2_41; (pure (Except.ok ((CorePat.Record sn parts), ps1))))))) | (KPat.AnonStruct fps) => (do let __k_lv_44 ← (do let __k_tr_42 ← (do let __k_arg_43 ← (KayoLift.kLift (__kayo_fn_struct_fields hint ((ps).outer).env)); (__kayo_req_lower_field_pats fps __k_arg_43 ps)); KayoBody.err __k_tr_42); (let __k_p1_45 := (__k_lv_44).1; let __k_p2_46 := (__k_lv_44).2; (let parts := __k_p1_45; (let ps1 := __k_p2_46; (pure (Except.ok ((CorePat.Record "_" parts), ps1))))))) | (KPat.Bits bfs) => (do let __k_lv_48 ← (do let __k_tr_47 ← (KayoBody.lift (__kayo_fn_lower_bit_parts bfs ps ([] : List BitPart))); KayoBody.err __k_tr_47); (let __k_p1_49 := (__k_lv_48).1; let __k_p2_50 := (__k_lv_48).2; (let parts := __k_p1_49; (let ps1 := __k_p2_50; (pure (Except.ok ((CorePat.Bits parts), ps1))))))) | (KPat.At name inner) => (do let __k_lv_51 ← (KayoLift.kLift (__kayo_checked_pat_binder name ps)); (let __k_p1_56 := (__k_lv_51).1; let __k_p2_57 := (__k_lv_51).2; (let seen := __k_p1_56; (let __k_p1_58 := (__k_p2_57).1; let __k_p2_59 := (__k_p2_57).2; (let id := __k_p1_58; (let ps1 := __k_p2_59; (if seen then (pure (Except.error "unsupported:repeated-at-binder")) else (do let __k_lv_53 ← (do let __k_tr_52 ← ((__kayo_req_lower_pat_in inner hint ps1)); KayoBody.err __k_tr_52); (let __k_p1_54 := (__k_lv_53).1; let __k_p2_55 := (__k_lv_53).2; (let ip := __k_p1_54; (let ps2 := __k_p2_55; (pure (Except.ok ((CorePat.At (VarId.Id id) ip), ps2)))))))))))))) | (KPat.Or a b) => (do let __k_lv_61 ← (do let __k_tr_60 ← ((__kayo_req_lower_pat_in a hint ps)); KayoBody.err __k_tr_60); (let __k_p1_72 := (__k_lv_61).1; let __k_p2_73 := (__k_lv_61).2; (let sa := __k_p1_72; (let psa := __k_p2_73; (do let __k_lv_64 ← (do let __k_fl_62 ← (pure ((psa).binders).entries); let __k_fi_63 ← (pure (ps).seed); __k_fl_62.foldlM (fun m kv => (if (KayoMap.contains (ps).binders (kv).fst) then (pure m) else (pure (KayoMap.insert m (kv).fst (kv).snd)))) __k_fi_63); (let seed := __k_lv_64; (do let __k_lv_66 ← (do let __k_tr_65 ← ((__kayo_req_lower_pat_in b hint ({ outer := (psa).outer, binders := (ps).binders, seed := seed } : PatScope))); KayoBody.err __k_tr_65); (let __k_p1_70 := (__k_lv_66).1; let __k_p2_71 := (__k_lv_66).2; (let sb := __k_p1_70; (let psb := __k_p2_71; (do let __k_lv_69 ← (do let __k_fl_67 ← (pure ((psb).binders).entries); let __k_fi_68 ← (pure (psa).binders); __k_fl_67.foldlM (fun m kv => (pure (KayoMap.insert m (kv).fst (kv).snd))) __k_fi_68); (let joined := __k_lv_69; (pure (Except.ok ((CorePat.Or sa sb), ({ outer := (psb).outer, binders := joined, seed := (ps).seed } : PatScope))))))))))))))))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String (CorePat × PatScope))) Except.error
def __kayo_body_lower_pat_list (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String (CorePat × PatScope)) :=
  KayoBody.finish ((match elems with | [] => (pure (Except.ok (CorePat.Nil, ps))) | [(KListPatElem.RestWild )] => (pure (Except.ok (CorePat.Wild, ps))) | [(KListPatElem.RestBind n)] => ((__kayo_req_lower_pat_in (KPat.Var n) whole ps)) | [(KListPatElem.Elem x)] => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_pat_in x elem ps)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let s := __k_p1_2; (let ps1 := __k_p2_3; (pure (Except.ok ((CorePat.Single s), ps1))))))) | ((KListPatElem.Elem x) :: rest) => (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_pat_in x elem ps)); KayoBody.err __k_tr_4); (let __k_p1_10 := (__k_lv_5).1; let __k_p2_11 := (__k_lv_5).2; (let h := __k_p1_10; (let ps1 := __k_p2_11; (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_lower_pat_list rest elem whole ps1)); KayoBody.err __k_tr_6); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let t := __k_p1_8; (let ps2 := __k_p2_9; (pure (Except.ok ((CorePat.Cons h t), ps2))))))))))) | _ => (pure (Except.error "unsupported:list-pattern-inner-rest"))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String (CorePat × PatScope))) Except.error
def __kayo_body_lower_pat_seq (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String ((List CorePat) × PatScope)) :=
  KayoBody.finish ((match items with | [] => (pure (Except.ok (acc, ps))) | (x :: rest) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); (__kayo_req_lower_pat_in x __k_arg_1 ps)); KayoBody.err __k_tr_0); (let __k_p1_4 := (__k_lv_2).1; let __k_p2_5 := (__k_lv_2).2; (let s := __k_p1_4; (let ps1 := __k_p2_5; (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_tail_tys tys)); (__kayo_req_lower_pat_seq rest __k_arg_3 ps1 (acc ++ [s])))))))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String ((List CorePat) × PatScope))) Except.error
def __kayo_body_lower_pat_tuple (items : (List KPat)) (tys : (List KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String (CorePat × PatScope)) :=
  KayoBody.finish ((match items with | [] => (pure (Except.ok (CorePat.Wild, ps))) | [x] => (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); (__kayo_req_lower_pat_in x __k_arg_0 ps)) | (x :: rest) => (do let __k_lv_3 ← (do let __k_tr_1 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); (__kayo_req_lower_pat_in x __k_arg_2 ps)); KayoBody.err __k_tr_1); (let __k_p1_9 := (__k_lv_3).1; let __k_p2_10 := (__k_lv_3).2; (let a := __k_p1_9; (let ps1 := __k_p2_10; (do let __k_lv_6 ← (do let __k_tr_4 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_tail_tys tys)); (__kayo_req_lower_pat_tuple rest __k_arg_5 ps1)); KayoBody.err __k_tr_4); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let b := __k_p1_7; (let ps2 := __k_p2_8; (pure (Except.ok ((CorePat.Pair a b), ps2)))))))))))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String (CorePat × PatScope))) Except.error
def __kayo_body_lower_pat_wrap (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String (CorePat × PatScope)) :=
  KayoBody.finish ((match items with | [x] => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_pat_in x inner ps)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let s := __k_p1_2; (let ps1 := __k_p2_3; (pure (Except.ok ((__kayo_fn_wrap_pat tag s), ps1))))))) | _ => (pure (Except.error (KayoConcat.kConcat (KayoConcat.kConcat "invalid-" tag) "-pattern-arity")))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String (CorePat × PatScope))) Except.error
def kayo_lower_field_pat_seq_body : kayo_lower_field_pat_seqIn → KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty kayo_lower_field_pat_seqOut
  | .call_lower_field_pat_seq fs decls ps acc => do let v ← __kayo_body_lower_field_pat_seq fs decls ps acc; pure (.ret_lower_field_pat_seq v)
  | .call_lower_field_pats fps decls ps => do let v ← __kayo_body_lower_field_pats fps decls ps; pure (.ret_lower_field_pats v)
  | .call_lower_pat_in p hint ps => do let v ← __kayo_body_lower_pat_in p hint ps; pure (.ret_lower_pat_in v)
  | .call_lower_pat_list elems elem whole ps => do let v ← __kayo_body_lower_pat_list elems elem whole ps; pure (.ret_lower_pat_list v)
  | .call_lower_pat_seq items tys ps acc => do let v ← __kayo_body_lower_pat_seq items tys ps acc; pure (.ret_lower_pat_seq v)
  | .call_lower_pat_tuple items tys ps => do let v ← __kayo_body_lower_pat_tuple items tys ps; pure (.ret_lower_pat_tuple v)
  | .call_lower_pat_wrap tag items inner ps => do let v ← __kayo_body_lower_pat_wrap tag items inner ps; pure (.ret_lower_pat_wrap v)
def kayo_lower_field_pat_seq_step (r : kayo_lower_field_pat_seqIn → Outcome kayo_lower_field_pat_seqOut) (s : kayo_lower_field_pat_seqIn) := (kayo_lower_field_pat_seq_body s).run r
theorem kayo_lower_field_pat_seq_fuel_mono : FuelMono (runFuel kayo_lower_field_pat_seq_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_field_pat_seq_body)
theorem kayo_lower_field_pat_seq_step_eq (__r : kayo_lower_field_pat_seqIn → Outcome kayo_lower_field_pat_seqOut) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) :
    kayo_lower_field_pat_seq_step __r (.call_lower_field_pat_seq fs decls ps acc) =
      KayoProg.run (do let v ← __kayo_body_lower_field_pat_seq fs decls ps acc; pure (.ret_lower_field_pat_seq v)) __r := rfl
abbrev kayo_lower_field_patsIn := kayo_lower_field_pat_seqIn
abbrev kayo_lower_field_patsOut := kayo_lower_field_pat_seqOut
abbrev kayo_lower_field_pats_step := kayo_lower_field_pat_seq_step
theorem kayo_lower_field_pats_fuel_mono : FuelMono (runFuel kayo_lower_field_pats_step) := kayo_lower_field_pat_seq_fuel_mono
theorem kayo_lower_field_pats_step_eq (__r : kayo_lower_field_pat_seqIn → Outcome kayo_lower_field_pat_seqOut) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) :
    kayo_lower_field_pats_step __r (.call_lower_field_pats fps decls ps) =
      KayoProg.run (do let v ← __kayo_body_lower_field_pats fps decls ps; pure (.ret_lower_field_pats v)) __r := rfl
abbrev kayo_lower_pat_inIn := kayo_lower_field_pat_seqIn
abbrev kayo_lower_pat_inOut := kayo_lower_field_pat_seqOut
abbrev kayo_lower_pat_in_step := kayo_lower_field_pat_seq_step
theorem kayo_lower_pat_in_fuel_mono : FuelMono (runFuel kayo_lower_pat_in_step) := kayo_lower_field_pat_seq_fuel_mono
theorem kayo_lower_pat_in_step_eq (__r : kayo_lower_field_pat_seqIn → Outcome kayo_lower_field_pat_seqOut) (p : KPat) (hint : (Option KType)) (ps : PatScope) :
    kayo_lower_pat_in_step __r (.call_lower_pat_in p hint ps) =
      KayoProg.run (do let v ← __kayo_body_lower_pat_in p hint ps; pure (.ret_lower_pat_in v)) __r := rfl
abbrev kayo_lower_pat_listIn := kayo_lower_field_pat_seqIn
abbrev kayo_lower_pat_listOut := kayo_lower_field_pat_seqOut
abbrev kayo_lower_pat_list_step := kayo_lower_field_pat_seq_step
theorem kayo_lower_pat_list_fuel_mono : FuelMono (runFuel kayo_lower_pat_list_step) := kayo_lower_field_pat_seq_fuel_mono
theorem kayo_lower_pat_list_step_eq (__r : kayo_lower_field_pat_seqIn → Outcome kayo_lower_field_pat_seqOut) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) :
    kayo_lower_pat_list_step __r (.call_lower_pat_list elems elem whole ps) =
      KayoProg.run (do let v ← __kayo_body_lower_pat_list elems elem whole ps; pure (.ret_lower_pat_list v)) __r := rfl
abbrev kayo_lower_pat_seqIn := kayo_lower_field_pat_seqIn
abbrev kayo_lower_pat_seqOut := kayo_lower_field_pat_seqOut
abbrev kayo_lower_pat_seq_step := kayo_lower_field_pat_seq_step
theorem kayo_lower_pat_seq_fuel_mono : FuelMono (runFuel kayo_lower_pat_seq_step) := kayo_lower_field_pat_seq_fuel_mono
theorem kayo_lower_pat_seq_step_eq (__r : kayo_lower_field_pat_seqIn → Outcome kayo_lower_field_pat_seqOut) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) :
    kayo_lower_pat_seq_step __r (.call_lower_pat_seq items tys ps acc) =
      KayoProg.run (do let v ← __kayo_body_lower_pat_seq items tys ps acc; pure (.ret_lower_pat_seq v)) __r := rfl
abbrev kayo_lower_pat_tupleIn := kayo_lower_field_pat_seqIn
abbrev kayo_lower_pat_tupleOut := kayo_lower_field_pat_seqOut
abbrev kayo_lower_pat_tuple_step := kayo_lower_field_pat_seq_step
theorem kayo_lower_pat_tuple_fuel_mono : FuelMono (runFuel kayo_lower_pat_tuple_step) := kayo_lower_field_pat_seq_fuel_mono
theorem kayo_lower_pat_tuple_step_eq (__r : kayo_lower_field_pat_seqIn → Outcome kayo_lower_field_pat_seqOut) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) :
    kayo_lower_pat_tuple_step __r (.call_lower_pat_tuple items tys ps) =
      KayoProg.run (do let v ← __kayo_body_lower_pat_tuple items tys ps; pure (.ret_lower_pat_tuple v)) __r := rfl
abbrev kayo_lower_pat_wrapIn := kayo_lower_field_pat_seqIn
abbrev kayo_lower_pat_wrapOut := kayo_lower_field_pat_seqOut
abbrev kayo_lower_pat_wrap_step := kayo_lower_field_pat_seq_step
theorem kayo_lower_pat_wrap_fuel_mono : FuelMono (runFuel kayo_lower_pat_wrap_step) := kayo_lower_field_pat_seq_fuel_mono
theorem kayo_lower_pat_wrap_step_eq (__r : kayo_lower_field_pat_seqIn → Outcome kayo_lower_field_pat_seqOut) (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) :
    kayo_lower_pat_wrap_step __r (.call_lower_pat_wrap tag items inner ps) =
      KayoProg.run (do let v ← __kayo_body_lower_pat_wrap tag items inner ps; pure (.ret_lower_pat_wrap v)) __r := rfl
def __kayo_fn_lower_field_pat_seq_fuel (fuel : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) : Outcome (Except String ((List FieldPat) × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_field_pat_seq fs decls ps acc) with
  | .ret_lower_field_pat_seq v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_field_pat_seq := @__kayo_fn_lower_field_pat_seq_fuel
def __kayo_fn_lower_field_pat_seq (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List FieldPat)) : Outcome (Except String ((List FieldPat) × PatScope)) := __kayo_fn_lower_field_pat_seq_fuel defaultFuel fs decls ps acc
def __kayo_fn_lower_field_pats_fuel (fuel : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) : Outcome (Except String ((List FieldPat) × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_field_pats fps decls ps) with
  | .ret_lower_field_pats v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_field_pats := @__kayo_fn_lower_field_pats_fuel
def __kayo_fn_lower_field_pats (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) : Outcome (Except String ((List FieldPat) × PatScope)) := __kayo_fn_lower_field_pats_fuel defaultFuel fps decls ps
def __kayo_fn_lower_pat_in_fuel (fuel : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) : Outcome (Except String (CorePat × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_pat_in p hint ps) with
  | .ret_lower_pat_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pat_in := @__kayo_fn_lower_pat_in_fuel
def __kayo_fn_lower_pat_in (p : KPat) (hint : (Option KType)) (ps : PatScope) : Outcome (Except String (CorePat × PatScope)) := __kayo_fn_lower_pat_in_fuel defaultFuel p hint ps
def __kayo_fn_lower_pat_list_fuel (fuel : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) : Outcome (Except String (CorePat × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_pat_list elems elem whole ps) with
  | .ret_lower_pat_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pat_list := @__kayo_fn_lower_pat_list_fuel
def __kayo_fn_lower_pat_list (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) : Outcome (Except String (CorePat × PatScope)) := __kayo_fn_lower_pat_list_fuel defaultFuel elems elem whole ps
def __kayo_fn_lower_pat_seq_fuel (fuel : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) : Outcome (Except String ((List CorePat) × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_pat_seq items tys ps acc) with
  | .ret_lower_pat_seq v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pat_seq := @__kayo_fn_lower_pat_seq_fuel
def __kayo_fn_lower_pat_seq (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List CorePat)) : Outcome (Except String ((List CorePat) × PatScope)) := __kayo_fn_lower_pat_seq_fuel defaultFuel items tys ps acc
def __kayo_fn_lower_pat_tuple_fuel (fuel : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) : Outcome (Except String (CorePat × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_pat_tuple items tys ps) with
  | .ret_lower_pat_tuple v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pat_tuple := @__kayo_fn_lower_pat_tuple_fuel
def __kayo_fn_lower_pat_tuple (items : (List KPat)) (tys : (List KType)) (ps : PatScope) : Outcome (Except String (CorePat × PatScope)) := __kayo_fn_lower_pat_tuple_fuel defaultFuel items tys ps
def __kayo_fn_lower_pat_wrap_fuel (fuel : Nat) (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) : Outcome (Except String (CorePat × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_pat_wrap tag items inner ps) with
  | .ret_lower_pat_wrap v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pat_wrap := @__kayo_fn_lower_pat_wrap_fuel
def __kayo_fn_lower_pat_wrap (tag : String) (items : (List KPat)) (inner : (Option KType)) (ps : PatScope) : Outcome (Except String (CorePat × PatScope)) := __kayo_fn_lower_pat_wrap_fuel defaultFuel tag items inner ps
end
@[expose] section
inductive kayo_lower_patternIn where
  | call_lower_pattern (p : KPat) (ty : (Option KType)) (ctx : LowerCtx)
inductive kayo_lower_patternOut where
  | ret_lower_pattern : (Except String (CorePat × LowerCtx)) → kayo_lower_patternOut
abbrev __kayo_req_lower_pattern {ε : Type} (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_lower_patternIn kayo_lower_patternOut ε (Except String (CorePat × LowerCtx)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pattern p ty ctx)) fun
    | .ret_lower_pattern v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_pattern (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_lower_patternIn kayo_lower_patternOut Empty (Except String (CorePat × LowerCtx)) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_lower_pat_in p ty ({ outer := ctx, binders := (KayoMap.empty : KayoMap String Int), seed := (KayoMap.empty : KayoMap String Int) } : PatScope))); KayoBody.err __k_tr_0); (let __k_p1_10 := (__k_lv_1).1; let __k_p2_11 := (__k_lv_1).2; (let s := __k_p1_10; (let ps := __k_p2_11; (do let __k_lv_3 ← (match ty with | (Option.some t) => (do let __k_tr_2 ← (KayoLift.kLift (__kayo_fn_pat_binds ((ctx).env).typing p t (KayoMap.empty : KayoMap String KType))); KayoBody.err __k_tr_2) | Option.none => (pure (KayoMap.empty : KayoMap String KType))); (let binds := __k_lv_3; (do let __k_lv_6 ← (do let __k_fl_4 ← (pure ((ps).binders).entries); let __k_fi_5 ← (pure ((ps).outer).vars); __k_fl_4.foldlM (fun m kv => (pure (KayoMap.insert m (kv).fst (kv).snd))) __k_fi_5); (let vars := __k_lv_6; (do let __k_arg_9 ← (do let __k_t2_8 ← (do let __k_sf_7 ← (KayoLift.kLift (__kayo_fn_with_types (ctx).env binds)); pure ({ (ps).outer with vars := vars, env := __k_sf_7 } : LowerCtx)); pure (s, __k_t2_8)); pure (Except.ok __k_arg_9)))))))))) : KayoBody kayo_lower_patternIn kayo_lower_patternOut String (Except String (CorePat × LowerCtx))) Except.error
def kayo_lower_pattern_body : kayo_lower_patternIn → KayoBody kayo_lower_patternIn kayo_lower_patternOut Empty kayo_lower_patternOut
  | .call_lower_pattern p ty ctx => do let v ← __kayo_body_lower_pattern p ty ctx; pure (.ret_lower_pattern v)
def kayo_lower_pattern_step (r : kayo_lower_patternIn → Outcome kayo_lower_patternOut) (s : kayo_lower_patternIn) := (kayo_lower_pattern_body s).run r
theorem kayo_lower_pattern_fuel_mono : FuelMono (runFuel kayo_lower_pattern_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_pattern_body)
def __kayo_fn_lower_pattern_fuel (fuel : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) : Outcome (Except String (CorePat × LowerCtx)) := do
  match ← runFuel kayo_lower_pattern_step fuel (.call_lower_pattern p ty ctx) with
  | .ret_lower_pattern v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pattern := @__kayo_fn_lower_pattern_fuel
def __kayo_fn_lower_pattern (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) : Outcome (Except String (CorePat × LowerCtx)) := __kayo_fn_lower_pattern_fuel defaultFuel p ty ctx
end
@[expose] section
inductive kayo_onesIn where
  | call_ones (k : Int) (x : CoreExpr)
inductive kayo_onesOut where
  | ret_ones : CoreExpr → kayo_onesOut
abbrev __kayo_req_ones {ε : Type} (k : Int) (x : CoreExpr) : KayoBody kayo_onesIn kayo_onesOut ε CoreExpr :=
  KayoBody.bind (KayoBody.request (.call_ones k x)) fun
    | .ret_ones v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ones (k : Int) (x : CoreExpr) : KayoBody kayo_onesIn kayo_onesOut Empty CoreExpr :=
  (if (decide (k <= (0 : Int))) then (pure x) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub k (1 : Int))); (__kayo_req_ones __k_arg_0 (__kayo_fn_field_node "1" x))))
def kayo_ones_body : kayo_onesIn → KayoBody kayo_onesIn kayo_onesOut Empty kayo_onesOut
  | .call_ones k x => do let v ← __kayo_body_ones k x; pure (.ret_ones v)
def kayo_ones_step (r : kayo_onesIn → Outcome kayo_onesOut) (s : kayo_onesIn) := (kayo_ones_body s).run r
theorem kayo_ones_fuel_mono : FuelMono (runFuel kayo_ones_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ones_body)
def __kayo_fn_ones_fuel (fuel : Nat) (k : Int) (x : CoreExpr) : Outcome CoreExpr := do
  match ← runFuel kayo_ones_step fuel (.call_ones k x) with
  | .ret_ones v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ones := @__kayo_fn_ones_fuel
def __kayo_fn_ones (k : Int) (x : CoreExpr) : Outcome CoreExpr := __kayo_fn_ones_fuel defaultFuel k x
end
def __kayo_fn_num_node (t : KType) (n : Int) : CoreExpr :=
  (let w := (match (__kayo_fn_width_name t) with | (Option.some x) => x | Option.none => "Int"); (__kayo_fn_typed w (Node.Num (__kayo_fn_lower_signed n))))
def __kayo_checked_num_node (t : KType) (n : Int) : KayoRes CoreExpr :=
  (do let __k_lv_1 ← (let __k_scrut_0 := (__kayo_fn_width_name t); (match __k_scrut_0 with | (Option.some x) => (pure x) | Option.none => (pure "Int"))); (let w := __k_lv_1; (do let __k_arg_3 ← (do let __k_ca_2 ← (KayoLift.kLift (__kayo_checked_lower_signed n)); pure (Node.Num __k_ca_2)); pure (__kayo_fn_typed w __k_arg_3))))
def __kayo_fn_qual_builtin (ns : String) (op : String) : (Option BuiltinOp) :=
  (match (ns, op) with | ("Map", "empty") => (Option.some (BuiltinOp.MapEmpty )) | ("Map", "insert") => (Option.some (BuiltinOp.MapInsert )) | ("Map", "get") => (Option.some (BuiltinOp.MapGet )) | ("Map", "get_or") => (Option.some (BuiltinOp.MapGetOr )) | ("Map", "contains") => (Option.some (BuiltinOp.MapContains )) | ("Map", "remove") => (Option.some (BuiltinOp.MapRemove )) | ("Map", "entries") => (Option.some (BuiltinOp.MapEntries )) | ("Set", "empty") => (Option.some (BuiltinOp.SetEmpty )) | ("Set", "insert") => (Option.some (BuiltinOp.SetInsert )) | ("Set", "contains") => (Option.some (BuiltinOp.SetContains )) | ("List", "len") => (Option.some (BuiltinOp.ListLen )) | ("List", "push") => (Option.some (BuiltinOp.ListPush )) | ("List", "get") => (Option.some (BuiltinOp.ListGet )) | ("List", "get_or") => (Option.some (BuiltinOp.ListGetOr )) | ("List", "set") => (Option.some (BuiltinOp.ListSet )) | ("List", "take") => (Option.some (BuiltinOp.ListTake )) | ("List", "drop") => (Option.some (BuiltinOp.ListDrop )) | ("List", "reverse") => (Option.some (BuiltinOp.ListReverse )) | ("List", "concat") => (Option.some (BuiltinOp.ListConcat )) | ("Str", "len") => (Option.some (BuiltinOp.StrLen )) | ("Str", "concat") => (Option.some (BuiltinOp.StrConcat )) | ("Str", "starts_with") => (Option.some (BuiltinOp.StrStartsWith )) | ("Str", "ends_with") => (Option.some (BuiltinOp.StrEndsWith )) | ("Str", "strip_prefix") => (Option.some (BuiltinOp.StrStripPrefix )) | ("Str", "strip_suffix") => (Option.some (BuiltinOp.StrStripSuffix )) | ("Str", "slice") => (Option.some (BuiltinOp.StrSlice )) | ("Str", "byte_at") => (Option.some (BuiltinOp.StrByteAt )) | ("Str", "unescape_lit") => (Option.some (BuiltinOp.StrUnescapeLit )) | ("Bytes", "empty") => (Option.some (BuiltinOp.BytesEmpty )) | ("Bytes", "from_u8") => (Option.some (BuiltinOp.BytesFromU8 )) | ("Bytes", "from_list") => (Option.some (BuiltinOp.BytesFromList )) | ("Bytes", "zeros") => (Option.some (BuiltinOp.BytesZeros )) | ("Bytes", "len") => (Option.some (BuiltinOp.BytesLen )) | ("Bytes", "get") => (Option.some (BuiltinOp.BytesGet )) | ("Bytes", "get_or") => (Option.some (BuiltinOp.BytesGetOr )) | ("Bytes", "slice") => (Option.some (BuiltinOp.BytesSlice )) | ("Bytes", "concat") => (Option.some (BuiltinOp.BytesConcat )) | ("Bytes", "to_u256_be") => (Option.some (BuiltinOp.BytesToU256Be )) | ("Bytes", "from_u256_be") => (Option.some (BuiltinOp.BytesFromU256Be )) | ("U256", "to_hex") => (Option.some (BuiltinOp.U256ToHex )) | ("U256", "from_hex") => (Option.some (BuiltinOp.U256FromHex )) | ("U256", "from_int") => (Option.some (BuiltinOp.IntCast "Int" "U256")) | ("U256", "from_u64") => (Option.some (BuiltinOp.IntCast "U64" "U256")) | _ => (match (__kayo_fn_integer_type ns) with | (Option.some _) => (__kayo_fn_int_builtin ns op) | Option.none => (match (__kayo_fn_float_type ns) with | (Option.some _) => (__kayo_fn_float_builtin ns op) | Option.none => Option.none)))
def __kayo_fn_split_unguarded (arms : (List KMatchArm)) (acc : (List KMatchArm)) : KayoRes ((List KMatchArm) × (List KMatchArm)) :=
  (match arms with | [] => (pure (acc, ([] : List KMatchArm))) | ((KMatchArm.Arm _ (Option.some _) _) :: _) => (pure (acc, arms)) | (arm :: rest) => (KayoLift.kLift (__kayo_fn_split_unguarded rest (acc ++ [arm]))))
def __kayo_fn_wrap_node (tag : String) (x : CoreExpr) : Node :=
  (match tag with | "some" => (Node.Some x) | "ok" => (Node.Ok x) | _ => (Node.Err x))
def __kayo_fn_lower_var (name : String) (ctx : LowerCtx) : Outcome (Except String CoreExpr) :=
  ((let __k_scrut_0 := (KayoMap.get (ctx).vars name); (match __k_scrut_0 with | (Option.some id) => (do let __k_arg_2 ← (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_expr_ty (KayoMap.get (((ctx).env).typing).vars name) ctx)); pure (CoreExpr.Typed __k_ca_1 (Node.Var (VarId.Id id)))); pure (Except.ok __k_arg_2)) | Option.none => (if (KayoSet.contains (ctx).consts name) then (do let __k_arg_4 ← (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_expr_ty (KayoMap.get (((ctx).env).typing).vars name) ctx)); pure (CoreExpr.Typed __k_ca_3 (Node.Const name))); pure (Except.ok __k_arg_4)) else (pure (Except.error (KayoConcat.kConcat "unbound-var:" name)))))) : KayoBody Unit Unit Empty (Except String CoreExpr)).run (fun _ => .timeout)
@[expose] section
inductive kayo_lower_allIn where
  | call_lower_all (xs : (List KExpr)) (ctx : LowerCtx)
  | call_lower_args (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx)
  | call_lower_arith (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx)
  | call_lower_arms (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx)
  | call_lower_block (b : KBlock) (ctx : LowerCtx)
  | call_lower_call (name : String) (args : (List KExpr)) (ctx : LowerCtx)
  | call_lower_compare (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx)
  | call_lower_concat (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx)
  | call_lower_expr (e : KExpr) (ctx : LowerCtx)
  | call_lower_field_inits (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : MaybeExpr) (acc : (List FieldExpr))
  | call_lower_fold (args : (List KExpr)) (elem : KType) (acc : KType) (ctx : LowerCtx)
  | call_lower_generic_call (name : String) (args : (List KExpr)) (ts : (List KType)) (ctx : LowerCtx)
  | call_lower_guarded (arms : (List KMatchArm)) (sref : CoreExpr) (sty : (Option KType)) (t : CoreTy) (ctx : LowerCtx)
  | call_lower_if (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx)
  | call_lower_index (base : KExpr) (idx : Int) (ctx : LowerCtx)
  | call_lower_inst (ts : (List KType)) (target : KExpr) (ctx : LowerCtx)
  | call_lower_let_head (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx)
  | call_lower_list (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx)
  | call_lower_list_spread (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx)
  | call_lower_logical (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx)
  | call_lower_match (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx)
  | call_lower_qual_call (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx)
  | call_lower_quant (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx)
  | call_lower_try (inner : KExpr) (ctx : LowerCtx)
  | call_lower_tuple_expr (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx)
  | call_lower_where (b : KBlock) (body : KExpr) (fall : CoreExpr) (t : CoreTy) (ctx : LowerCtx)
  | call_lower_wrap (tag : String) (args : (List KExpr)) (inner : (Option KType)) (ctx : LowerCtx)
inductive kayo_lower_allOut where
  | ret_lower_all : (Except String (List CoreExpr)) → kayo_lower_allOut
  | ret_lower_args : (Except String (List CoreExpr)) → kayo_lower_allOut
  | ret_lower_arith : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_arms : (Except String (List Arm)) → kayo_lower_allOut
  | ret_lower_block : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_call : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_compare : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_concat : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_expr : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_field_inits : (Except String (MaybeExpr × (List FieldExpr))) → kayo_lower_allOut
  | ret_lower_fold : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_generic_call : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_guarded : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_if : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_index : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_inst : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_let_head : (Except String (CorePat × (CoreTy × (CoreExpr × LowerCtx)))) → kayo_lower_allOut
  | ret_lower_list : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_list_spread : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_logical : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_match : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_qual_call : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_quant : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_try : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_tuple_expr : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_where : (Except String CoreExpr) → kayo_lower_allOut
  | ret_lower_wrap : (Except String CoreExpr) → kayo_lower_allOut
abbrev __kayo_req_lower_all {ε : Type} (xs : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String (List CoreExpr)) :=
  KayoBody.bind (KayoBody.request (.call_lower_all xs ctx)) fun
    | .ret_lower_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_args {ε : Type} (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String (List CoreExpr)) :=
  KayoBody.bind (KayoBody.request (.call_lower_args xs tys ctx)) fun
    | .ret_lower_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_arith {ε : Type} (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_arith op a b ctx)) fun
    | .ret_lower_arith v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_arms {ε : Type} (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String (List Arm)) :=
  KayoBody.bind (KayoBody.request (.call_lower_arms arms sty ctx)) fun
    | .ret_lower_arms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_block {ε : Type} (b : KBlock) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_block b ctx)) fun
    | .ret_lower_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_call {ε : Type} (name : String) (args : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_call name args ctx)) fun
    | .ret_lower_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_compare {ε : Type} (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_compare op a b ctx)) fun
    | .ret_lower_compare v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_concat {ε : Type} (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_concat e a b ctx)) fun
    | .ret_lower_concat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_expr {ε : Type} (e : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_expr e ctx)) fun
    | .ret_lower_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_field_inits {ε : Type} (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : MaybeExpr) (acc : (List FieldExpr)) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String (MaybeExpr × (List FieldExpr))) :=
  KayoBody.bind (KayoBody.request (.call_lower_field_inits fs decls ctx base acc)) fun
    | .ret_lower_field_inits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_fold {ε : Type} (args : (List KExpr)) (elem : KType) (acc : KType) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_fold args elem acc ctx)) fun
    | .ret_lower_fold v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_generic_call {ε : Type} (name : String) (args : (List KExpr)) (ts : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_generic_call name args ts ctx)) fun
    | .ret_lower_generic_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_guarded {ε : Type} (arms : (List KMatchArm)) (sref : CoreExpr) (sty : (Option KType)) (t : CoreTy) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_guarded arms sref sty t ctx)) fun
    | .ret_lower_guarded v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_if {ε : Type} (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_if e «cond» then_b else_opt ctx)) fun
    | .ret_lower_if v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_index {ε : Type} (base : KExpr) (idx : Int) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_index base idx ctx)) fun
    | .ret_lower_index v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_inst {ε : Type} (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_inst ts target ctx)) fun
    | .ret_lower_inst v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_let_head {ε : Type} (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String (CorePat × (CoreTy × (CoreExpr × LowerCtx)))) :=
  KayoBody.bind (KayoBody.request (.call_lower_let_head p ann rhs ctx)) fun
    | .ret_lower_let_head v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_list {ε : Type} (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_list e items ctx)) fun
    | .ret_lower_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_list_spread {ε : Type} (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_list_spread items whole elem)) fun
    | .ret_lower_list_spread v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_logical {ε : Type} (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_logical op a b ctx)) fun
    | .ret_lower_logical v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_match {ε : Type} (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_match e scrut arms ctx)) fun
    | .ret_lower_match v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_qual_call {ε : Type} (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_qual_call ns op args ctx)) fun
    | .ret_lower_qual_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_quant {ε : Type} (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_quant universal v xs body ctx)) fun
    | .ret_lower_quant v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_try {ε : Type} (inner : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_try inner ctx)) fun
    | .ret_lower_try v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_tuple_expr {ε : Type} (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_tuple_expr xs tys ctx)) fun
    | .ret_lower_tuple_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_where {ε : Type} (b : KBlock) (body : KExpr) (fall : CoreExpr) (t : CoreTy) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_where b body fall t ctx)) fun
    | .ret_lower_where v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_wrap {ε : Type} (tag : String) (args : (List KExpr)) (inner : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String CoreExpr) :=
  KayoBody.bind (KayoBody.request (.call_lower_wrap tag args inner ctx)) fun
    | .ret_lower_wrap v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_all (xs : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String (List CoreExpr)) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok ([] : List CoreExpr))) | (x :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr x ctx)); KayoBody.err __k_tr_0); (let s := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_all rest ctx)); KayoBody.err __k_tr_2); (let tail := __k_lv_3; (pure (Except.ok (KayoConcat.kConcat [s] tail)))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String (List CoreExpr))) Except.error
def __kayo_body_lower_args (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String (List CoreExpr)) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok ([] : List CoreExpr))) | (x :: rest) => (do let __k_lv_3 ← (do let __k_tr_0 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); pure (__kayo_fn_expecting ctx __k_arg_1)); (__kayo_req_lower_expr x __k_arg_2)); KayoBody.err __k_tr_0); (let s := __k_lv_3; (do let __k_lv_6 ← (do let __k_tr_4 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_tail_tys tys)); (__kayo_req_lower_args rest __k_arg_5 ctx)); KayoBody.err __k_tr_4); (let tail := __k_lv_6; (pure (Except.ok (KayoConcat.kConcat [s] tail)))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String (List CoreExpr))) Except.error
def __kayo_body_lower_arith (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_infer a ctx)); pure (__kayo_fn_needed_m13lower_to_core __k_arg_1 "untyped-binary-operand")); KayoBody.err __k_tr_0); (let w := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← (pure (__kayo_fn_needed_m13lower_to_core (__kayo_fn_width_name w) "untyped-binary-operand")); KayoBody.err __k_tr_3); (let mode := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_lower_expr a (__kayo_fn_expecting_ty ctx w))); KayoBody.err __k_tr_5); (let la := __k_lv_6; (do let __k_lv_8 ← (do let __k_tr_7 ← ((__kayo_req_lower_expr b (__kayo_fn_expecting_ty ctx w))); KayoBody.err __k_tr_7); (let lb := __k_lv_8; (pure (Except.ok (__kayo_fn_typed mode (Node.Binary op mode la lb)))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_arms (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String (List Arm)) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok ([] : List Arm))) | ((KMatchArm.Arm p _ body) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_lower_pattern p sty ctx)); KayoBody.err __k_tr_0); (let __k_p1_6 := (__k_lv_1).1; let __k_p2_7 := (__k_lv_1).2; (let lp := __k_p1_6; (let c1 := __k_p2_7; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr body c1)); KayoBody.err __k_tr_2); (let lb := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_arms rest sty ctx)); KayoBody.err __k_tr_4); (let tail := __k_lv_5; (pure (Except.ok (KayoConcat.kConcat [(Arm.Case lp lb)] tail)))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String (List Arm))) Except.error
def __kayo_body_lower_block (b : KBlock) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((match b with | (KBlock.Empty ) => (pure (Except.ok (__kayo_fn_typed "Unit" Node.Unit))) | (KBlock.Tail e) => ((__kayo_req_lower_expr e ctx)) | (KBlock.ExprSeq e rest) | (KBlock.StmtSeq (KStmt.Expr e) rest) | (KBlock.StmtSeq (KStmt.Discard e) rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr e (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_0); (let le := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_block rest ctx)); KayoBody.err __k_tr_2); (let lr := __k_lv_3; (do let __k_arg_5 ← (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (CoreExpr.Typed __k_ca_4 (Node.Let CorePat.Wild (CoreTy.Atom "Unknown") le lr))); pure (Except.ok __k_arg_5)))))) | (KBlock.StmtSeq (KStmt.Let p ann rhs) rest) => (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_lower_let_head p ann rhs ctx)); KayoBody.err __k_tr_6); (let __k_p1_12 := (__k_lv_7).1; let __k_p2_13 := (__k_lv_7).2; (let lp := __k_p1_12; (let __k_p1_14 := (__k_p2_13).1; let __k_p2_15 := (__k_p2_13).2; (let let_ty := __k_p1_14; (let __k_p1_16 := (__k_p2_15).1; let __k_p2_17 := (__k_p2_15).2; (let lrhs := __k_p1_16; (let c1 := __k_p2_17; (do let __k_lv_9 ← (do let __k_tr_8 ← ((__kayo_req_lower_block rest c1)); KayoBody.err __k_tr_8); (let lr := __k_lv_9; (do let __k_arg_11 ← (do let __k_ca_10 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (CoreExpr.Typed __k_ca_10 (Node.Let lp let_ty lrhs lr))); pure (Except.ok __k_arg_11)))))))))))) | (KBlock.StmtSeq (KStmt.Requires c) rest) => (do let __k_lv_19 ← (do let __k_tr_18 ← ((__kayo_req_lower_expr c (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_18); (let lc := __k_lv_19; (do let __k_lv_21 ← (do let __k_tr_20 ← ((__kayo_req_lower_block rest ctx)); KayoBody.err __k_tr_20); (let lr := __k_lv_21; (do let __k_arg_23 ← (do let __k_ca_22 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (CoreExpr.Typed __k_ca_22 (Node.Assert lc (MaybeExpr.Present lr)))); pure (Except.ok __k_arg_23)))))) | (KBlock.StmtSeq (KStmt.Emit _) _) => (pure (Except.error "unsupported:emit"))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_call (name : String) (args : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((if (name == "assert") then (match args with | [c] => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr c (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_0); (let lc := __k_lv_1; (pure (Except.ok (__kayo_fn_typed "Unit" (Node.Assert lc MaybeExpr.Absent)))))) | _ => (pure (Except.error "invalid-assert-arity"))) else (if (name == "undef") then (pure (Except.error "non-pure expression")) else (do let __k_lv_3 ← (do let __k_tr_2 ← (pure (__kayo_fn_needed_m13lower_to_core (__kayo_fn_call_sig ((ctx).env).typing name) "type-mismatch")); KayoBody.err __k_tr_2); (let sig := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_args args (sig).params ctx)); KayoBody.err __k_tr_4); (let ls := __k_lv_5; (do let __k_arg_7 ← (do let __k_ca_6 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some (sig).ret) ctx)); pure (CoreExpr.Typed __k_ca_6 (Node.Call name ls))); pure (Except.ok __k_arg_7)))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_compare (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_infer a ctx)); (let w := __k_lv_0; (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_lower_expr a (__kayo_fn_expecting ctx w))); KayoBody.err __k_tr_1); (let la := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_lower_expr b (__kayo_fn_expecting ctx w))); KayoBody.err __k_tr_3); (let lb := __k_lv_4; (pure (Except.ok (__kayo_fn_typed "Bool" (Node.Binary op "Comparison" la lb)))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_concat (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_expected_or_inferred e ctx)); pure (__kayo_fn_expecting ctx __k_arg_0)); (let c := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr a c)); KayoBody.err __k_tr_2); (let la := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_expr b c)); KayoBody.err __k_tr_4); (let lb := __k_lv_5; (do let __k_arg_7 ← (do let __k_ca_6 ← (KayoBody.lift (__kayo_fn_expr_ty (c).expected c)); pure (CoreExpr.Typed __k_ca_6 (Node.Binary "Concat" "Concat" la lb))); pure (Except.ok __k_arg_7)))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_expr (e : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((match e with | (KExpr.Unconstrained t) => (do let __k_arg_1 ← (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some t) ctx)); pure (CoreExpr.Typed __k_ca_0 Node.Unconstrained)); pure (Except.ok __k_arg_1)) | (KExpr.Unit ) => (pure (Except.ok (__kayo_fn_typed "Unit" Node.Unit))) | (KExpr.IntLit n) => (do let __k_arg_2 ← (KayoLift.kLift (__kayo_checked_num_node (__kayo_fn_literal_ty (ctx).expected) n)); pure (Except.ok __k_arg_2)) | (KExpr.FixedLit t n) => (do let __k_arg_3 ← (KayoLift.kLift (__kayo_checked_num_node t n)); pure (Except.ok __k_arg_3)) | (KExpr.HexLit h) => (do let __k_arg_5 ← (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_hex_integer h)); KayoLift.kLift (__kayo_checked_num_node (__kayo_fn_literal_ty (ctx).expected) __k_arg_4)); pure (Except.ok __k_arg_5)) | (KExpr.FloatLit s) => (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_float_node s (ctx).expected)); pure (Except.ok __k_arg_6)) | (KExpr.BoolTrue ) => (pure (Except.ok (__kayo_fn_typed "Bool" Node.True))) | (KExpr.BoolFalse ) => (pure (Except.ok (__kayo_fn_typed "Bool" Node.False))) | (KExpr.StrLit s) => (pure (Except.ok (__kayo_fn_typed "Str" (Node.Text s)))) | (KExpr.Var name) => (KayoBody.lift (__kayo_fn_lower_var name ctx)) | (KExpr.Block b) => ((__kayo_req_lower_block b ctx)) | (KExpr.Tuple first rest) => (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_expected_or_inferred e ctx)); pure (__kayo_fn_tuple_parts __k_arg_7)); (__kayo_req_lower_tuple_expr (KayoConcat.kConcat [first] rest) __k_arg_8 ctx)) | (KExpr.List elems) => ((__kayo_req_lower_list e elems ctx)) | (KExpr.StructLit sn fs) => (do let __k_lv_9 ← (KayoLift.kLift (__kayo_fn_built_ty sn e ctx)); (let ty := __k_lv_9; (do let __k_lv_12 ← (do let __k_tr_10 ← (do let __k_arg_11 ← (KayoLift.kLift (__kayo_fn_struct_fields (Option.some ty) (ctx).env)); (__kayo_req_lower_field_inits fs __k_arg_11 ctx MaybeExpr.Absent ([] : List FieldExpr))); KayoBody.err __k_tr_10); (let __k_p1_15 := (__k_lv_12).1; let __k_p2_16 := (__k_lv_12).2; (let base := __k_p1_15; (let fields := __k_p2_16; (do let __k_arg_14 ← (do let __k_ca_13 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some ty) ctx)); pure (CoreExpr.Typed __k_ca_13 (Node.Record sn base fields))); pure (Except.ok __k_arg_14)))))))) | (KExpr.Call name args) => ((__kayo_req_lower_call name args ctx)) | (KExpr.Inst ts target) => ((__kayo_req_lower_inst ts target ctx)) | (KExpr.Turbofish n ts tail) => ((__kayo_req_lower_expr (__kayo_fn_turbofish_inst n ts tail) ctx)) | (KExpr.QualPath en vn) => (do let __k_if_17 ← (if (en == "Option") then (pure (vn == "None")) else pure false); if __k_if_17 then (do let __k_arg_19 ← (do let __k_ca_18 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (CoreExpr.Typed __k_ca_18 Node.None)); pure (Except.ok __k_arg_19)) else (if (KayoMap.contains ((ctx).env).variants en) then (do let __k_arg_23 ← (do let __k_ca_22 ← (do let __k_arg_21 ← (do let __k_arg_20 ← (KayoLift.kLift (__kayo_fn_built_ty en e ctx)); pure (Option.some __k_arg_20)); KayoBody.lift (__kayo_fn_expr_ty __k_arg_21 ctx)); pure (CoreExpr.Typed __k_ca_22 (Node.Ctor en vn ([] : List CoreExpr)))); pure (Except.ok __k_arg_23)) else (pure (Except.error (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "unsupported:qualpath:" en) "::") vn))))) | (KExpr.QualCall ns op args) => ((__kayo_req_lower_qual_call ns op args ctx)) | (KExpr.QualStruct en vn fs) => (do let __k_lv_24 ← (KayoLift.kLift (__kayo_fn_built_ty en e ctx)); (let ty := __k_lv_24; (do let __k_lv_27 ← (do let __k_tr_25 ← (do let __k_arg_26 ← (KayoLift.kLift (__kayo_fn_variant_fields (Option.some ty) en vn (ctx).env)); (__kayo_req_lower_field_inits fs __k_arg_26 ctx MaybeExpr.Absent ([] : List FieldExpr))); KayoBody.err __k_tr_25); (let __k_p1_30 := (__k_lv_27).1; let __k_p2_31 := (__k_lv_27).2; (let base := __k_p1_30; (let fields := __k_p2_31; (match base with | (MaybeExpr.Present _) => (pure (Except.error "unsupported:variant-spread")) | (MaybeExpr.Absent ) => (do let __k_arg_29 ← (do let __k_ca_28 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some ty) ctx)); pure (CoreExpr.Typed __k_ca_28 (Node.Variant en vn fields))); pure (Except.ok __k_arg_29))))))))) | (KExpr.Field base f) => (do let __k_lv_33 ← (do let __k_tr_32 ← ((__kayo_req_lower_expr base (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_32); (let lb := __k_lv_33; (pure (Except.ok (__kayo_fn_field_node f lb))))) | (KExpr.Index base idx) => ((__kayo_req_lower_index base idx ctx)) | (KExpr.Try inner) => ((__kayo_req_lower_try inner ctx)) | (KExpr.IsPat base pat) => (do let __k_lv_34 ← (KayoLift.kLift (__kayo_fn_infer base ctx)); (let sty := __k_lv_34; (do let __k_lv_36 ← (do let __k_tr_35 ← ((__kayo_req_lower_expr base (__kayo_fn_expecting ctx sty))); KayoBody.err __k_tr_35); (let lb := __k_lv_36; (do let __k_lv_38 ← (do let __k_tr_37 ← (KayoBody.lift (__kayo_fn_lower_pattern pat sty ctx)); KayoBody.err __k_tr_37); (let __k_p1_39 := (__k_lv_38).1; let __k_p2_40 := (__k_lv_38).2; (let lp := __k_p1_39; (pure (Except.ok (__kayo_fn_typed "Bool" (Node.Is lb lp))))))))))) | (KExpr.Neg (KExpr.IntLit n)) => (do let __k_arg_42 ← (do let __k_arg_41 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) n)); KayoLift.kLift (__kayo_checked_num_node (__kayo_fn_literal_ty (ctx).expected) __k_arg_41)); pure (Except.ok __k_arg_42)) | (KExpr.Neg x) => (do let __k_lv_44 ← (do let __k_tr_43 ← ((__kayo_req_lower_expr x ctx)); KayoBody.err __k_tr_43); (let lx := __k_lv_44; (do let __k_arg_47 ← (do let __k_ca_46 ← (do let __k_arg_45 ← (KayoLift.kLift (__kayo_fn_expected_or_inferred e ctx)); KayoBody.lift (__kayo_fn_expr_ty __k_arg_45 ctx)); pure (CoreExpr.Typed __k_ca_46 (Node.Unary "Neg" lx))); pure (Except.ok __k_arg_47)))) | (KExpr.Not x) => (do let __k_lv_49 ← (do let __k_tr_48 ← ((__kayo_req_lower_expr x (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_48); (let lx := __k_lv_49; (pure (Except.ok (__kayo_fn_typed "Bool" (Node.Unary "Not" lx)))))) | (KExpr.Add a b) => ((__kayo_req_lower_arith "Add" a b ctx)) | (KExpr.Sub a b) => ((__kayo_req_lower_arith "Sub" a b ctx)) | (KExpr.Mul a b) => ((__kayo_req_lower_arith "Mul" a b ctx)) | (KExpr.Div a b) => ((__kayo_req_lower_arith "Div" a b ctx)) | (KExpr.Rem a b) => ((__kayo_req_lower_arith "Rem" a b ctx)) | (KExpr.Shl a b) => ((__kayo_req_lower_arith "Shl" a b ctx)) | (KExpr.Shr a b) => ((__kayo_req_lower_arith "Shr" a b ctx)) | (KExpr.BitAnd a b) => ((__kayo_req_lower_arith "BitAnd" a b ctx)) | (KExpr.BitXor a b) => ((__kayo_req_lower_arith "BitXor" a b ctx)) | (KExpr.BitOr a b) => ((__kayo_req_lower_arith "BitOr" a b ctx)) | (KExpr.Concat a b) => ((__kayo_req_lower_concat e a b ctx)) | (KExpr.Eq a b) => ((__kayo_req_lower_compare "Eq" a b ctx)) | (KExpr.Ne a b) => ((__kayo_req_lower_compare "Ne" a b ctx)) | (KExpr.Lt a b) => ((__kayo_req_lower_compare "Lt" a b ctx)) | (KExpr.Le a b) => ((__kayo_req_lower_compare "Le" a b ctx)) | (KExpr.Gt a b) => ((__kayo_req_lower_compare "Gt" a b ctx)) | (KExpr.Ge a b) => ((__kayo_req_lower_compare "Ge" a b ctx)) | (KExpr.And a b) => ((__kayo_req_lower_logical "And" a b ctx)) | (KExpr.Or a b) => ((__kayo_req_lower_logical "Or" a b ctx)) | (KExpr.Implies a b) => ((__kayo_req_lower_logical "Implies" a b ctx)) | (KExpr.Pipe a (KExpr.QualCall ns op args)) => ((__kayo_req_lower_qual_call ns op (KayoConcat.kConcat [a] args) ctx)) | (KExpr.Pipe a (KExpr.Call name args)) => ((__kayo_req_lower_call name (KayoConcat.kConcat [a] args) ctx)) | (KExpr.Pipe a (KExpr.Var name)) => ((__kayo_req_lower_call name [a] ctx)) | (KExpr.Pipe a (KExpr.QualPath ns op)) => ((__kayo_req_lower_qual_call ns op [a] ctx)) | (KExpr.Pipe a (KExpr.Inst ts (KExpr.Call name args))) => ((__kayo_req_lower_inst ts (KExpr.Call name (KayoConcat.kConcat [a] args)) ctx)) | (KExpr.Pipe a (KExpr.Inst ts (KExpr.QualCall ns op args))) => ((__kayo_req_lower_inst ts (KExpr.QualCall ns op (KayoConcat.kConcat [a] args)) ctx)) | (KExpr.Pipe a (KExpr.Inst ts (KExpr.QualPath ns op))) => ((__kayo_req_lower_inst ts (KExpr.QualCall ns op [a]) ctx)) | (KExpr.Pipe a (KExpr.Turbofish n ts tail)) => ((__kayo_req_lower_expr (KExpr.Pipe a (__kayo_fn_turbofish_inst n ts tail)) ctx)) | (KExpr.Pipe _ _) => (pure (Except.error "unsupported:pipe-target")) | (KExpr.If (KCondExpr.Wrap «cond») then_b else_opt) => ((__kayo_req_lower_if e «cond» then_b else_opt ctx)) | (KExpr.Match (KCondExpr.Wrap scrut) arms) => ((__kayo_req_lower_match e scrut arms ctx)) | (KExpr.Let p ann rhs body) => (do let __k_lv_51 ← (do let __k_tr_50 ← ((__kayo_req_lower_let_head p ann rhs ctx)); KayoBody.err __k_tr_50); (let __k_p1_56 := (__k_lv_51).1; let __k_p2_57 := (__k_lv_51).2; (let lp := __k_p1_56; (let __k_p1_58 := (__k_p2_57).1; let __k_p2_59 := (__k_p2_57).2; (let let_ty := __k_p1_58; (let __k_p1_60 := (__k_p2_59).1; let __k_p2_61 := (__k_p2_59).2; (let lrhs := __k_p1_60; (let c1 := __k_p2_61; (do let __k_lv_53 ← (do let __k_tr_52 ← ((__kayo_req_lower_expr body c1)); KayoBody.err __k_tr_52); (let lb := __k_lv_53; (do let __k_arg_55 ← (do let __k_ca_54 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (CoreExpr.Typed __k_ca_54 (Node.Let lp let_ty lrhs lb))); pure (Except.ok __k_arg_55)))))))))))) | (KExpr.Forall v xs body) => ((__kayo_req_lower_quant true v xs body ctx)) | (KExpr.Exists v xs body) => ((__kayo_req_lower_quant false v xs body ctx)) | (KExpr.Lambda _ _) => (pure (Except.error "unsupported:lambda")) | (KExpr.MachineInit _ _) | (KExpr.MachineRun _ _) | (KExpr.MethodCall _ _ _) => (pure (Except.error "unsupported:machine-expr")) | (KExpr.Handle _ _) | (KExpr.HandleEffect _ _) => (pure (Except.error "unsupported:effect-handler"))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_field_inits (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : MaybeExpr) (acc : (List FieldExpr)) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String (MaybeExpr × (List FieldExpr))) :=
  KayoBody.finish ((match fs with | [] => (pure (Except.ok (base, acc))) | ((KFieldInit.Spread x) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr x (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_0); (let b := __k_lv_1; ((__kayo_req_lower_field_inits rest decls ctx (MaybeExpr.Present b) acc)))) | ((KFieldInit.Shorthand n) :: rest) => (do let __k_lv_5 ← (do let __k_tr_2 ← (do let __k_arg_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_find_field decls n)); pure (__kayo_fn_expecting ctx __k_arg_3)); (__kayo_req_lower_expr (KExpr.Var n) __k_arg_4)); KayoBody.err __k_tr_2); (let v := __k_lv_5; ((__kayo_req_lower_field_inits rest decls ctx base (acc ++ [(FieldExpr.Field n v)]))))) | ((KFieldInit.Init n x) :: rest) => (do let __k_lv_9 ← (do let __k_tr_6 ← (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_find_field decls n)); pure (__kayo_fn_expecting ctx __k_arg_7)); (__kayo_req_lower_expr x __k_arg_8)); KayoBody.err __k_tr_6); (let v := __k_lv_9; ((__kayo_req_lower_field_inits rest decls ctx base (acc ++ [(FieldExpr.Field n v)])))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String (MaybeExpr × (List FieldExpr)))) Except.error
def __kayo_body_lower_fold (args : (List KExpr)) (elem : KType) (acc : KType) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((match args with | (xs :: (z :: [(KExpr.Inst _ (KExpr.Lambda ps_l body))])) => (let __k_scrut_0 := (__kayo_fn_pat_list_vec ps_l); (match __k_scrut_0 with | ((KPat.Var a) :: [(KPat.Var v)]) => (do let __k_lv_4 ← (do let __k_tr_1 ← (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_ty_generic "List" [elem])); pure (__kayo_fn_expecting_ty ctx __k_arg_2)); (__kayo_req_lower_expr xs __k_arg_3)); KayoBody.err __k_tr_1); (let lxs := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_lower_expr z (__kayo_fn_expecting_ty ctx acc))); KayoBody.err __k_tr_5); (let lz := __k_lv_6; (do let __k_lv_7 ← (KayoLift.kLift (__kayo_fn_bind_fresh ctx a acc)); (let __k_p1_15 := (__k_lv_7).1; let __k_p2_16 := (__k_lv_7).2; (let aid := __k_p1_15; (let c1 := __k_p2_16; (do let __k_lv_8 ← (KayoLift.kLift (__kayo_fn_bind_fresh c1 v elem)); (let __k_p1_13 := (__k_lv_8).1; let __k_p2_14 := (__k_lv_8).2; (let vid := __k_p1_13; (let c2 := __k_p2_14; (do let __k_lv_10 ← (do let __k_tr_9 ← ((__kayo_req_lower_expr body (__kayo_fn_expecting_ty c2 acc))); KayoBody.err __k_tr_9); (let lb := __k_lv_10; (do let __k_arg_12 ← (do let __k_ca_11 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some acc) ctx)); pure (CoreExpr.Typed __k_ca_11 (Node.Fold lxs lz (VarId.Id aid) (VarId.Id vid) lb))); pure (Except.ok __k_arg_12)))))))))))))))) | _ => (pure (Except.error "unsupported:fold-lambda-pattern")))) | _ => (pure (Except.error "unsupported:fold-arguments"))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_generic_call (name : String) (args : (List KExpr)) (ts : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (pure (__kayo_fn_needed_m13lower_to_core (__kayo_fn_call_sig ((ctx).env).typing name) "type-mismatch")); KayoBody.err __k_tr_0); (let sig := __k_lv_1; (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_bind_args (sig).generics ts (KayoMap.empty : KayoMap String KType))); (let subst := __k_lv_2; (do let __k_lv_5 ← (do let __k_tr_3 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_tys_subst (sig).params subst)); (__kayo_req_lower_args args __k_arg_4 ctx)); KayoBody.err __k_tr_3); (let ls := __k_lv_5; (do let __k_lv_8 ← (do let __k_arg_7 ← (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_ty_subst (sig).ret subst)); pure (Option.some __k_arg_6)); KayoBody.lift (__kayo_fn_expr_ty __k_arg_7 ctx)); (let ret := __k_lv_8; (do let __k_scrut_13 ← (do let __k_fl_9 ← (pure ts); let __k_fi_10 ← (pure ([] : List CoreTy)); __k_fl_9.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_12 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some t) ctx)); pure (__fold_acc_0 ++ [__k_e_12])))) __k_fi_10); (match __k_scrut_13 with | (g :: gs) => (pure (Except.ok (CoreExpr.Typed ret (Node.CallInst name g gs ls)))) | [] => (pure (Except.ok (CoreExpr.Typed ret (Node.Call name ls)))))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_guarded (arms : (List KMatchArm)) (sref : CoreExpr) (sty : (Option KType)) (t : CoreTy) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_split_unguarded arms ([] : List KMatchArm))); (let __k_p1_12 := (__k_lv_0).1; let __k_p2_13 := (__k_lv_0).2; (let plain := __k_p1_12; (let rest := __k_p2_13; (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_lower_arms plain sty ctx)); KayoBody.err __k_tr_1); (let la := __k_lv_2; (match rest with | [] => (pure (Except.ok (CoreExpr.Typed t (Node.Match sref la)))) | ((KMatchArm.Arm p guard body) :: more) => (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_lower_guarded more sref sty t ctx)); KayoBody.err __k_tr_3); (let fall := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_lower_pattern p sty ctx)); KayoBody.err __k_tr_5); (let __k_p1_10 := (__k_lv_6).1; let __k_p2_11 := (__k_lv_6).2; (let lp := __k_p1_10; (let c1 := __k_p2_11; (do let __k_lv_9 ← (match guard with | (Option.some g) => (do let __k_tr_7 ← ((__kayo_req_lower_where g body fall t c1)); KayoBody.err __k_tr_7) | Option.none => (do let __k_tr_8 ← ((__kayo_req_lower_expr body c1)); KayoBody.err __k_tr_8)); (let lb := __k_lv_9; (pure (Except.ok (CoreExpr.Typed t (Node.Match sref (KayoConcat.kConcat la [(Arm.Case lp lb), (Arm.Case CorePat.Wild fall)])))))))))))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_if (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_expected_or_inferred e ctx)); pure (__kayo_fn_expecting ctx __k_arg_0)); (let c := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr «cond» (__kayo_fn_expecting_ty c KType.Bool))); KayoBody.err __k_tr_2); (let lc := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_block then_b c)); KayoBody.err __k_tr_4); (let lt := __k_lv_5; (do let __k_lv_7 ← (match else_opt with | (Option.some x) => (do let __k_tr_6 ← ((__kayo_req_lower_expr x c)); KayoBody.err __k_tr_6) | Option.none => (pure (__kayo_fn_typed "Unit" Node.Unit))); (let le := __k_lv_7; (do let __k_arg_9 ← (do let __k_ca_8 ← (KayoBody.lift (__kayo_fn_expr_ty (c).expected c)); pure (CoreExpr.Typed __k_ca_8 (Node.If lc lt le))); pure (Except.ok __k_arg_9)))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_index (base : KExpr) (idx : Int) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr base (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_0); (let lb := __k_lv_1; (do let __k_lv_3 ← (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_infer base ctx)); (match __k_scrut_2 with | (Option.some (KType.Tuple _ rest)) => (KayoLift.kLift (KayoInt.kAdd (1 : Int) (Int.ofNat (UInt64.ofNat ((__kayo_fn_type_list_vec rest)).length).toNat))) | _ => (pure (0 : Int)))); (let arity := __k_lv_3; (if (idx == (0 : Int)) then (pure (Except.ok (__kayo_fn_field_node "0" lb))) else (if (arity == (0 : Int)) then (pure (Except.error "untyped-tuple-index")) else (if (decide (idx >= arity)) then (pure (Except.error "tuple-index-out-of-range")) else (do let __k_if_5 ← (do let __k_cmp_4 ← (KayoLift.kLift (KayoInt.kSub arity (1 : Int))); pure (idx == __k_cmp_4)); if __k_if_5 then (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_ones idx lb)); pure (Except.ok __k_arg_6)) else (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_ones idx lb)); pure (__kayo_fn_field_node "0" __k_arg_7)); pure (Except.ok __k_arg_8)))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_inst (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((let __k_scrut_0 := (target, ts); (match __k_scrut_0 with | ((KExpr.Neg (KExpr.HexLit h)), [t]) => (do let __k_arg_3 ← (do let __k_arg_2 ← (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_hex_integer h)); KayoLift.kLift (KayoInt.kSub (0 : Int) __k_b_1)); KayoLift.kLift (__kayo_checked_num_node t __k_arg_2)); pure (Except.ok __k_arg_3)) | ((KExpr.IntLit _), [t]) | ((KExpr.HexLit _), [t]) | ((KExpr.FloatLit _), [t]) | ((KExpr.Neg _), [t]) | ((KExpr.Concat _ _), [t]) => ((__kayo_req_lower_expr target (__kayo_fn_expecting_ty ctx t))) | ((KExpr.List _), [t]) => (do let __k_arg_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_ty_generic "List" [t])); pure (__kayo_fn_expecting_ty ctx __k_arg_4)); (__kayo_req_lower_expr target __k_arg_5)) | ((KExpr.Try _), _) | ((KExpr.Lambda _ _), _) | ((KExpr.Call "undef" _), _) => ((__kayo_req_lower_expr target ctx)) | ((KExpr.Call name args), _) => ((__kayo_req_lower_generic_call name args ts ctx)) | ((KExpr.Var n), _) => (if (KayoMap.contains ((ctx).env).nat_bounds n) then (pure (Except.ok (__kayo_fn_typed "Int" (Node.ConstParam n)))) else ((__kayo_req_lower_expr target ctx))) | ((KExpr.QualCall "List" "fold" args), (elem :: [acc])) => ((__kayo_req_lower_fold args elem acc ctx)) | ((KExpr.QualCall ns op args), _) => (do let __k_scrut_7 ← (do let __k_t2_6 ← (KayoLift.kLift (__kayo_fn_collection_sig ns op (UInt64.ofNat (args).length))); pure ((__kayo_fn_qual_builtin ns op), __k_t2_6)); (match __k_scrut_7 with | ((Option.some bop), (Option.some sig)) => (do let __k_scrut_8 ← (KayoLift.kLift (__kayo_fn_pairs (sig).vars ts (KayoMap.empty : KayoMap String KType))); (match __k_scrut_8 with | (Option.some subst) => (do let __k_lv_11 ← (do let __k_tr_9 ← (do let __k_arg_10 ← (KayoLift.kLift (__kayo_fn_tys_subst (sig).params subst)); (__kayo_req_lower_args args __k_arg_10 ctx)); KayoBody.err __k_tr_9); (let ls := __k_lv_11; (do let __k_arg_15 ← (do let __k_ca_14 ← (do let __k_arg_13 ← (do let __k_arg_12 ← (KayoLift.kLift (__kayo_fn_ty_subst (sig).ret subst)); pure (Option.some __k_arg_12)); KayoBody.lift (__kayo_fn_expr_ty __k_arg_13 ctx)); pure (CoreExpr.Typed __k_ca_14 (Node.Builtin bop ls))); pure (Except.ok __k_arg_15)))) | Option.none => (pure (Except.error "type-mismatch")))) | _ => (do let __k_arg_17 ← (do let __k_arg_16 ← (KayoLift.kLift (__kayo_fn_ty_applied ns ts)); pure (__kayo_fn_expecting_ty ctx __k_arg_16)); (__kayo_req_lower_expr target __k_arg_17)))) | _ => (do let __k_arg_19 ← (do let __k_arg_18 ← (KayoLift.kLift (__kayo_fn_ty_applied ((__kayo_fn_inst_target target)).snd ts)); pure (__kayo_fn_expecting_ty ctx __k_arg_18)); (__kayo_req_lower_expr target __k_arg_19)))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_let_head (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String (CorePat × (CoreTy × (CoreExpr × LowerCtx)))) :=
  KayoBody.finish ((do let __k_lv_0 ← (match ann with | (Option.some t) => (pure (Option.some t)) | Option.none => (KayoLift.kLift (__kayo_fn_infer rhs ctx))); (let rhs_ty := __k_lv_0; (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_lower_expr rhs (__kayo_fn_expecting ctx rhs_ty))); KayoBody.err __k_tr_1); (let lrhs := __k_lv_2; (do let __k_lv_3 ← (match ann with | (Option.some t) => (KayoBody.lift (__kayo_fn_sig_ty t ((ctx).env).nat_bounds)) | Option.none => (pure (CoreTy.Atom "Unknown"))); (let let_ty := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_lower_pattern p rhs_ty ctx)); KayoBody.err __k_tr_4); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let lp := __k_p1_6; (let c1 := __k_p2_7; (pure (Except.ok (lp, (let_ty, (lrhs, c1))))))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String (CorePat × (CoreTy × (CoreExpr × LowerCtx))))) Except.error
def __kayo_body_lower_list (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_expected_or_inferred e ctx)); pure (__kayo_fn_expecting ctx __k_arg_0)); (let whole := __k_lv_1; (do let __k_lv_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_type_arg (whole).expected (0 : UInt64))); pure (__kayo_fn_expecting ctx __k_arg_2)); (let elem := __k_lv_3; (if (__kayo_fn_has_spread items) then ((__kayo_req_lower_list_spread items whole elem)) else (do let __k_lv_10 ← (do let __k_tr_4 ← (do let __k_arg_9 ← (do let __k_fl_5 ← (pure items); let __k_fi_6 ← (pure ([] : List KExpr)); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let el := __fold_el_1; (do let __k_e_8 ← (match el with | (KListElem.Expr x) | (KListElem.Spread x) => (pure x)); pure (__fold_acc_0 ++ [__k_e_8])))) __k_fi_6); (__kayo_req_lower_all __k_arg_9 elem)); KayoBody.err __k_tr_4); (let ls := __k_lv_10; (do let __k_arg_12 ← (do let __k_ca_11 ← (KayoBody.lift (__kayo_fn_expr_ty (whole).expected whole)); pure (CoreExpr.Typed __k_ca_11 (Node.List ls))); pure (Except.ok __k_arg_12))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_list_spread (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((match items with | [] => (do let __k_arg_1 ← (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_expr_ty (whole).expected whole)); pure (CoreExpr.Typed __k_ca_0 (Node.List ([] : List CoreExpr)))); pure (Except.ok __k_arg_1)) | [(KListElem.Spread x)] => ((__kayo_req_lower_expr x whole)) | ((KListElem.Spread x) :: rest) => (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr x whole)); KayoBody.err __k_tr_2); (let lx := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_list_spread rest whole elem)); KayoBody.err __k_tr_4); (let lr := __k_lv_5; (do let __k_arg_7 ← (do let __k_ca_6 ← (KayoBody.lift (__kayo_fn_expr_ty (whole).expected whole)); pure (CoreExpr.Typed __k_ca_6 (Node.Binary "Concat" "Concat" lx lr))); pure (Except.ok __k_arg_7)))))) | ((KListElem.Expr x) :: rest) => (do let __k_lv_9 ← (do let __k_tr_8 ← ((__kayo_req_lower_expr x elem)); KayoBody.err __k_tr_8); (let lx := __k_lv_9; (do let __k_lv_11 ← (do let __k_tr_10 ← ((__kayo_req_lower_list_spread rest whole elem)); KayoBody.err __k_tr_10); (let lr := __k_lv_11; (do let __k_arg_13 ← (do let __k_ca_12 ← (KayoBody.lift (__kayo_fn_expr_ty (whole).expected whole)); pure (CoreExpr.Typed __k_ca_12 (Node.Cons lx lr))); pure (Except.ok __k_arg_13))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_logical (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr a (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_0); (let la := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr b (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_2); (let lb := __k_lv_3; (pure (Except.ok (__kayo_fn_typed "Bool" (Node.Binary op "Logical" la lb)))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_match (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_expected_or_inferred e ctx)); pure (__kayo_fn_expecting ctx __k_arg_0)); (let c := __k_lv_1; (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_infer scrut c)); (let sty := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_lower_expr scrut (__kayo_fn_expecting c sty))); KayoBody.err __k_tr_3); (let ls := __k_lv_4; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_expr_ty (c).expected c)); (let t := __k_lv_5; (do let __k_if_6 ← (KayoLift.kLift (__kayo_fn_has_guard arms)); if __k_if_6 then (let sid := (c).next_id; (do let __k_lv_9 ← (do let __k_sf_8 ← (KayoLift.kLift (KayoInt.kAdd sid (1 : Int))); pure ({ c with next_id := __k_sf_8 } : LowerCtx)); (let c1 := __k_lv_9; (do let __k_lv_11 ← (do let __k_ca_10 ← (KayoBody.lift (__kayo_fn_expr_ty sty c)); pure (CoreExpr.Typed __k_ca_10 (Node.Var (VarId.Id sid)))); (let sref := __k_lv_11; (do let __k_lv_13 ← (do let __k_tr_12 ← ((__kayo_req_lower_guarded arms sref sty t c1)); KayoBody.err __k_tr_12); (let body := __k_lv_13; (pure (Except.ok (CoreExpr.Typed t (Node.Let (CorePat.Bind (VarId.Id sid)) (CoreTy.Atom "Unknown") ls body))))))))))) else (do let __k_lv_15 ← (do let __k_tr_14 ← ((__kayo_req_lower_arms arms sty c)); KayoBody.err __k_tr_14); (let la := __k_lv_15; (pure (Except.ok (CoreExpr.Typed t (Node.Match ls la))))))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_qual_call (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_if_0 ← (if (ns == "Option") then (pure (op == "Some")) else pure false); if __k_if_0 then (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_type_arg (ctx).expected (0 : UInt64))); (__kayo_req_lower_wrap "some" args __k_arg_1 ctx)) else (do let __k_if_2 ← (if (ns == "Result") then (pure (op == "Ok")) else pure false); if __k_if_2 then (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_type_arg (ctx).expected (0 : UInt64))); (__kayo_req_lower_wrap "ok" args __k_arg_3 ctx)) else (do let __k_if_4 ← (if (ns == "Result") then (pure (op == "Err")) else pure false); if __k_if_4 then (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_type_arg (ctx).expected (1 : UInt64))); (__kayo_req_lower_wrap "err" args __k_arg_5 ctx)) else (if (KayoMap.contains ((ctx).env).variants ns) then (do let __k_lv_6 ← (KayoLift.kLift (__kayo_fn_built_ty ns (KExpr.QualCall ns op args) ctx)); (let ty := __k_lv_6; (do let __k_lv_9 ← (do let __k_tr_7 ← (do let __k_arg_8 ← (KayoLift.kLift (__kayo_fn_variant_types_m13lower_to_core (Option.some ty) ns op (ctx).env)); (__kayo_req_lower_args args __k_arg_8 ctx)); KayoBody.err __k_tr_7); (let ls := __k_lv_9; (do let __k_arg_11 ← (do let __k_ca_10 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some ty) ctx)); pure (CoreExpr.Typed __k_ca_10 (Node.Ctor ns op ls))); pure (Except.ok __k_arg_11)))))) else (if (KayoSet.contains ((ctx).env).hooks ns) then (pure (Except.error "unsupported:hook-call")) else (do let __k_scrut_13 ← (do let __k_t2_12 ← (KayoLift.kLift (__kayo_fn_plain_op_sig ((ctx).env).typing ns op)); pure ((__kayo_fn_qual_builtin ns op), __k_t2_12)); (match __k_scrut_13 with | ((Option.some bop), (Option.some sig)) => (do let __k_lv_15 ← (do let __k_tr_14 ← ((__kayo_req_lower_args args (sig).params ctx)); KayoBody.err __k_tr_14); (let ls := __k_lv_15; (do let __k_arg_17 ← (do let __k_ca_16 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some (sig).ret) ctx)); pure (CoreExpr.Typed __k_ca_16 (Node.Builtin bop ls))); pure (Except.ok __k_arg_17)))) | _ => (pure (Except.error (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "unsupported:qualcall:" ns) "::") op)))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_quant (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((let __k_scrut_0 := (KayoMap.get (ctx).vars xs); (match __k_scrut_0 with | (Option.some lid) => (do let __k_lv_3 ← (do let __k_arg_2 ← (do let __k_tr_1 ← (KayoLift.kLift (__kayo_fn_domain_type ((ctx).env).typing xs)); KayoBody.err __k_tr_1); KayoLift.kLift (__kayo_fn_bind_fresh ctx v __k_arg_2)); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let vid := __k_p1_6; (let c1 := __k_p2_7; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_expr body (__kayo_fn_expecting_ty c1 KType.Bool))); KayoBody.err __k_tr_4); (let lb := __k_lv_5; (pure (Except.ok (__kayo_fn_typed "Bool" (Node.Quant (__kayo_fn_bool_name universal) (VarId.Id vid) (VarId.Id lid) lb)))))))))) | Option.none => (pure (Except.error (KayoConcat.kConcat "unsupported:quantifier-domain:" xs))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_try (inner : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_infer inner ctx)); (let it := __k_lv_0; (do let __k_lv_1 ← (match it with | (Option.some (KType.Generic "Option" _)) => (pure "Option") | (Option.some (KType.Generic "Result" _)) => (pure "Result") | _ => (pure "")); (let kind := __k_lv_1; (if (kind == "") then (pure (Except.error "untyped-try-operand")) else (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr inner (__kayo_fn_expecting ctx it))); KayoBody.err __k_tr_2); (let li := __k_lv_3; (do let __k_arg_6 ← (do let __k_ca_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_type_arg it (0 : UInt64))); KayoBody.lift (__kayo_fn_expr_ty __k_arg_4 ctx)); pure (CoreExpr.Typed __k_ca_5 (Node.Try kind li))); pure (Except.ok __k_arg_6))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_tuple_expr (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok (__kayo_fn_typed "Unit" Node.Unit))) | [x] => (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); pure (__kayo_fn_expecting ctx __k_arg_0)); (__kayo_req_lower_expr x __k_arg_1)) | (x :: rest) => (do let __k_lv_5 ← (do let __k_tr_2 ← (do let __k_arg_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); pure (__kayo_fn_expecting ctx __k_arg_3)); (__kayo_req_lower_expr x __k_arg_4)); KayoBody.err __k_tr_2); (let a := __k_lv_5; (do let __k_lv_8 ← (do let __k_tr_6 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_tail_tys tys)); (__kayo_req_lower_tuple_expr rest __k_arg_7 ctx)); KayoBody.err __k_tr_6); (let b := __k_lv_8; (pure (Except.ok (__kayo_fn_typed "Unknown" (Node.Pair a b))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_where (b : KBlock) (body : KExpr) (fall : CoreExpr) (t : CoreTy) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((match b with | (KBlock.Empty ) => ((__kayo_req_lower_expr body ctx)) | (KBlock.Tail e) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr e (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_0); (let le := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr body ctx)); KayoBody.err __k_tr_2); (let lb := __k_lv_3; (pure (Except.ok (CoreExpr.Typed t (Node.Let CorePat.Wild (CoreTy.Atom "Unknown") le lb)))))))) | (KBlock.ExprSeq e rest) | (KBlock.StmtSeq (KStmt.Expr e) rest) | (KBlock.StmtSeq (KStmt.Discard e) rest) => (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_expr e (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_4); (let le := __k_lv_5; (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_lower_where rest body fall t ctx)); KayoBody.err __k_tr_6); (let lr := __k_lv_7; (pure (Except.ok (CoreExpr.Typed t (Node.Let CorePat.Wild (CoreTy.Atom "Unknown") le lr)))))))) | (KBlock.StmtSeq (KStmt.Requires c) rest) => (do let __k_lv_9 ← (do let __k_tr_8 ← ((__kayo_req_lower_expr c (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_8); (let lc := __k_lv_9; (do let __k_lv_11 ← (do let __k_tr_10 ← ((__kayo_req_lower_where rest body fall t ctx)); KayoBody.err __k_tr_10); (let lr := __k_lv_11; (pure (Except.ok (CoreExpr.Typed t (Node.If lc lr fall)))))))) | (KBlock.StmtSeq (KStmt.Let p Option.none rhs) rest) => (do let __k_lv_13 ← (do let __k_tr_12 ← ((__kayo_req_lower_let_head p Option.none rhs ctx)); KayoBody.err __k_tr_12); (let __k_p1_16 := (__k_lv_13).1; let __k_p2_17 := (__k_lv_13).2; (let lp := __k_p1_16; (let __k_p1_18 := (__k_p2_17).1; let __k_p2_19 := (__k_p2_17).2; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (let lrhs := __k_p1_20; (let c1 := __k_p2_21; (do let __k_lv_15 ← (do let __k_tr_14 ← ((__kayo_req_lower_where rest body fall t c1)); KayoBody.err __k_tr_14); (let lr := __k_lv_15; (pure (Except.ok (CoreExpr.Typed t (Node.Match lrhs [(Arm.Case lp lr), (Arm.Case CorePat.Wild fall)]))))))))))))) | (KBlock.StmtSeq (KStmt.Let p ann rhs) rest) => (let sid := (ctx).next_id; (do let __k_lv_26 ← (do let __k_tr_23 ← (do let __k_arg_25 ← (do let __k_sf_24 ← (KayoLift.kLift (KayoInt.kAdd sid (1 : Int))); pure ({ ctx with next_id := __k_sf_24 } : LowerCtx)); (__kayo_req_lower_let_head p ann rhs __k_arg_25)); KayoBody.err __k_tr_23); (let __k_p1_32 := (__k_lv_26).1; let __k_p2_33 := (__k_lv_26).2; (let lp := __k_p1_32; (let __k_p1_34 := (__k_p2_33).1; let __k_p2_35 := (__k_p2_33).2; (let let_ty := __k_p1_34; (let __k_p1_36 := (__k_p2_35).1; let __k_p2_37 := (__k_p2_35).2; (let lrhs := __k_p1_36; (let c1 := __k_p2_37; (do let __k_lv_28 ← (do let __k_tr_27 ← ((__kayo_req_lower_where rest body fall t c1)); KayoBody.err __k_tr_27); (let lr := __k_lv_28; (do let __k_lv_30 ← (do let __k_ca_29 ← (KayoBody.lift (__kayo_fn_expr_ty ann ctx)); pure (CoreExpr.Typed __k_ca_29 (Node.Var (VarId.Id sid)))); (let sref := __k_lv_30; (let body_x := (CoreExpr.Typed t (Node.Match sref [(Arm.Case lp lr), (Arm.Case CorePat.Wild fall)])); (pure (Except.ok (CoreExpr.Typed t (Node.Let (CorePat.Bind (VarId.Id sid)) let_ty lrhs body_x)))))))))))))))))) | (KBlock.StmtSeq (KStmt.Emit _) _) => (pure (Except.error "unsupported:emit"))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def __kayo_body_lower_wrap (tag : String) (args : (List KExpr)) (inner : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String CoreExpr) :=
  KayoBody.finish ((match args with | [x] => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr x (__kayo_fn_expecting ctx inner))); KayoBody.err __k_tr_0); (let lx := __k_lv_1; (do let __k_arg_3 ← (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (CoreExpr.Typed __k_ca_2 (__kayo_fn_wrap_node tag lx))); pure (Except.ok __k_arg_3)))) | _ => (pure (Except.error (KayoConcat.kConcat (KayoConcat.kConcat "invalid-" tag) "-arity")))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String CoreExpr)) Except.error
def kayo_lower_all_body : kayo_lower_allIn → KayoBody kayo_lower_allIn kayo_lower_allOut Empty kayo_lower_allOut
  | .call_lower_all xs ctx => do let v ← __kayo_body_lower_all xs ctx; pure (.ret_lower_all v)
  | .call_lower_args xs tys ctx => do let v ← __kayo_body_lower_args xs tys ctx; pure (.ret_lower_args v)
  | .call_lower_arith op a b ctx => do let v ← __kayo_body_lower_arith op a b ctx; pure (.ret_lower_arith v)
  | .call_lower_arms arms sty ctx => do let v ← __kayo_body_lower_arms arms sty ctx; pure (.ret_lower_arms v)
  | .call_lower_block b ctx => do let v ← __kayo_body_lower_block b ctx; pure (.ret_lower_block v)
  | .call_lower_call name args ctx => do let v ← __kayo_body_lower_call name args ctx; pure (.ret_lower_call v)
  | .call_lower_compare op a b ctx => do let v ← __kayo_body_lower_compare op a b ctx; pure (.ret_lower_compare v)
  | .call_lower_concat e a b ctx => do let v ← __kayo_body_lower_concat e a b ctx; pure (.ret_lower_concat v)
  | .call_lower_expr e ctx => do let v ← __kayo_body_lower_expr e ctx; pure (.ret_lower_expr v)
  | .call_lower_field_inits fs decls ctx base acc => do let v ← __kayo_body_lower_field_inits fs decls ctx base acc; pure (.ret_lower_field_inits v)
  | .call_lower_fold args elem acc ctx => do let v ← __kayo_body_lower_fold args elem acc ctx; pure (.ret_lower_fold v)
  | .call_lower_generic_call name args ts ctx => do let v ← __kayo_body_lower_generic_call name args ts ctx; pure (.ret_lower_generic_call v)
  | .call_lower_guarded arms sref sty t ctx => do let v ← __kayo_body_lower_guarded arms sref sty t ctx; pure (.ret_lower_guarded v)
  | .call_lower_if e «cond» then_b else_opt ctx => do let v ← __kayo_body_lower_if e «cond» then_b else_opt ctx; pure (.ret_lower_if v)
  | .call_lower_index base idx ctx => do let v ← __kayo_body_lower_index base idx ctx; pure (.ret_lower_index v)
  | .call_lower_inst ts target ctx => do let v ← __kayo_body_lower_inst ts target ctx; pure (.ret_lower_inst v)
  | .call_lower_let_head p ann rhs ctx => do let v ← __kayo_body_lower_let_head p ann rhs ctx; pure (.ret_lower_let_head v)
  | .call_lower_list e items ctx => do let v ← __kayo_body_lower_list e items ctx; pure (.ret_lower_list v)
  | .call_lower_list_spread items whole elem => do let v ← __kayo_body_lower_list_spread items whole elem; pure (.ret_lower_list_spread v)
  | .call_lower_logical op a b ctx => do let v ← __kayo_body_lower_logical op a b ctx; pure (.ret_lower_logical v)
  | .call_lower_match e scrut arms ctx => do let v ← __kayo_body_lower_match e scrut arms ctx; pure (.ret_lower_match v)
  | .call_lower_qual_call ns op args ctx => do let v ← __kayo_body_lower_qual_call ns op args ctx; pure (.ret_lower_qual_call v)
  | .call_lower_quant universal v xs body ctx => do let v ← __kayo_body_lower_quant universal v xs body ctx; pure (.ret_lower_quant v)
  | .call_lower_try inner ctx => do let v ← __kayo_body_lower_try inner ctx; pure (.ret_lower_try v)
  | .call_lower_tuple_expr xs tys ctx => do let v ← __kayo_body_lower_tuple_expr xs tys ctx; pure (.ret_lower_tuple_expr v)
  | .call_lower_where b body fall t ctx => do let v ← __kayo_body_lower_where b body fall t ctx; pure (.ret_lower_where v)
  | .call_lower_wrap tag args inner ctx => do let v ← __kayo_body_lower_wrap tag args inner ctx; pure (.ret_lower_wrap v)
def kayo_lower_all_step (r : kayo_lower_allIn → Outcome kayo_lower_allOut) (s : kayo_lower_allIn) := (kayo_lower_all_body s).run r
theorem kayo_lower_all_fuel_mono : FuelMono (runFuel kayo_lower_all_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_all_body)
theorem kayo_lower_all_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (xs : (List KExpr)) (ctx : LowerCtx) :
    kayo_lower_all_step __r (.call_lower_all xs ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_all xs ctx; pure (.ret_lower_all v)) __r := rfl
abbrev kayo_lower_argsIn := kayo_lower_allIn
abbrev kayo_lower_argsOut := kayo_lower_allOut
abbrev kayo_lower_args_step := kayo_lower_all_step
theorem kayo_lower_args_fuel_mono : FuelMono (runFuel kayo_lower_args_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_args_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    kayo_lower_args_step __r (.call_lower_args xs tys ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_args xs tys ctx; pure (.ret_lower_args v)) __r := rfl
abbrev kayo_lower_arithIn := kayo_lower_allIn
abbrev kayo_lower_arithOut := kayo_lower_allOut
abbrev kayo_lower_arith_step := kayo_lower_all_step
theorem kayo_lower_arith_fuel_mono : FuelMono (runFuel kayo_lower_arith_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_arith_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    kayo_lower_arith_step __r (.call_lower_arith op a b ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_arith op a b ctx; pure (.ret_lower_arith v)) __r := rfl
abbrev kayo_lower_armsIn := kayo_lower_allIn
abbrev kayo_lower_armsOut := kayo_lower_allOut
abbrev kayo_lower_arms_step := kayo_lower_all_step
theorem kayo_lower_arms_fuel_mono : FuelMono (runFuel kayo_lower_arms_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_arms_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) :
    kayo_lower_arms_step __r (.call_lower_arms arms sty ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_arms arms sty ctx; pure (.ret_lower_arms v)) __r := rfl
abbrev kayo_lower_blockIn := kayo_lower_allIn
abbrev kayo_lower_blockOut := kayo_lower_allOut
abbrev kayo_lower_block_step := kayo_lower_all_step
theorem kayo_lower_block_fuel_mono : FuelMono (runFuel kayo_lower_block_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_block_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (b : KBlock) (ctx : LowerCtx) :
    kayo_lower_block_step __r (.call_lower_block b ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_block b ctx; pure (.ret_lower_block v)) __r := rfl
abbrev kayo_lower_callIn := kayo_lower_allIn
abbrev kayo_lower_callOut := kayo_lower_allOut
abbrev kayo_lower_call_step := kayo_lower_all_step
theorem kayo_lower_call_fuel_mono : FuelMono (runFuel kayo_lower_call_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_call_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (name : String) (args : (List KExpr)) (ctx : LowerCtx) :
    kayo_lower_call_step __r (.call_lower_call name args ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_call name args ctx; pure (.ret_lower_call v)) __r := rfl
abbrev kayo_lower_compareIn := kayo_lower_allIn
abbrev kayo_lower_compareOut := kayo_lower_allOut
abbrev kayo_lower_compare_step := kayo_lower_all_step
theorem kayo_lower_compare_fuel_mono : FuelMono (runFuel kayo_lower_compare_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_compare_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    kayo_lower_compare_step __r (.call_lower_compare op a b ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_compare op a b ctx; pure (.ret_lower_compare v)) __r := rfl
abbrev kayo_lower_concatIn := kayo_lower_allIn
abbrev kayo_lower_concatOut := kayo_lower_allOut
abbrev kayo_lower_concat_step := kayo_lower_all_step
theorem kayo_lower_concat_fuel_mono : FuelMono (runFuel kayo_lower_concat_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_concat_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    kayo_lower_concat_step __r (.call_lower_concat e a b ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_concat e a b ctx; pure (.ret_lower_concat v)) __r := rfl
abbrev kayo_lower_exprIn := kayo_lower_allIn
abbrev kayo_lower_exprOut := kayo_lower_allOut
abbrev kayo_lower_expr_step := kayo_lower_all_step
theorem kayo_lower_expr_fuel_mono : FuelMono (runFuel kayo_lower_expr_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_expr_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (e : KExpr) (ctx : LowerCtx) :
    kayo_lower_expr_step __r (.call_lower_expr e ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_expr e ctx; pure (.ret_lower_expr v)) __r := rfl
abbrev kayo_lower_field_initsIn := kayo_lower_allIn
abbrev kayo_lower_field_initsOut := kayo_lower_allOut
abbrev kayo_lower_field_inits_step := kayo_lower_all_step
theorem kayo_lower_field_inits_fuel_mono : FuelMono (runFuel kayo_lower_field_inits_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_field_inits_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : MaybeExpr) (acc : (List FieldExpr)) :
    kayo_lower_field_inits_step __r (.call_lower_field_inits fs decls ctx base acc) =
      KayoProg.run (do let v ← __kayo_body_lower_field_inits fs decls ctx base acc; pure (.ret_lower_field_inits v)) __r := rfl
abbrev kayo_lower_foldIn := kayo_lower_allIn
abbrev kayo_lower_foldOut := kayo_lower_allOut
abbrev kayo_lower_fold_step := kayo_lower_all_step
theorem kayo_lower_fold_fuel_mono : FuelMono (runFuel kayo_lower_fold_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_fold_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (args : (List KExpr)) (elem : KType) (acc : KType) (ctx : LowerCtx) :
    kayo_lower_fold_step __r (.call_lower_fold args elem acc ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_fold args elem acc ctx; pure (.ret_lower_fold v)) __r := rfl
abbrev kayo_lower_generic_callIn := kayo_lower_allIn
abbrev kayo_lower_generic_callOut := kayo_lower_allOut
abbrev kayo_lower_generic_call_step := kayo_lower_all_step
theorem kayo_lower_generic_call_fuel_mono : FuelMono (runFuel kayo_lower_generic_call_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_generic_call_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (name : String) (args : (List KExpr)) (ts : (List KType)) (ctx : LowerCtx) :
    kayo_lower_generic_call_step __r (.call_lower_generic_call name args ts ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_generic_call name args ts ctx; pure (.ret_lower_generic_call v)) __r := rfl
abbrev kayo_lower_guardedIn := kayo_lower_allIn
abbrev kayo_lower_guardedOut := kayo_lower_allOut
abbrev kayo_lower_guarded_step := kayo_lower_all_step
theorem kayo_lower_guarded_fuel_mono : FuelMono (runFuel kayo_lower_guarded_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_guarded_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (arms : (List KMatchArm)) (sref : CoreExpr) (sty : (Option KType)) (t : CoreTy) (ctx : LowerCtx) :
    kayo_lower_guarded_step __r (.call_lower_guarded arms sref sty t ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_guarded arms sref sty t ctx; pure (.ret_lower_guarded v)) __r := rfl
abbrev kayo_lower_ifIn := kayo_lower_allIn
abbrev kayo_lower_ifOut := kayo_lower_allOut
abbrev kayo_lower_if_step := kayo_lower_all_step
theorem kayo_lower_if_fuel_mono : FuelMono (runFuel kayo_lower_if_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_if_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) :
    kayo_lower_if_step __r (.call_lower_if e «cond» then_b else_opt ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_if e «cond» then_b else_opt ctx; pure (.ret_lower_if v)) __r := rfl
abbrev kayo_lower_indexIn := kayo_lower_allIn
abbrev kayo_lower_indexOut := kayo_lower_allOut
abbrev kayo_lower_index_step := kayo_lower_all_step
theorem kayo_lower_index_fuel_mono : FuelMono (runFuel kayo_lower_index_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_index_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (base : KExpr) (idx : Int) (ctx : LowerCtx) :
    kayo_lower_index_step __r (.call_lower_index base idx ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_index base idx ctx; pure (.ret_lower_index v)) __r := rfl
abbrev kayo_lower_instIn := kayo_lower_allIn
abbrev kayo_lower_instOut := kayo_lower_allOut
abbrev kayo_lower_inst_step := kayo_lower_all_step
theorem kayo_lower_inst_fuel_mono : FuelMono (runFuel kayo_lower_inst_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_inst_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) :
    kayo_lower_inst_step __r (.call_lower_inst ts target ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_inst ts target ctx; pure (.ret_lower_inst v)) __r := rfl
abbrev kayo_lower_let_headIn := kayo_lower_allIn
abbrev kayo_lower_let_headOut := kayo_lower_allOut
abbrev kayo_lower_let_head_step := kayo_lower_all_step
theorem kayo_lower_let_head_fuel_mono : FuelMono (runFuel kayo_lower_let_head_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_let_head_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) :
    kayo_lower_let_head_step __r (.call_lower_let_head p ann rhs ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_let_head p ann rhs ctx; pure (.ret_lower_let_head v)) __r := rfl
abbrev kayo_lower_listIn := kayo_lower_allIn
abbrev kayo_lower_listOut := kayo_lower_allOut
abbrev kayo_lower_list_step := kayo_lower_all_step
theorem kayo_lower_list_fuel_mono : FuelMono (runFuel kayo_lower_list_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_list_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) :
    kayo_lower_list_step __r (.call_lower_list e items ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_list e items ctx; pure (.ret_lower_list v)) __r := rfl
abbrev kayo_lower_list_spreadIn := kayo_lower_allIn
abbrev kayo_lower_list_spreadOut := kayo_lower_allOut
abbrev kayo_lower_list_spread_step := kayo_lower_all_step
theorem kayo_lower_list_spread_fuel_mono : FuelMono (runFuel kayo_lower_list_spread_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_list_spread_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) :
    kayo_lower_list_spread_step __r (.call_lower_list_spread items whole elem) =
      KayoProg.run (do let v ← __kayo_body_lower_list_spread items whole elem; pure (.ret_lower_list_spread v)) __r := rfl
abbrev kayo_lower_logicalIn := kayo_lower_allIn
abbrev kayo_lower_logicalOut := kayo_lower_allOut
abbrev kayo_lower_logical_step := kayo_lower_all_step
theorem kayo_lower_logical_fuel_mono : FuelMono (runFuel kayo_lower_logical_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_logical_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    kayo_lower_logical_step __r (.call_lower_logical op a b ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_logical op a b ctx; pure (.ret_lower_logical v)) __r := rfl
abbrev kayo_lower_matchIn := kayo_lower_allIn
abbrev kayo_lower_matchOut := kayo_lower_allOut
abbrev kayo_lower_match_step := kayo_lower_all_step
theorem kayo_lower_match_fuel_mono : FuelMono (runFuel kayo_lower_match_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_match_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) :
    kayo_lower_match_step __r (.call_lower_match e scrut arms ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_match e scrut arms ctx; pure (.ret_lower_match v)) __r := rfl
abbrev kayo_lower_qual_callIn := kayo_lower_allIn
abbrev kayo_lower_qual_callOut := kayo_lower_allOut
abbrev kayo_lower_qual_call_step := kayo_lower_all_step
theorem kayo_lower_qual_call_fuel_mono : FuelMono (runFuel kayo_lower_qual_call_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_qual_call_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) :
    kayo_lower_qual_call_step __r (.call_lower_qual_call ns op args ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_qual_call ns op args ctx; pure (.ret_lower_qual_call v)) __r := rfl
abbrev kayo_lower_quantIn := kayo_lower_allIn
abbrev kayo_lower_quantOut := kayo_lower_allOut
abbrev kayo_lower_quant_step := kayo_lower_all_step
theorem kayo_lower_quant_fuel_mono : FuelMono (runFuel kayo_lower_quant_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_quant_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) :
    kayo_lower_quant_step __r (.call_lower_quant universal v xs body ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_quant universal v xs body ctx; pure (.ret_lower_quant v)) __r := rfl
abbrev kayo_lower_tryIn := kayo_lower_allIn
abbrev kayo_lower_tryOut := kayo_lower_allOut
abbrev kayo_lower_try_step := kayo_lower_all_step
theorem kayo_lower_try_fuel_mono : FuelMono (runFuel kayo_lower_try_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_try_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (inner : KExpr) (ctx : LowerCtx) :
    kayo_lower_try_step __r (.call_lower_try inner ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_try inner ctx; pure (.ret_lower_try v)) __r := rfl
abbrev kayo_lower_tuple_exprIn := kayo_lower_allIn
abbrev kayo_lower_tuple_exprOut := kayo_lower_allOut
abbrev kayo_lower_tuple_expr_step := kayo_lower_all_step
theorem kayo_lower_tuple_expr_fuel_mono : FuelMono (runFuel kayo_lower_tuple_expr_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_tuple_expr_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) :
    kayo_lower_tuple_expr_step __r (.call_lower_tuple_expr xs tys ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_tuple_expr xs tys ctx; pure (.ret_lower_tuple_expr v)) __r := rfl
abbrev kayo_lower_whereIn := kayo_lower_allIn
abbrev kayo_lower_whereOut := kayo_lower_allOut
abbrev kayo_lower_where_step := kayo_lower_all_step
theorem kayo_lower_where_fuel_mono : FuelMono (runFuel kayo_lower_where_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_where_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (b : KBlock) (body : KExpr) (fall : CoreExpr) (t : CoreTy) (ctx : LowerCtx) :
    kayo_lower_where_step __r (.call_lower_where b body fall t ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_where b body fall t ctx; pure (.ret_lower_where v)) __r := rfl
abbrev kayo_lower_wrapIn := kayo_lower_allIn
abbrev kayo_lower_wrapOut := kayo_lower_allOut
abbrev kayo_lower_wrap_step := kayo_lower_all_step
theorem kayo_lower_wrap_fuel_mono : FuelMono (runFuel kayo_lower_wrap_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_wrap_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (tag : String) (args : (List KExpr)) (inner : (Option KType)) (ctx : LowerCtx) :
    kayo_lower_wrap_step __r (.call_lower_wrap tag args inner ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_wrap tag args inner ctx; pure (.ret_lower_wrap v)) __r := rfl
def __kayo_fn_lower_all_fuel (fuel : Nat) (xs : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String (List CoreExpr)) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_all xs ctx) with
  | .ret_lower_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_all := @__kayo_fn_lower_all_fuel
def __kayo_fn_lower_all (xs : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String (List CoreExpr)) := __kayo_fn_lower_all_fuel defaultFuel xs ctx
def __kayo_fn_lower_args_fuel (fuel : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : Outcome (Except String (List CoreExpr)) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_args xs tys ctx) with
  | .ret_lower_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_args := @__kayo_fn_lower_args_fuel
def __kayo_fn_lower_args (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : Outcome (Except String (List CoreExpr)) := __kayo_fn_lower_args_fuel defaultFuel xs tys ctx
def __kayo_fn_lower_arith_fuel (fuel : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_arith op a b ctx) with
  | .ret_lower_arith v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_arith := @__kayo_fn_lower_arith_fuel
def __kayo_fn_lower_arith (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_arith_fuel defaultFuel op a b ctx
def __kayo_fn_lower_arms_fuel (fuel : Nat) (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) : Outcome (Except String (List Arm)) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_arms arms sty ctx) with
  | .ret_lower_arms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_arms := @__kayo_fn_lower_arms_fuel
def __kayo_fn_lower_arms (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) : Outcome (Except String (List Arm)) := __kayo_fn_lower_arms_fuel defaultFuel arms sty ctx
def __kayo_fn_lower_block_fuel (fuel : Nat) (b : KBlock) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_block b ctx) with
  | .ret_lower_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_block := @__kayo_fn_lower_block_fuel
def __kayo_fn_lower_block (b : KBlock) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_block_fuel defaultFuel b ctx
def __kayo_fn_lower_call_fuel (fuel : Nat) (name : String) (args : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_call name args ctx) with
  | .ret_lower_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_call := @__kayo_fn_lower_call_fuel
def __kayo_fn_lower_call (name : String) (args : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_call_fuel defaultFuel name args ctx
def __kayo_fn_lower_compare_fuel (fuel : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_compare op a b ctx) with
  | .ret_lower_compare v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_compare := @__kayo_fn_lower_compare_fuel
def __kayo_fn_lower_compare (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_compare_fuel defaultFuel op a b ctx
def __kayo_fn_lower_concat_fuel (fuel : Nat) (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_concat e a b ctx) with
  | .ret_lower_concat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_concat := @__kayo_fn_lower_concat_fuel
def __kayo_fn_lower_concat (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_concat_fuel defaultFuel e a b ctx
def __kayo_fn_lower_expr_fuel (fuel : Nat) (e : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_expr e ctx) with
  | .ret_lower_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_expr := @__kayo_fn_lower_expr_fuel
def __kayo_fn_lower_expr (e : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_expr_fuel defaultFuel e ctx
def __kayo_fn_lower_field_inits_fuel (fuel : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : MaybeExpr) (acc : (List FieldExpr)) : Outcome (Except String (MaybeExpr × (List FieldExpr))) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_field_inits fs decls ctx base acc) with
  | .ret_lower_field_inits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_field_inits := @__kayo_fn_lower_field_inits_fuel
def __kayo_fn_lower_field_inits (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : MaybeExpr) (acc : (List FieldExpr)) : Outcome (Except String (MaybeExpr × (List FieldExpr))) := __kayo_fn_lower_field_inits_fuel defaultFuel fs decls ctx base acc
def __kayo_fn_lower_fold_fuel (fuel : Nat) (args : (List KExpr)) (elem : KType) (acc : KType) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_fold args elem acc ctx) with
  | .ret_lower_fold v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_fold := @__kayo_fn_lower_fold_fuel
def __kayo_fn_lower_fold (args : (List KExpr)) (elem : KType) (acc : KType) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_fold_fuel defaultFuel args elem acc ctx
def __kayo_fn_lower_generic_call_fuel (fuel : Nat) (name : String) (args : (List KExpr)) (ts : (List KType)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_generic_call name args ts ctx) with
  | .ret_lower_generic_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_generic_call := @__kayo_fn_lower_generic_call_fuel
def __kayo_fn_lower_generic_call (name : String) (args : (List KExpr)) (ts : (List KType)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_generic_call_fuel defaultFuel name args ts ctx
def __kayo_fn_lower_guarded_fuel (fuel : Nat) (arms : (List KMatchArm)) (sref : CoreExpr) (sty : (Option KType)) (t : CoreTy) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_guarded arms sref sty t ctx) with
  | .ret_lower_guarded v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_guarded := @__kayo_fn_lower_guarded_fuel
def __kayo_fn_lower_guarded (arms : (List KMatchArm)) (sref : CoreExpr) (sty : (Option KType)) (t : CoreTy) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_guarded_fuel defaultFuel arms sref sty t ctx
def __kayo_fn_lower_if_fuel (fuel : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_if e «cond» then_b else_opt ctx) with
  | .ret_lower_if v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_if := @__kayo_fn_lower_if_fuel
def __kayo_fn_lower_if (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_if_fuel defaultFuel e «cond» then_b else_opt ctx
def __kayo_fn_lower_index_fuel (fuel : Nat) (base : KExpr) (idx : Int) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_index base idx ctx) with
  | .ret_lower_index v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_index := @__kayo_fn_lower_index_fuel
def __kayo_fn_lower_index (base : KExpr) (idx : Int) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_index_fuel defaultFuel base idx ctx
def __kayo_fn_lower_inst_fuel (fuel : Nat) (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_inst ts target ctx) with
  | .ret_lower_inst v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_inst := @__kayo_fn_lower_inst_fuel
def __kayo_fn_lower_inst (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_inst_fuel defaultFuel ts target ctx
def __kayo_fn_lower_let_head_fuel (fuel : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) : Outcome (Except String (CorePat × (CoreTy × (CoreExpr × LowerCtx)))) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_let_head p ann rhs ctx) with
  | .ret_lower_let_head v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_let_head := @__kayo_fn_lower_let_head_fuel
def __kayo_fn_lower_let_head (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) : Outcome (Except String (CorePat × (CoreTy × (CoreExpr × LowerCtx)))) := __kayo_fn_lower_let_head_fuel defaultFuel p ann rhs ctx
def __kayo_fn_lower_list_fuel (fuel : Nat) (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_list e items ctx) with
  | .ret_lower_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_list := @__kayo_fn_lower_list_fuel
def __kayo_fn_lower_list (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_list_fuel defaultFuel e items ctx
def __kayo_fn_lower_list_spread_fuel (fuel : Nat) (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_list_spread items whole elem) with
  | .ret_lower_list_spread v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_list_spread := @__kayo_fn_lower_list_spread_fuel
def __kayo_fn_lower_list_spread (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_list_spread_fuel defaultFuel items whole elem
def __kayo_fn_lower_logical_fuel (fuel : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_logical op a b ctx) with
  | .ret_lower_logical v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_logical := @__kayo_fn_lower_logical_fuel
def __kayo_fn_lower_logical (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_logical_fuel defaultFuel op a b ctx
def __kayo_fn_lower_match_fuel (fuel : Nat) (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_match e scrut arms ctx) with
  | .ret_lower_match v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_match := @__kayo_fn_lower_match_fuel
def __kayo_fn_lower_match (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_match_fuel defaultFuel e scrut arms ctx
def __kayo_fn_lower_qual_call_fuel (fuel : Nat) (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_qual_call ns op args ctx) with
  | .ret_lower_qual_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_qual_call := @__kayo_fn_lower_qual_call_fuel
def __kayo_fn_lower_qual_call (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_qual_call_fuel defaultFuel ns op args ctx
def __kayo_fn_lower_quant_fuel (fuel : Nat) (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_quant universal v xs body ctx) with
  | .ret_lower_quant v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_quant := @__kayo_fn_lower_quant_fuel
def __kayo_fn_lower_quant (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_quant_fuel defaultFuel universal v xs body ctx
def __kayo_fn_lower_try_fuel (fuel : Nat) (inner : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_try inner ctx) with
  | .ret_lower_try v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_try := @__kayo_fn_lower_try_fuel
def __kayo_fn_lower_try (inner : KExpr) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_try_fuel defaultFuel inner ctx
def __kayo_fn_lower_tuple_expr_fuel (fuel : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_tuple_expr xs tys ctx) with
  | .ret_lower_tuple_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_tuple_expr := @__kayo_fn_lower_tuple_expr_fuel
def __kayo_fn_lower_tuple_expr (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_tuple_expr_fuel defaultFuel xs tys ctx
def __kayo_fn_lower_where_fuel (fuel : Nat) (b : KBlock) (body : KExpr) (fall : CoreExpr) (t : CoreTy) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_where b body fall t ctx) with
  | .ret_lower_where v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_where := @__kayo_fn_lower_where_fuel
def __kayo_fn_lower_where (b : KBlock) (body : KExpr) (fall : CoreExpr) (t : CoreTy) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_where_fuel defaultFuel b body fall t ctx
def __kayo_fn_lower_wrap_fuel (fuel : Nat) (tag : String) (args : (List KExpr)) (inner : (Option KType)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_wrap tag args inner ctx) with
  | .ret_lower_wrap v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_wrap := @__kayo_fn_lower_wrap_fuel
def __kayo_fn_lower_wrap (tag : String) (args : (List KExpr)) (inner : (Option KType)) (ctx : LowerCtx) : Outcome (Except String CoreExpr) := __kayo_fn_lower_wrap_fuel defaultFuel tag args inner ctx
end
@[expose] section
inductive kayo_lower_fn_paramsIn where
  | call_lower_fn_params (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param))
inductive kayo_lower_fn_paramsOut where
  | ret_lower_fn_params : ((List Param) × LowerCtx) → kayo_lower_fn_paramsOut
abbrev __kayo_req_lower_fn_params {ε : Type} (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param)) : KayoBody kayo_lower_fn_paramsIn kayo_lower_fn_paramsOut ε ((List Param) × LowerCtx) :=
  KayoBody.bind (KayoBody.request (.call_lower_fn_params ps ctx acc)) fun
    | .ret_lower_fn_params v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_fn_params (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param)) : KayoBody kayo_lower_fn_paramsIn kayo_lower_fn_paramsOut Empty ((List Param) × LowerCtx) :=
  (match ps with | [] => (pure (acc, ctx)) | ((KParam.Param n ty) :: rest) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_bind_fresh ctx n ty)); (let __k_p1_4 := (__k_lv_0).1; let __k_p2_5 := (__k_lv_0).2; (let id := __k_p1_4; (let c1 := __k_p2_5; (do let __k_arg_3 ← (do let __k_e_2 ← (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_sig_ty ty ((ctx).env).nat_bounds)); pure (Param.Arg (VarId.Id id) __k_ca_1)); pure (acc ++ [__k_e_2])); (__kayo_req_lower_fn_params rest c1 __k_arg_3)))))))
def kayo_lower_fn_params_body : kayo_lower_fn_paramsIn → KayoBody kayo_lower_fn_paramsIn kayo_lower_fn_paramsOut Empty kayo_lower_fn_paramsOut
  | .call_lower_fn_params ps ctx acc => do let v ← __kayo_body_lower_fn_params ps ctx acc; pure (.ret_lower_fn_params v)
def kayo_lower_fn_params_step (r : kayo_lower_fn_paramsIn → Outcome kayo_lower_fn_paramsOut) (s : kayo_lower_fn_paramsIn) := (kayo_lower_fn_params_body s).run r
theorem kayo_lower_fn_params_fuel_mono : FuelMono (runFuel kayo_lower_fn_params_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_fn_params_body)
def __kayo_fn_lower_fn_params_fuel (fuel : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param)) : Outcome ((List Param) × LowerCtx) := do
  match ← runFuel kayo_lower_fn_params_step fuel (.call_lower_fn_params ps ctx acc) with
  | .ret_lower_fn_params v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_fn_params := @__kayo_fn_lower_fn_params_fuel
def __kayo_fn_lower_fn_params (ps : (List KParam)) (ctx : LowerCtx) (acc : (List Param)) : Outcome ((List Param) × LowerCtx) := __kayo_fn_lower_fn_params_fuel defaultFuel ps ctx acc
end
def __kayo_fn_lower_type_params (g : KGenericParams) : KayoRes (Except String (List ParamName)) :=
  kayoFinishErr ((do let __k_fl_0 ← (pure (__kayo_fn_v2_generic_params g)); let __k_fi_1 ← (pure (Except.ok ([] : List ParamName))); __k_fl_0.foldlM (fun prev p => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); kayoUnwrapErr __k_tr_2); (let acc := __k_lv_3; (match p with | (KGenericParam.Type n) => (pure (Except.ok (acc ++ [(ParamName.Name n)]))) | (KGenericParam.ConstNat n) => (pure (Except.ok (acc ++ [(__kayo_fn_const_param n (0 : Int))]))) | (KGenericParam.ConstNatGe n min) => (pure (Except.ok (acc ++ [(__kayo_fn_const_param n min)]))) | (KGenericParam.Bound _ _) | (KGenericParam.RefBound _ _ _) => (pure (Except.error "unsupported:bounded-generic-param")))))) __k_fi_1) : KayoErr String (Except String (List ParamName)))
@[expose] section
inductive kayo_lower_fn_partsIn where
  | call_lower_fn_parts (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx)
inductive kayo_lower_fn_partsOut where
  | ret_lower_fn_parts : (Except String CoreFn) → kayo_lower_fn_partsOut
abbrev __kayo_req_lower_fn_parts {ε : Type} (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) : KayoBody kayo_lower_fn_partsIn kayo_lower_fn_partsOut ε (Except String CoreFn) :=
  KayoBody.bind (KayoBody.request (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base)) fun
    | .ret_lower_fn_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_fn_parts (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) : KayoBody kayo_lower_fn_partsIn kayo_lower_fn_partsOut Empty (Except String CoreFn) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_lower_type_params tps)); KayoBody.err __k_tr_0); (let params_g := __k_lv_1; (do let __k_lv_4 ← (do let __k_arg_3 ← (do let __k_sf_2 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params tps) (base).env)); pure ({ base with env := __k_sf_2 } : LowerCtx)); KayoBody.lift (__kayo_fn_lower_fn_params ps __k_arg_3 ([] : List Param))); (let __k_p1_16 := (__k_lv_4).1; let __k_p2_17 := (__k_lv_4).2; (let params := __k_p1_16; (let c1 := __k_p2_17; (do let __k_lv_7 ← (match req_opt with | Option.none => (pure MaybeExpr.Absent) | (Option.some re) => (do let __k_ca_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_lower_expr re (__kayo_fn_expecting_ty c1 KType.Bool))); KayoBody.err __k_tr_5); pure (MaybeExpr.Present __k_ca_6))); (let req := __k_lv_7; (do let __k_lv_11 ← (do let __k_scrut_8 ← (KayoLift.kLift (__kayo_fn_find_decreases attrs)); (match __k_scrut_8 with | Option.none => (pure MaybeExpr.Absent) | (Option.some de) => (do let __k_ca_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_lower_expr de (__kayo_fn_expecting c1 Option.none))); KayoBody.err __k_tr_9); pure (MaybeExpr.Present __k_ca_10)))); (let dec := __k_lv_11; (do let __k_lv_13 ← (do let __k_tr_12 ← (KayoBody.lift (__kayo_fn_lower_block body (__kayo_fn_expecting_ty c1 ret_ty))); KayoBody.err __k_tr_12); (let body_x := __k_lv_13; (do let __k_arg_15 ← (do let __k_ca_14 ← (KayoBody.lift (__kayo_fn_sig_ty ret_ty ((c1).env).nat_bounds)); pure (CoreFn.Fn name (__kayo_fn_bool_name is_partial) params_g params __k_ca_14 req dec body_x)); pure (Except.ok __k_arg_15)))))))))))))) : KayoBody kayo_lower_fn_partsIn kayo_lower_fn_partsOut String (Except String CoreFn)) Except.error
def kayo_lower_fn_parts_body : kayo_lower_fn_partsIn → KayoBody kayo_lower_fn_partsIn kayo_lower_fn_partsOut Empty kayo_lower_fn_partsOut
  | .call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base => do let v ← __kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base; pure (.ret_lower_fn_parts v)
def kayo_lower_fn_parts_step (r : kayo_lower_fn_partsIn → Outcome kayo_lower_fn_partsOut) (s : kayo_lower_fn_partsIn) := (kayo_lower_fn_parts_body s).run r
theorem kayo_lower_fn_parts_fuel_mono : FuelMono (runFuel kayo_lower_fn_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_fn_parts_body)
def __kayo_fn_lower_fn_parts_fuel (fuel : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) : Outcome (Except String CoreFn) := do
  match ← runFuel kayo_lower_fn_parts_step fuel (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) with
  | .ret_lower_fn_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_fn_parts := @__kayo_fn_lower_fn_parts_fuel
def __kayo_fn_lower_fn_parts (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) : Outcome (Except String CoreFn) := __kayo_fn_lower_fn_parts_fuel defaultFuel is_partial attrs name tps ps ret_ty req_opt body base
end
@[expose] section
inductive kayo_lower_fn_declIn where
  | call_lower_fn_decl (f : KFnDecl) (base : LowerCtx)
inductive kayo_lower_fn_declOut where
  | ret_lower_fn_decl : (Except String CoreFn) → kayo_lower_fn_declOut
abbrev __kayo_req_lower_fn_decl {ε : Type} (f : KFnDecl) (base : LowerCtx) : KayoBody kayo_lower_fn_declIn kayo_lower_fn_declOut ε (Except String CoreFn) :=
  KayoBody.bind (KayoBody.request (.call_lower_fn_decl f base)) fun
    | .ret_lower_fn_decl v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_fn_decl (f : KFnDecl) (base : LowerCtx) : KayoBody kayo_lower_fn_declIn kayo_lower_fn_declOut Empty (Except String CoreFn) :=
  (match f with | (KFnDecl.Fn a n t p r q b) | (KFnDecl.TransparentFn a n t p r q b) => (KayoBody.lift (__kayo_fn_lower_fn_parts false a n t p r q b base)) | (KFnDecl.PartialFn a n t p r q b) | (KFnDecl.TransparentPartialFn a n t p r q b) => (KayoBody.lift (__kayo_fn_lower_fn_parts true a n t p r q b base)))
def kayo_lower_fn_decl_body : kayo_lower_fn_declIn → KayoBody kayo_lower_fn_declIn kayo_lower_fn_declOut Empty kayo_lower_fn_declOut
  | .call_lower_fn_decl f base => do let v ← __kayo_body_lower_fn_decl f base; pure (.ret_lower_fn_decl v)
def kayo_lower_fn_decl_step (r : kayo_lower_fn_declIn → Outcome kayo_lower_fn_declOut) (s : kayo_lower_fn_declIn) := (kayo_lower_fn_decl_body s).run r
theorem kayo_lower_fn_decl_fuel_mono : FuelMono (runFuel kayo_lower_fn_decl_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_fn_decl_body)
def __kayo_fn_lower_fn_decl_fuel (fuel : Nat) (f : KFnDecl) (base : LowerCtx) : Outcome (Except String CoreFn) := do
  match ← runFuel kayo_lower_fn_decl_step fuel (.call_lower_fn_decl f base) with
  | .ret_lower_fn_decl v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_fn_decl := @__kayo_fn_lower_fn_decl_fuel
def __kayo_fn_lower_fn_decl (f : KFnDecl) (base : LowerCtx) : Outcome (Except String CoreFn) := __kayo_fn_lower_fn_decl_fuel defaultFuel f base
end
@[expose] section
inductive kayo_variant_sigIn where
  | call_variant_sig (vd : KVariantDecl) (nats : (KayoMap String Int))
inductive kayo_variant_sigOut where
  | ret_variant_sig : Variant → kayo_variant_sigOut
abbrev __kayo_req_variant_sig {ε : Type} (vd : KVariantDecl) (nats : (KayoMap String Int)) : KayoBody kayo_variant_sigIn kayo_variant_sigOut ε Variant :=
  KayoBody.bind (KayoBody.request (.call_variant_sig vd nats)) fun
    | .ret_variant_sig v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_variant_sig (vd : KVariantDecl) (nats : (KayoMap String Int)) : KayoBody kayo_variant_sigIn kayo_variant_sigOut Empty Variant :=
  (match vd with | (KVariantDecl.Unit vn) | (KVariantDecl.TermUnit vn) => (pure (Variant.Unit vn)) | (KVariantDecl.Tuple vn ts) | (KVariantDecl.TermTuple vn ts) => (do let __k_ca_4 ← (do let __k_fl_0 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_1 ← (pure ([] : List CoreTy)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_3 ← (KayoBody.lift (__kayo_fn_sig_ty t nats)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (Variant.Tuple vn __k_ca_4)) | (KVariantDecl.Struct vn fs) | (KVariantDecl.TermStruct vn fs) => (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_field_decl_sigs fs nats)); pure (Variant.Record vn __k_ca_5)))
def kayo_variant_sig_body : kayo_variant_sigIn → KayoBody kayo_variant_sigIn kayo_variant_sigOut Empty kayo_variant_sigOut
  | .call_variant_sig vd nats => do let v ← __kayo_body_variant_sig vd nats; pure (.ret_variant_sig v)
def kayo_variant_sig_step (r : kayo_variant_sigIn → Outcome kayo_variant_sigOut) (s : kayo_variant_sigIn) := (kayo_variant_sig_body s).run r
theorem kayo_variant_sig_fuel_mono : FuelMono (runFuel kayo_variant_sig_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_variant_sig_body)
def __kayo_fn_variant_sig_fuel (fuel : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) : Outcome Variant := do
  match ← runFuel kayo_variant_sig_step fuel (.call_variant_sig vd nats) with
  | .ret_variant_sig v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_variant_sig := @__kayo_fn_variant_sig_fuel
def __kayo_fn_variant_sig (vd : KVariantDecl) (nats : (KayoMap String Int)) : Outcome Variant := __kayo_fn_variant_sig_fuel defaultFuel vd nats
end
@[expose] section
inductive kayo_lower_itemsIn where
  | call_lower_items (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn))
inductive kayo_lower_itemsOut where
  | ret_lower_items : (Except String ((List DataDecl) × ((List CoreConst) × (List CoreFn)))) → kayo_lower_itemsOut
abbrev __kayo_req_lower_items {ε : Type} (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn)) : KayoBody kayo_lower_itemsIn kayo_lower_itemsOut ε (Except String ((List DataDecl) × ((List CoreConst) × (List CoreFn)))) :=
  KayoBody.bind (KayoBody.request (.call_lower_items items base datas c_decls f_decls)) fun
    | .ret_lower_items v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_items (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn)) : KayoBody kayo_lower_itemsIn kayo_lower_itemsOut Empty (Except String ((List DataDecl) × ((List CoreConst) × (List CoreFn)))) :=
  KayoBody.finish ((match items with | [] => (pure (Except.ok (datas, (c_decls, f_decls)))) | (raw :: rest) => (let __k_scrut_0 := (__kayo_fn_unwrap_pub raw); (match __k_scrut_0 with | (KTopItem.Import _ _) | (KTopItem.TokensGroup _ _) => ((__kayo_req_lower_items rest base datas c_decls f_decls)) | (KTopItem.Struct n tps fs) | (KTopItem.LinearStruct n tps fs) | (KTopItem.AffineStruct n tps fs) => (do let __k_lv_2 ← (do let __k_fb_1 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params tps) (base).env)); pure (__k_fb_1).nat_bounds); (let nats := __k_lv_2; (do let __k_lv_6 ← (do let __k_ca_4 ← (do let __k_tr_3 ← (KayoLift.kLift (__kayo_fn_lower_type_params tps)); KayoBody.err __k_tr_3); let __k_ca_5 ← (KayoBody.lift (__kayo_fn_field_decl_sigs fs nats)); pure (DataDecl.Struct n __k_ca_4 __k_ca_5)); (let decl := __k_lv_6; ((__kayo_req_lower_items rest base (datas ++ [decl]) c_decls f_decls)))))) | (KTopItem.Enum n tps vs) => (do let __k_lv_8 ← (do let __k_fb_7 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params tps) (base).env)); pure (__k_fb_7).nat_bounds); (let nats := __k_lv_8; (do let __k_lv_16 ← (do let __k_ca_10 ← (do let __k_tr_9 ← (KayoLift.kLift (__kayo_fn_lower_type_params tps)); KayoBody.err __k_tr_9); let __k_ca_15 ← (do let __k_fl_11 ← (pure vs); let __k_fi_12 ← (pure ([] : List Variant)); __k_fl_11.foldlM (fun __fold_acc_0 __fold_el_1 => (let vd := __fold_el_1; (do let __k_e_14 ← (KayoBody.lift (__kayo_fn_variant_sig vd nats)); pure (__fold_acc_0 ++ [__k_e_14])))) __k_fi_12); pure (DataDecl.Enum n __k_ca_10 __k_ca_15)); (let decl := __k_lv_16; ((__kayo_req_lower_items rest base (datas ++ [decl]) c_decls f_decls)))))) | (KTopItem.Const n ty val) => (do let __k_lv_18 ← (do let __k_tr_17 ← (KayoBody.lift (__kayo_fn_lower_expr val (__kayo_fn_expecting_ty base ty))); KayoBody.err __k_tr_17); (let lv := __k_lv_18; (do let __k_arg_21 ← (do let __k_e_20 ← (do let __k_ca_19 ← (KayoBody.lift (__kayo_fn_sig_ty ty (KayoMap.empty : KayoMap String Int))); pure (CoreConst.Const n __k_ca_19 lv)); pure (c_decls ++ [__k_e_20])); (__kayo_req_lower_items rest base datas __k_arg_21 f_decls)))) | (KTopItem.Fn fd) => (do let __k_lv_23 ← (do let __k_tr_22 ← (KayoBody.lift (__kayo_fn_lower_fn_decl fd base)); KayoBody.err __k_tr_22); (let decl := __k_lv_23; ((__kayo_req_lower_items rest base datas c_decls (f_decls ++ [decl]))))) | (KTopItem.TapesGroup _ _) => (pure (Except.error "unsupported:tapes")) | (KTopItem.Machine _) => (pure (Except.error "unsupported:machine")) | (KTopItem.Effect _ _ _) => (pure (Except.error "unsupported:hook")) | (KTopItem.Law _) => (pure (Except.error "unsupported:law")) | (KTopItem.Mapping _ _ _ _) => (pure (Except.error "unsupported:mapping")) | (KTopItem.Grammar _ _ _ _) => (pure (Except.error "unsupported:grammar")) | (KTopItem.Query _ _ _ _) => (pure (Except.error "unsupported:query")) | (KTopItem.ImportPkg _ _ _) => (pure (Except.error "unsupported:import_pkg")) | (KTopItem.UseLawGroup _ _) | (KTopItem.Relation _ _ _) | (KTopItem.Refinement _ _ _ _ _ _) => ((__kayo_req_lower_items rest base datas c_decls f_decls)) | (KTopItem.LawGroup _ _ ls) => (if ((UInt64.ofNat (ls).length) == (0 : UInt64)) then ((__kayo_req_lower_items rest base datas c_decls f_decls)) else (pure (Except.error "unsupported:law"))) | (KTopItem.Abi _ _ its) => (if ((UInt64.ofNat ((__kayo_fn_lv2_abi_laws its)).length) == (0 : UInt64)) then ((__kayo_req_lower_items rest base datas c_decls f_decls)) else (pure (Except.error "unsupported:law"))) | (KTopItem.Pub inner) => ((__kayo_req_lower_items (KayoConcat.kConcat [inner] rest) base datas c_decls f_decls))))) : KayoBody kayo_lower_itemsIn kayo_lower_itemsOut String (Except String ((List DataDecl) × ((List CoreConst) × (List CoreFn))))) Except.error
def kayo_lower_items_body : kayo_lower_itemsIn → KayoBody kayo_lower_itemsIn kayo_lower_itemsOut Empty kayo_lower_itemsOut
  | .call_lower_items items base datas c_decls f_decls => do let v ← __kayo_body_lower_items items base datas c_decls f_decls; pure (.ret_lower_items v)
def kayo_lower_items_step (r : kayo_lower_itemsIn → Outcome kayo_lower_itemsOut) (s : kayo_lower_itemsIn) := (kayo_lower_items_body s).run r
theorem kayo_lower_items_fuel_mono : FuelMono (runFuel kayo_lower_items_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_items_body)
def __kayo_fn_lower_items_fuel (fuel : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn)) : Outcome (Except String ((List DataDecl) × ((List CoreConst) × (List CoreFn)))) := do
  match ← runFuel kayo_lower_items_step fuel (.call_lower_items items base datas c_decls f_decls) with
  | .ret_lower_items v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_items := @__kayo_fn_lower_items_fuel
def __kayo_fn_lower_items (items : (List KTopItem)) (base : LowerCtx) (datas : (List DataDecl)) (c_decls : (List CoreConst)) (f_decls : (List CoreFn)) : Outcome (Except String ((List DataDecl) × ((List CoreConst) × (List CoreFn)))) := __kayo_fn_lower_items_fuel defaultFuel items base datas c_decls f_decls
end
def __kayo_fn_no_hook_binds (binds : (Option KOptWith)) : KayoRes (Except String Unit) :=
  (match binds with | Option.none => (pure (Except.ok ())) | (Option.some (KOptWith.With bl)) => (if ((UInt64.ofNat (bl).length) == (0 : UInt64)) then (pure (Except.ok ())) else (pure (Except.error "unsupported:test-hook-binds"))))
@[expose] section
inductive kayo_lower_testsIn where
  | call_lower_tests (ts : (List KTestDecl)) (base : LowerCtx)
inductive kayo_lower_testsOut where
  | ret_lower_tests : (Except String (List CoreTest)) → kayo_lower_testsOut
abbrev __kayo_req_lower_tests {ε : Type} (ts : (List KTestDecl)) (base : LowerCtx) : KayoBody kayo_lower_testsIn kayo_lower_testsOut ε (Except String (List CoreTest)) :=
  KayoBody.bind (KayoBody.request (.call_lower_tests ts base)) fun
    | .ret_lower_tests v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_tests (ts : (List KTestDecl)) (base : LowerCtx) : KayoBody kayo_lower_testsIn kayo_lower_testsOut Empty (Except String (List CoreTest)) :=
  KayoBody.finish ((match ts with | [] => (pure (Except.ok ([] : List CoreTest))) | ((KTestDecl.Test name binds body) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_no_hook_binds binds)); KayoBody.err __k_tr_0); (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_lower_block body base)); KayoBody.err __k_tr_2); (let lb := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_tests rest base)); KayoBody.err __k_tr_4); (let tail := __k_lv_5; (pure (Except.ok (KayoConcat.kConcat [(CoreTest.Test name lb)] tail))))))))) : KayoBody kayo_lower_testsIn kayo_lower_testsOut String (Except String (List CoreTest))) Except.error
def kayo_lower_tests_body : kayo_lower_testsIn → KayoBody kayo_lower_testsIn kayo_lower_testsOut Empty kayo_lower_testsOut
  | .call_lower_tests ts base => do let v ← __kayo_body_lower_tests ts base; pure (.ret_lower_tests v)
def kayo_lower_tests_step (r : kayo_lower_testsIn → Outcome kayo_lower_testsOut) (s : kayo_lower_testsIn) := (kayo_lower_tests_body s).run r
theorem kayo_lower_tests_fuel_mono : FuelMono (runFuel kayo_lower_tests_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_tests_body)
def __kayo_fn_lower_tests_fuel (fuel : Nat) (ts : (List KTestDecl)) (base : LowerCtx) : Outcome (Except String (List CoreTest)) := do
  match ← runFuel kayo_lower_tests_step fuel (.call_lower_tests ts base) with
  | .ret_lower_tests v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_tests := @__kayo_fn_lower_tests_fuel
def __kayo_fn_lower_tests (ts : (List KTestDecl)) (base : LowerCtx) : Outcome (Except String (List CoreTest)) := __kayo_fn_lower_tests_fuel defaultFuel ts base
end
@[expose] def __kayo_fn_lower_program_typed (checked : KChecked) : Outcome (Except String CoreProgram) :=
  (KayoBody.finish ((do let __k_lv_0 ← (pure (checked).prog); (match __k_lv_0 with | KProgram.Program __k_cv_10 __k_cv_11 => (let items := __k_cv_10; (let tests := __k_cv_11; (let base := ({ vars := (KayoMap.empty : KayoMap String Int), next_id := (0 : Int), consts := (__kayo_fn_collect_consts items), env := (checked).env, expected := Option.none } : LowerCtx); (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_lower_items items base ([] : List DataDecl) ([] : List CoreConst) ([] : List CoreFn))); KayoBody.err __k_tr_2); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let datas := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let c_decls := __k_p1_8; (let f_decls := __k_p2_9; (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_lower_tests tests base)); KayoBody.err __k_tr_4); (let t_decls := __k_lv_5; (pure (Except.ok (CoreProgram.Program datas c_decls f_decls t_decls)))))))))))))))) : KayoBody Unit Unit String (Except String CoreProgram)) Except.error : KayoBody Unit Unit Empty (Except String CoreProgram)).run (fun _ => .timeout)
def __kayo_fn_render_var (v : VarId) : String :=
  Id.run ((match v with | (VarId.Id i) => (pure (toString (i : Int)))) : Id String)
def __kayo_fn_render_bit_part (b : BitPart) : String :=
  Id.run ((match b with | (BitPart.Lit n w) => (pure (__kayo_fn_join_space ["lit", (toString (n : Int)), (toString (w : Int))])) | (BitPart.Take v w) => (pure (__kayo_fn_join_space ["take", (__kayo_fn_render_var v), (toString (w : Int))]))) : Id String)
@[expose] section
inductive kayo_render_field_patIn where
  | call_render_field_pat (f : FieldPat)
  | call_render_pat (p : CorePat)
inductive kayo_render_field_patOut where
  | ret_render_field_pat : String → kayo_render_field_patOut
  | ret_render_pat : String → kayo_render_field_patOut
abbrev __kayo_req_render_field_pat {ε : Type} (f : FieldPat) : KayoBody kayo_render_field_patIn kayo_render_field_patOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_field_pat f)) fun
    | .ret_render_field_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_render_pat {ε : Type} (p : CorePat) : KayoBody kayo_render_field_patIn kayo_render_field_patOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_pat p)) fun
    | .ret_render_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_render_field_pat (f : FieldPat) : KayoBody kayo_render_field_patIn kayo_render_field_patOut Empty String :=
  (match f with | (FieldPat.Field k p) => (do let __k_arg_1 ← (do let __k_el_0 ← ((__kayo_req_render_pat p)); pure [k, __k_el_0]); pure (__kayo_fn_paren __k_arg_1)) | (FieldPat.Rest ) => (pure ".."))
def __kayo_body_render_pat (p : CorePat) : KayoBody kayo_render_field_patIn kayo_render_field_patOut Empty String :=
  (match p with | (CorePat.Wild ) => (pure "(wild)") | (CorePat.Num n) => (pure (__kayo_fn_paren ["num", (__kayo_fn_render_signed n)])) | (CorePat.Float w b) => (pure (__kayo_fn_paren ["float", w, (toString (b : Int))])) | (CorePat.True ) => (pure "(true)") | (CorePat.False ) => (pure "(false)") | (CorePat.Text s) => (pure (__kayo_fn_paren ["str", s])) | (CorePat.Bind v) => (pure (__kayo_fn_paren ["bind", (__kayo_fn_render_var v)])) | (CorePat.EqVar v) => (pure (__kayo_fn_paren ["eqvar", (__kayo_fn_render_var v)])) | (CorePat.At v x) => (do let __k_arg_1 ← (do let __k_el_0 ← ((__kayo_req_render_pat x)); pure ["at", (__kayo_fn_render_var v), __k_el_0]); pure (__kayo_fn_paren __k_arg_1)) | (CorePat.Or a b) => (do let __k_arg_4 ← (do let __k_el_2 ← ((__kayo_req_render_pat a)); let __k_el_3 ← ((__kayo_req_render_pat b)); pure ["or", __k_el_2, __k_el_3]); pure (__kayo_fn_paren __k_arg_4)) | (CorePat.Pair a b) => (do let __k_arg_7 ← (do let __k_el_5 ← ((__kayo_req_render_pat a)); let __k_el_6 ← ((__kayo_req_render_pat b)); pure ["pair", __k_el_5, __k_el_6]); pure (__kayo_fn_paren __k_arg_7)) | (CorePat.Some x) => (do let __k_arg_9 ← (do let __k_el_8 ← ((__kayo_req_render_pat x)); pure ["some", __k_el_8]); pure (__kayo_fn_paren __k_arg_9)) | (CorePat.None ) => (pure "(none)") | (CorePat.Ok x) => (do let __k_arg_11 ← (do let __k_el_10 ← ((__kayo_req_render_pat x)); pure ["ok", __k_el_10]); pure (__kayo_fn_paren __k_arg_11)) | (CorePat.Err x) => (do let __k_arg_13 ← (do let __k_el_12 ← ((__kayo_req_render_pat x)); pure ["err", __k_el_12]); pure (__kayo_fn_paren __k_arg_13)) | (CorePat.Ctor n k ps) => (do let __k_arg_19 ← (do let __k_b_18 ← (do let __k_fl_14 ← (pure ps); let __k_fi_15 ← (pure ([] : List String)); __k_fl_14.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_17 ← ((__kayo_req_render_pat x)); pure (__fold_acc_0 ++ [__k_e_17])))) __k_fi_15); pure (KayoConcat.kConcat ["ctor", n, k] __k_b_18)); pure (__kayo_fn_paren __k_arg_19)) | (CorePat.Variant n k fs) => (do let __k_arg_25 ← (do let __k_b_24 ← (do let __k_fl_20 ← (pure fs); let __k_fi_21 ← (pure ([] : List String)); __k_fl_20.foldlM (fun __fold_acc_2 __fold_el_3 => (let f := __fold_el_3; (do let __k_e_23 ← ((__kayo_req_render_field_pat f)); pure (__fold_acc_2 ++ [__k_e_23])))) __k_fi_21); pure (KayoConcat.kConcat ["variant", n, k] __k_b_24)); pure (__kayo_fn_paren __k_arg_25)) | (CorePat.Record n fs) => (do let __k_arg_31 ← (do let __k_b_30 ← (do let __k_fl_26 ← (pure fs); let __k_fi_27 ← (pure ([] : List String)); __k_fl_26.foldlM (fun __fold_acc_4 __fold_el_5 => (let f := __fold_el_5; (do let __k_e_29 ← ((__kayo_req_render_field_pat f)); pure (__fold_acc_4 ++ [__k_e_29])))) __k_fi_27); pure (KayoConcat.kConcat ["record", n] __k_b_30)); pure (__kayo_fn_paren __k_arg_31)) | (CorePat.Bits bs) => (do let __k_arg_36 ← (do let __k_b_35 ← (do let __k_fl_32 ← (pure bs); let __k_fi_33 ← (pure ([] : List String)); __k_fl_32.foldlM (fun __fold_acc_6 __fold_el_7 => (let b := __fold_el_7; (pure (__fold_acc_6 ++ [(__kayo_fn_render_bit_part b)])))) __k_fi_33); pure (KayoConcat.kConcat ["bits"] __k_b_35)); pure (__kayo_fn_paren __k_arg_36)) | (CorePat.Nil ) => (pure "(nil)") | (CorePat.Single x) => (do let __k_arg_38 ← (do let __k_el_37 ← ((__kayo_req_render_pat x)); pure ["single", __k_el_37]); pure (__kayo_fn_paren __k_arg_38)) | (CorePat.Cons a b) => (do let __k_arg_41 ← (do let __k_el_39 ← ((__kayo_req_render_pat a)); let __k_el_40 ← ((__kayo_req_render_pat b)); pure ["cons", __k_el_39, __k_el_40]); pure (__kayo_fn_paren __k_arg_41)))
def kayo_render_field_pat_body : kayo_render_field_patIn → KayoBody kayo_render_field_patIn kayo_render_field_patOut Empty kayo_render_field_patOut
  | .call_render_field_pat f => do let v ← __kayo_body_render_field_pat f; pure (.ret_render_field_pat v)
  | .call_render_pat p => do let v ← __kayo_body_render_pat p; pure (.ret_render_pat v)
def kayo_render_field_pat_step (r : kayo_render_field_patIn → Outcome kayo_render_field_patOut) (s : kayo_render_field_patIn) := (kayo_render_field_pat_body s).run r
theorem kayo_render_field_pat_fuel_mono : FuelMono (runFuel kayo_render_field_pat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_render_field_pat_body)
theorem kayo_render_field_pat_step_eq (__r : kayo_render_field_patIn → Outcome kayo_render_field_patOut) (f : FieldPat) :
    kayo_render_field_pat_step __r (.call_render_field_pat f) =
      KayoProg.run (do let v ← __kayo_body_render_field_pat f; pure (.ret_render_field_pat v)) __r := rfl
abbrev kayo_render_patIn := kayo_render_field_patIn
abbrev kayo_render_patOut := kayo_render_field_patOut
abbrev kayo_render_pat_step := kayo_render_field_pat_step
theorem kayo_render_pat_fuel_mono : FuelMono (runFuel kayo_render_pat_step) := kayo_render_field_pat_fuel_mono
theorem kayo_render_pat_step_eq (__r : kayo_render_field_patIn → Outcome kayo_render_field_patOut) (p : CorePat) :
    kayo_render_pat_step __r (.call_render_pat p) =
      KayoProg.run (do let v ← __kayo_body_render_pat p; pure (.ret_render_pat v)) __r := rfl
def __kayo_fn_render_field_pat_fuel (fuel : Nat) (f : FieldPat) : Outcome String := do
  match ← runFuel kayo_render_field_pat_step fuel (.call_render_field_pat f) with
  | .ret_render_field_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_field_pat := @__kayo_fn_render_field_pat_fuel
def __kayo_fn_render_field_pat (f : FieldPat) : Outcome String := __kayo_fn_render_field_pat_fuel defaultFuel f
def __kayo_fn_render_pat_fuel (fuel : Nat) (p : CorePat) : Outcome String := do
  match ← runFuel kayo_render_field_pat_step fuel (.call_render_pat p) with
  | .ret_render_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_pat := @__kayo_fn_render_pat_fuel
def __kayo_fn_render_pat (p : CorePat) : Outcome String := __kayo_fn_render_pat_fuel defaultFuel p
end
def __kayo_fn_render_builtin (op : BuiltinOp) : String :=
  Id.run ((match op with | (BuiltinOp.MapEmpty ) => (pure "MapEmpty") | (BuiltinOp.MapInsert ) => (pure "MapInsert") | (BuiltinOp.MapGet ) => (pure "MapGet") | (BuiltinOp.MapGetOr ) => (pure "MapGetOr") | (BuiltinOp.MapContains ) => (pure "MapContains") | (BuiltinOp.MapRemove ) => (pure "MapRemove") | (BuiltinOp.MapEntries ) => (pure "MapEntries") | (BuiltinOp.SetEmpty ) => (pure "SetEmpty") | (BuiltinOp.SetInsert ) => (pure "SetInsert") | (BuiltinOp.SetContains ) => (pure "SetContains") | (BuiltinOp.ListLen ) => (pure "ListLen") | (BuiltinOp.ListPush ) => (pure "ListPush") | (BuiltinOp.ListGet ) => (pure "ListGet") | (BuiltinOp.ListGetOr ) => (pure "ListGetOr") | (BuiltinOp.ListSet ) => (pure "ListSet") | (BuiltinOp.ListTake ) => (pure "ListTake") | (BuiltinOp.ListDrop ) => (pure "ListDrop") | (BuiltinOp.ListReverse ) => (pure "ListReverse") | (BuiltinOp.ListConcat ) => (pure "ListConcat") | (BuiltinOp.StrLen ) => (pure "StrLen") | (BuiltinOp.StrConcat ) => (pure "StrConcat") | (BuiltinOp.StrStartsWith ) => (pure "StrStartsWith") | (BuiltinOp.StrEndsWith ) => (pure "StrEndsWith") | (BuiltinOp.StrStripPrefix ) => (pure "StrStripPrefix") | (BuiltinOp.StrStripSuffix ) => (pure "StrStripSuffix") | (BuiltinOp.StrSlice ) => (pure "StrSlice") | (BuiltinOp.StrByteAt ) => (pure "StrByteAt") | (BuiltinOp.StrUnescapeLit ) => (pure "StrUnescapeLit") | (BuiltinOp.BytesEmpty ) => (pure "BytesEmpty") | (BuiltinOp.BytesFromU8 ) => (pure "BytesFromU8") | (BuiltinOp.BytesFromList ) => (pure "BytesFromList") | (BuiltinOp.BytesZeros ) => (pure "BytesZeros") | (BuiltinOp.BytesLen ) => (pure "BytesLen") | (BuiltinOp.BytesGet ) => (pure "BytesGet") | (BuiltinOp.BytesGetOr ) => (pure "BytesGetOr") | (BuiltinOp.BytesSlice ) => (pure "BytesSlice") | (BuiltinOp.BytesConcat ) => (pure "BytesConcat") | (BuiltinOp.BytesToU256Be ) => (pure "BytesToU256Be") | (BuiltinOp.BytesFromU256Be ) => (pure "BytesFromU256Be") | (BuiltinOp.U256ToHex ) => (pure "U256ToHex") | (BuiltinOp.U256FromHex ) => (pure "U256FromHex") | (BuiltinOp.IntWrappingAdd w) => (pure (KayoConcat.kConcat "IntWrappingAdd " w)) | (BuiltinOp.IntWrappingSub w) => (pure (KayoConcat.kConcat "IntWrappingSub " w)) | (BuiltinOp.IntWrappingMul w) => (pure (KayoConcat.kConcat "IntWrappingMul " w)) | (BuiltinOp.IntCheckedAdd w) => (pure (KayoConcat.kConcat "IntCheckedAdd " w)) | (BuiltinOp.IntCheckedSub w) => (pure (KayoConcat.kConcat "IntCheckedSub " w)) | (BuiltinOp.IntCheckedMul w) => (pure (KayoConcat.kConcat "IntCheckedMul " w)) | (BuiltinOp.IntCheckedDiv w) => (pure (KayoConcat.kConcat "IntCheckedDiv " w)) | (BuiltinOp.IntCheckedRem w) => (pure (KayoConcat.kConcat "IntCheckedRem " w)) | (BuiltinOp.IntTruncDiv w) => (pure (KayoConcat.kConcat "IntTruncDiv " w)) | (BuiltinOp.IntTruncRem w) => (pure (KayoConcat.kConcat "IntTruncRem " w)) | (BuiltinOp.IntSaturatingAdd w) => (pure (KayoConcat.kConcat "IntSaturatingAdd " w)) | (BuiltinOp.IntSaturatingSub w) => (pure (KayoConcat.kConcat "IntSaturatingSub " w)) | (BuiltinOp.IntSaturatingMul w) => (pure (KayoConcat.kConcat "IntSaturatingMul " w)) | (BuiltinOp.IntToStr w) => (pure (KayoConcat.kConcat "IntToStr " w)) | (BuiltinOp.IntCast a b) => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "IntCast " a) " ") b)) | (BuiltinOp.FloatFromBits w) => (pure (KayoConcat.kConcat "FloatFromBits " w)) | (BuiltinOp.FloatToBits w) => (pure (KayoConcat.kConcat "FloatToBits " w)) | (BuiltinOp.FloatIsNaN w) => (pure (KayoConcat.kConcat "FloatIsNaN " w)) | (BuiltinOp.FloatIsInfinite w) => (pure (KayoConcat.kConcat "FloatIsInfinite " w)) | (BuiltinOp.FloatNeg w) => (pure (KayoConcat.kConcat "FloatNeg " w)) | (BuiltinOp.FloatAbs w) => (pure (KayoConcat.kConcat "FloatAbs " w)) | (BuiltinOp.FloatAdd w) => (pure (KayoConcat.kConcat "FloatAdd " w)) | (BuiltinOp.FloatSub w) => (pure (KayoConcat.kConcat "FloatSub " w)) | (BuiltinOp.FloatMul w) => (pure (KayoConcat.kConcat "FloatMul " w)) | (BuiltinOp.FloatDiv w) => (pure (KayoConcat.kConcat "FloatDiv " w)) | (BuiltinOp.FloatRem w) => (pure (KayoConcat.kConcat "FloatRem " w)) | (BuiltinOp.FloatSqrt w) => (pure (KayoConcat.kConcat "FloatSqrt " w)) | (BuiltinOp.FloatIeeeEq w) => (pure (KayoConcat.kConcat "FloatIeeeEq " w)) | (BuiltinOp.FloatIeeeLt w) => (pure (KayoConcat.kConcat "FloatIeeeLt " w)) | (BuiltinOp.FloatIeeeLe w) => (pure (KayoConcat.kConcat "FloatIeeeLe " w)) | (BuiltinOp.FloatIeeeGt w) => (pure (KayoConcat.kConcat "FloatIeeeGt " w)) | (BuiltinOp.FloatIeeeGe w) => (pure (KayoConcat.kConcat "FloatIeeeGe " w)) | (BuiltinOp.FloatCast a b) => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "FloatCast " a) " ") b)) | (BuiltinOp.IntClz w) => (pure (KayoConcat.kConcat "IntClz " w)) | (BuiltinOp.IntCtz w) => (pure (KayoConcat.kConcat "IntCtz " w)) | (BuiltinOp.IntPopcnt w) => (pure (KayoConcat.kConcat "IntPopcnt " w)) | (BuiltinOp.IntRotl w) => (pure (KayoConcat.kConcat "IntRotl " w)) | (BuiltinOp.IntRotr w) => (pure (KayoConcat.kConcat "IntRotr " w)) | (BuiltinOp.IntLtS w) => (pure (KayoConcat.kConcat "IntLtS " w)) | (BuiltinOp.IntLeS w) => (pure (KayoConcat.kConcat "IntLeS " w)) | (BuiltinOp.IntGtS w) => (pure (KayoConcat.kConcat "IntGtS " w)) | (BuiltinOp.IntGeS w) => (pure (KayoConcat.kConcat "IntGeS " w)) | (BuiltinOp.IntDivS w) => (pure (KayoConcat.kConcat "IntDivS " w)) | (BuiltinOp.IntRemS w) => (pure (KayoConcat.kConcat "IntRemS " w)) | (BuiltinOp.IntCheckedDivS w) => (pure (KayoConcat.kConcat "IntCheckedDivS " w)) | (BuiltinOp.IntCheckedRemS w) => (pure (KayoConcat.kConcat "IntCheckedRemS " w)) | (BuiltinOp.IntShrSMasked w) => (pure (KayoConcat.kConcat "IntShrSMasked " w)) | (BuiltinOp.IntShrSSat w) => (pure (KayoConcat.kConcat "IntShrSSat " w)) | (BuiltinOp.IntSext w) => (pure (KayoConcat.kConcat "IntSext " w))) : Id String)
@[expose] section
inductive kayo_render_armIn where
  | call_render_arm (arm : Arm)
  | call_render_expr (e : CoreExpr)
  | call_render_exprs (xs : (List CoreExpr))
  | call_render_field_expr (f : FieldExpr)
  | call_render_maybe (x : MaybeExpr)
  | call_render_node (node : Node)
inductive kayo_render_armOut where
  | ret_render_arm : String → kayo_render_armOut
  | ret_render_expr : String → kayo_render_armOut
  | ret_render_exprs : String → kayo_render_armOut
  | ret_render_field_expr : String → kayo_render_armOut
  | ret_render_maybe : String → kayo_render_armOut
  | ret_render_node : String → kayo_render_armOut
abbrev __kayo_req_render_arm {ε : Type} (arm : Arm) : KayoBody kayo_render_armIn kayo_render_armOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_arm arm)) fun
    | .ret_render_arm v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_render_expr {ε : Type} (e : CoreExpr) : KayoBody kayo_render_armIn kayo_render_armOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_expr e)) fun
    | .ret_render_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_render_exprs {ε : Type} (xs : (List CoreExpr)) : KayoBody kayo_render_armIn kayo_render_armOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_exprs xs)) fun
    | .ret_render_exprs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_render_field_expr {ε : Type} (f : FieldExpr) : KayoBody kayo_render_armIn kayo_render_armOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_field_expr f)) fun
    | .ret_render_field_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_render_maybe {ε : Type} (x : MaybeExpr) : KayoBody kayo_render_armIn kayo_render_armOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_maybe x)) fun
    | .ret_render_maybe v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_render_node {ε : Type} (node : Node) : KayoBody kayo_render_armIn kayo_render_armOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_node node)) fun
    | .ret_render_node v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_render_arm (arm : Arm) : KayoBody kayo_render_armIn kayo_render_armOut Empty String :=
  (match arm with | (Arm.Case p b) => (do let __k_arg_2 ← (do let __k_el_0 ← (KayoBody.lift (__kayo_fn_render_pat p)); let __k_el_1 ← ((__kayo_req_render_expr b)); pure [__k_el_0, __k_el_1]); pure (__kayo_fn_join_space __k_arg_2)))
def __kayo_body_render_expr (e : CoreExpr) : KayoBody kayo_render_armIn kayo_render_armOut Empty String :=
  (match e with | (CoreExpr.Typed t node) => (do let __k_arg_2 ← (do let __k_el_0 ← (KayoBody.lift (__kayo_fn_render_ty t)); let __k_el_1 ← ((__kayo_req_render_node node)); pure [__k_el_0, __k_el_1]); pure (__kayo_fn_paren __k_arg_2)))
def __kayo_body_render_exprs (xs : (List CoreExpr)) : KayoBody kayo_render_armIn kayo_render_armOut Empty String :=
  (do let __k_arg_4 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_render_expr x)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (__kayo_fn_join_space __k_arg_4))
def __kayo_body_render_field_expr (f : FieldExpr) : KayoBody kayo_render_armIn kayo_render_armOut Empty String :=
  (match f with | (FieldExpr.Field k x) => (do let __k_arg_1 ← (do let __k_el_0 ← ((__kayo_req_render_expr x)); pure [k, __k_el_0]); pure (__kayo_fn_paren __k_arg_1)))
def __kayo_body_render_maybe (x : MaybeExpr) : KayoBody kayo_render_armIn kayo_render_armOut Empty String :=
  (match x with | (MaybeExpr.Absent ) => (pure "_") | (MaybeExpr.Present e) => ((__kayo_req_render_expr e)))
def __kayo_body_render_node (node : Node) : KayoBody kayo_render_armIn kayo_render_armOut Empty String :=
  (match node with | (Node.Unconstrained ) => (pure "unconstrained") | (Node.Unit ) => (pure "unit") | (Node.Num n) => (pure (__kayo_fn_join_space ["num", (__kayo_fn_render_signed n)])) | (Node.Float w b) => (pure (__kayo_fn_join_space ["float", w, (toString (b : Int))])) | (Node.True ) => (pure "true") | (Node.False ) => (pure "false") | (Node.Text s) => (pure (__kayo_fn_join_space ["str", s])) | (Node.Var v) => (pure (__kayo_fn_join_space ["var", (__kayo_fn_render_var v)])) | (Node.Const n) => (pure (__kayo_fn_join_space ["const", n])) | (Node.ConstParam n) => (pure (__kayo_fn_join_space ["const_param", n])) | (Node.Coerce w x) => (do let __k_arg_1 ← (do let __k_el_0 ← ((__kayo_req_render_expr x)); pure ["coerce", w, __k_el_0]); pure (__kayo_fn_join_space __k_arg_1)) | (Node.Pair a b) => (do let __k_arg_4 ← (do let __k_el_2 ← ((__kayo_req_render_expr a)); let __k_el_3 ← ((__kayo_req_render_expr b)); pure ["pair", __k_el_2, __k_el_3]); pure (__kayo_fn_join_space __k_arg_4)) | (Node.Some x) => (do let __k_arg_6 ← (do let __k_el_5 ← ((__kayo_req_render_expr x)); pure ["some", __k_el_5]); pure (__kayo_fn_join_space __k_arg_6)) | (Node.None ) => (pure "none") | (Node.Ok x) => (do let __k_arg_8 ← (do let __k_el_7 ← ((__kayo_req_render_expr x)); pure ["ok", __k_el_7]); pure (__kayo_fn_join_space __k_arg_8)) | (Node.Err x) => (do let __k_arg_10 ← (do let __k_el_9 ← ((__kayo_req_render_expr x)); pure ["err", __k_el_9]); pure (__kayo_fn_join_space __k_arg_10)) | (Node.List xs) => (do let __k_arg_12 ← (do let __k_el_11 ← ((__kayo_req_render_exprs xs)); pure ["list", __k_el_11]); pure (__kayo_fn_join_space __k_arg_12)) | (Node.Cons x xs) => (do let __k_arg_15 ← (do let __k_el_13 ← ((__kayo_req_render_expr x)); let __k_el_14 ← ((__kayo_req_render_expr xs)); pure ["cons", __k_el_13, __k_el_14]); pure (__kayo_fn_join_space __k_arg_15)) | (Node.Fold xs z a v b) => (do let __k_arg_19 ← (do let __k_el_16 ← ((__kayo_req_render_expr xs)); let __k_el_17 ← ((__kayo_req_render_expr z)); let __k_el_18 ← ((__kayo_req_render_expr b)); pure ["fold", __k_el_16, __k_el_17, (__kayo_fn_render_var a), (__kayo_fn_render_var v), __k_el_18]); pure (__kayo_fn_join_space __k_arg_19)) | (Node.Quant q v xs b) => (do let __k_arg_21 ← (do let __k_el_20 ← ((__kayo_req_render_expr b)); pure ["quant", q, (__kayo_fn_render_var v), (__kayo_fn_render_var xs), __k_el_20]); pure (__kayo_fn_join_space __k_arg_21)) | (Node.Builtin op xs) => (do let __k_arg_23 ← (do let __k_el_22 ← ((__kayo_req_render_exprs xs)); pure ["builtin", (__kayo_fn_render_builtin op), __k_el_22]); pure (__kayo_fn_join_space __k_arg_23)) | (Node.Call n xs) => (do let __k_arg_25 ← (do let __k_el_24 ← ((__kayo_req_render_exprs xs)); pure ["call", n, __k_el_24]); pure (__kayo_fn_join_space __k_arg_25)) | (Node.CallInst n g gs xs) => (do let __k_arg_33 ← (do let __k_el_31 ← (do let __k_arg_30 ← (do let __k_fl_26 ← (pure (KayoConcat.kConcat [g] gs)); let __k_fi_27 ← (pure ([] : List String)); __k_fl_26.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_29 ← (KayoBody.lift (__kayo_fn_render_ty t)); pure (__fold_acc_0 ++ [__k_e_29])))) __k_fi_27); pure (__kayo_fn_bracket __k_arg_30)); let __k_el_32 ← ((__kayo_req_render_exprs xs)); pure ["call", n, __k_el_31, __k_el_32]); pure (__kayo_fn_join_space __k_arg_33)) | (Node.Ctor n k xs) => (do let __k_arg_35 ← (do let __k_el_34 ← ((__kayo_req_render_exprs xs)); pure ["ctor", n, k, __k_el_34]); pure (__kayo_fn_join_space __k_arg_35)) | (Node.Variant n k fs) => (do let __k_arg_41 ← (do let __k_b_40 ← (do let __k_fl_36 ← (pure fs); let __k_fi_37 ← (pure ([] : List String)); __k_fl_36.foldlM (fun __fold_acc_2 __fold_el_3 => (let f := __fold_el_3; (do let __k_e_39 ← ((__kayo_req_render_field_expr f)); pure (__fold_acc_2 ++ [__k_e_39])))) __k_fi_37); pure (KayoConcat.kConcat ["variant", n, k] __k_b_40)); pure (__kayo_fn_join_space __k_arg_41)) | (Node.Record n base fs) => (do let __k_arg_49 ← (do let __k_a_43 ← (do let __k_el_42 ← ((__kayo_req_render_maybe base)); pure ["record", n, __k_el_42]); let __k_b_48 ← (do let __k_fl_44 ← (pure fs); let __k_fi_45 ← (pure ([] : List String)); __k_fl_44.foldlM (fun __fold_acc_4 __fold_el_5 => (let f := __fold_el_5; (do let __k_e_47 ← ((__kayo_req_render_field_expr f)); pure (__fold_acc_4 ++ [__k_e_47])))) __k_fi_45); pure (KayoConcat.kConcat __k_a_43 __k_b_48)); pure (__kayo_fn_join_space __k_arg_49)) | (Node.Field k x) => (do let __k_arg_51 ← (do let __k_el_50 ← ((__kayo_req_render_expr x)); pure ["field", k, __k_el_50]); pure (__kayo_fn_join_space __k_arg_51)) | (Node.Try k x) => (do let __k_arg_53 ← (do let __k_el_52 ← ((__kayo_req_render_expr x)); pure ["try", k, __k_el_52]); pure (__kayo_fn_join_space __k_arg_53)) | (Node.Assert c b) => (do let __k_arg_56 ← (do let __k_el_54 ← ((__kayo_req_render_expr c)); let __k_el_55 ← ((__kayo_req_render_maybe b)); pure ["assert", __k_el_54, __k_el_55]); pure (__kayo_fn_join_space __k_arg_56)) | (Node.Let p t x b) => (do let __k_arg_61 ← (do let __k_el_57 ← (KayoBody.lift (__kayo_fn_render_pat p)); let __k_el_58 ← (KayoBody.lift (__kayo_fn_render_ty t)); let __k_el_59 ← ((__kayo_req_render_expr x)); let __k_el_60 ← ((__kayo_req_render_expr b)); pure ["let", __k_el_57, __k_el_58, __k_el_59, __k_el_60]); pure (__kayo_fn_join_space __k_arg_61)) | (Node.If c a b) => (do let __k_arg_65 ← (do let __k_el_62 ← ((__kayo_req_render_expr c)); let __k_el_63 ← ((__kayo_req_render_expr a)); let __k_el_64 ← ((__kayo_req_render_expr b)); pure ["if", __k_el_62, __k_el_63, __k_el_64]); pure (__kayo_fn_join_space __k_arg_65)) | (Node.Match x arms) => (do let __k_arg_73 ← (do let __k_a_67 ← (do let __k_el_66 ← ((__kayo_req_render_expr x)); pure ["match", __k_el_66]); let __k_b_72 ← (do let __k_fl_68 ← (pure arms); let __k_fi_69 ← (pure ([] : List String)); __k_fl_68.foldlM (fun __fold_acc_6 __fold_el_7 => (let arm := __fold_el_7; (do let __k_e_71 ← ((__kayo_req_render_arm arm)); pure (__fold_acc_6 ++ [__k_e_71])))) __k_fi_69); pure (KayoConcat.kConcat __k_a_67 __k_b_72)); pure (__kayo_fn_join_space __k_arg_73)) | (Node.Unary op x) => (do let __k_arg_75 ← (do let __k_el_74 ← ((__kayo_req_render_expr x)); pure ["unary", op, __k_el_74]); pure (__kayo_fn_join_space __k_arg_75)) | (Node.Binary op m a b) => (do let __k_arg_78 ← (do let __k_el_76 ← ((__kayo_req_render_expr a)); let __k_el_77 ← ((__kayo_req_render_expr b)); pure ["binary", op, m, __k_el_76, __k_el_77]); pure (__kayo_fn_join_space __k_arg_78)) | (Node.Is x p) => (do let __k_arg_81 ← (do let __k_el_79 ← ((__kayo_req_render_expr x)); let __k_el_80 ← (KayoBody.lift (__kayo_fn_render_pat p)); pure ["is", __k_el_79, __k_el_80]); pure (__kayo_fn_join_space __k_arg_81)) | (Node.HookCall h op xs) => (do let __k_arg_83 ← (do let __k_el_82 ← ((__kayo_req_render_exprs xs)); pure ["hookcall", h, op, __k_el_82]); pure (__kayo_fn_join_space __k_arg_83)))
def kayo_render_arm_body : kayo_render_armIn → KayoBody kayo_render_armIn kayo_render_armOut Empty kayo_render_armOut
  | .call_render_arm arm => do let v ← __kayo_body_render_arm arm; pure (.ret_render_arm v)
  | .call_render_expr e => do let v ← __kayo_body_render_expr e; pure (.ret_render_expr v)
  | .call_render_exprs xs => do let v ← __kayo_body_render_exprs xs; pure (.ret_render_exprs v)
  | .call_render_field_expr f => do let v ← __kayo_body_render_field_expr f; pure (.ret_render_field_expr v)
  | .call_render_maybe x => do let v ← __kayo_body_render_maybe x; pure (.ret_render_maybe v)
  | .call_render_node node => do let v ← __kayo_body_render_node node; pure (.ret_render_node v)
def kayo_render_arm_step (r : kayo_render_armIn → Outcome kayo_render_armOut) (s : kayo_render_armIn) := (kayo_render_arm_body s).run r
theorem kayo_render_arm_fuel_mono : FuelMono (runFuel kayo_render_arm_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_render_arm_body)
theorem kayo_render_arm_step_eq (__r : kayo_render_armIn → Outcome kayo_render_armOut) (arm : Arm) :
    kayo_render_arm_step __r (.call_render_arm arm) =
      KayoProg.run (do let v ← __kayo_body_render_arm arm; pure (.ret_render_arm v)) __r := rfl
abbrev kayo_render_exprIn := kayo_render_armIn
abbrev kayo_render_exprOut := kayo_render_armOut
abbrev kayo_render_expr_step := kayo_render_arm_step
theorem kayo_render_expr_fuel_mono : FuelMono (runFuel kayo_render_expr_step) := kayo_render_arm_fuel_mono
theorem kayo_render_expr_step_eq (__r : kayo_render_armIn → Outcome kayo_render_armOut) (e : CoreExpr) :
    kayo_render_expr_step __r (.call_render_expr e) =
      KayoProg.run (do let v ← __kayo_body_render_expr e; pure (.ret_render_expr v)) __r := rfl
abbrev kayo_render_exprsIn := kayo_render_armIn
abbrev kayo_render_exprsOut := kayo_render_armOut
abbrev kayo_render_exprs_step := kayo_render_arm_step
theorem kayo_render_exprs_fuel_mono : FuelMono (runFuel kayo_render_exprs_step) := kayo_render_arm_fuel_mono
theorem kayo_render_exprs_step_eq (__r : kayo_render_armIn → Outcome kayo_render_armOut) (xs : (List CoreExpr)) :
    kayo_render_exprs_step __r (.call_render_exprs xs) =
      KayoProg.run (do let v ← __kayo_body_render_exprs xs; pure (.ret_render_exprs v)) __r := rfl
abbrev kayo_render_field_exprIn := kayo_render_armIn
abbrev kayo_render_field_exprOut := kayo_render_armOut
abbrev kayo_render_field_expr_step := kayo_render_arm_step
theorem kayo_render_field_expr_fuel_mono : FuelMono (runFuel kayo_render_field_expr_step) := kayo_render_arm_fuel_mono
theorem kayo_render_field_expr_step_eq (__r : kayo_render_armIn → Outcome kayo_render_armOut) (f : FieldExpr) :
    kayo_render_field_expr_step __r (.call_render_field_expr f) =
      KayoProg.run (do let v ← __kayo_body_render_field_expr f; pure (.ret_render_field_expr v)) __r := rfl
abbrev kayo_render_maybeIn := kayo_render_armIn
abbrev kayo_render_maybeOut := kayo_render_armOut
abbrev kayo_render_maybe_step := kayo_render_arm_step
theorem kayo_render_maybe_fuel_mono : FuelMono (runFuel kayo_render_maybe_step) := kayo_render_arm_fuel_mono
theorem kayo_render_maybe_step_eq (__r : kayo_render_armIn → Outcome kayo_render_armOut) (x : MaybeExpr) :
    kayo_render_maybe_step __r (.call_render_maybe x) =
      KayoProg.run (do let v ← __kayo_body_render_maybe x; pure (.ret_render_maybe v)) __r := rfl
abbrev kayo_render_nodeIn := kayo_render_armIn
abbrev kayo_render_nodeOut := kayo_render_armOut
abbrev kayo_render_node_step := kayo_render_arm_step
theorem kayo_render_node_fuel_mono : FuelMono (runFuel kayo_render_node_step) := kayo_render_arm_fuel_mono
theorem kayo_render_node_step_eq (__r : kayo_render_armIn → Outcome kayo_render_armOut) (node : Node) :
    kayo_render_node_step __r (.call_render_node node) =
      KayoProg.run (do let v ← __kayo_body_render_node node; pure (.ret_render_node v)) __r := rfl
def __kayo_fn_render_arm_fuel (fuel : Nat) (arm : Arm) : Outcome String := do
  match ← runFuel kayo_render_arm_step fuel (.call_render_arm arm) with
  | .ret_render_arm v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_arm := @__kayo_fn_render_arm_fuel
def __kayo_fn_render_arm (arm : Arm) : Outcome String := __kayo_fn_render_arm_fuel defaultFuel arm
def __kayo_fn_render_expr_fuel (fuel : Nat) (e : CoreExpr) : Outcome String := do
  match ← runFuel kayo_render_arm_step fuel (.call_render_expr e) with
  | .ret_render_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_expr := @__kayo_fn_render_expr_fuel
def __kayo_fn_render_expr (e : CoreExpr) : Outcome String := __kayo_fn_render_expr_fuel defaultFuel e
def __kayo_fn_render_exprs_fuel (fuel : Nat) (xs : (List CoreExpr)) : Outcome String := do
  match ← runFuel kayo_render_arm_step fuel (.call_render_exprs xs) with
  | .ret_render_exprs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_exprs := @__kayo_fn_render_exprs_fuel
def __kayo_fn_render_exprs (xs : (List CoreExpr)) : Outcome String := __kayo_fn_render_exprs_fuel defaultFuel xs
def __kayo_fn_render_field_expr_fuel (fuel : Nat) (f : FieldExpr) : Outcome String := do
  match ← runFuel kayo_render_arm_step fuel (.call_render_field_expr f) with
  | .ret_render_field_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_field_expr := @__kayo_fn_render_field_expr_fuel
def __kayo_fn_render_field_expr (f : FieldExpr) : Outcome String := __kayo_fn_render_field_expr_fuel defaultFuel f
def __kayo_fn_render_maybe_fuel (fuel : Nat) (x : MaybeExpr) : Outcome String := do
  match ← runFuel kayo_render_arm_step fuel (.call_render_maybe x) with
  | .ret_render_maybe v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_maybe := @__kayo_fn_render_maybe_fuel
def __kayo_fn_render_maybe (x : MaybeExpr) : Outcome String := __kayo_fn_render_maybe_fuel defaultFuel x
def __kayo_fn_render_node_fuel (fuel : Nat) (node : Node) : Outcome String := do
  match ← runFuel kayo_render_arm_step fuel (.call_render_node node) with
  | .ret_render_node v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_node := @__kayo_fn_render_node_fuel
def __kayo_fn_render_node (node : Node) : Outcome String := __kayo_fn_render_node_fuel defaultFuel node
end
def __kayo_fn_render_const (c : CoreConst) : Outcome String :=
  ((match c with | (CoreConst.Const n t x) => (do let __k_arg_2 ← (do let __k_el_0 ← (KayoBody.lift (__kayo_fn_render_ty t)); let __k_el_1 ← (KayoBody.lift (__kayo_fn_render_expr x)); pure ["const", n, __k_el_0, __k_el_1]); pure (__kayo_fn_join_space __k_arg_2))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_render_field_tys (fs : (List FieldTy)) : Outcome (List String) :=
  ((do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_5 ← (match f with | (FieldTy.Field n t) => (do let __k_arg_4 ← (do let __k_el_3 ← (KayoBody.lift (__kayo_fn_render_ty t)); pure [n, __k_el_3]); pure (__kayo_fn_paren __k_arg_4))); pure (__fold_acc_0 ++ [__k_e_5])))) __k_fi_1) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_render_type_params (ps : (List ParamName)) : String :=
  Id.run ((do let __k_arg_4 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_3 ← (match p with | (ParamName.Name n) => (pure n) | (ParamName.ConstNat n) => (pure (__kayo_fn_paren ["const", n])) | (ParamName.ConstNatMin n min) => (pure (__kayo_fn_paren ["const", n, ">=", (toString (min : Int))]))); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (__kayo_fn_bracket __k_arg_4)) : Id String)
def __kayo_fn_render_variant (v : Variant) : Outcome String :=
  ((match v with | (Variant.Unit n) => (pure (__kayo_fn_paren [n, "unit"])) | (Variant.Tuple n ts) => (do let __k_arg_5 ← (do let __k_b_4 ← (do let __k_fl_0 ← (pure ts); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_3 ← (KayoBody.lift (__kayo_fn_render_ty t)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (KayoConcat.kConcat [n, "tuple"] __k_b_4)); pure (__kayo_fn_paren __k_arg_5)) | (Variant.Record n fs) => (do let __k_arg_7 ← (do let __k_b_6 ← (KayoBody.lift (__kayo_fn_render_field_tys fs)); pure (KayoConcat.kConcat [n, "record"] __k_b_6)); pure (__kayo_fn_paren __k_arg_7))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_render_data (d : DataDecl) : Outcome String :=
  ((match d with | (DataDecl.Struct n ps fs) => (do let __k_arg_2 ← (do let __k_el_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_render_field_tys fs)); pure (__kayo_fn_bracket __k_arg_0)); pure ["struct", n, (__kayo_fn_render_type_params ps), __k_el_1]); pure (__kayo_fn_join_space __k_arg_2)) | (DataDecl.Enum n ps vs) => (do let __k_arg_9 ← (do let __k_el_8 ← (do let __k_arg_7 ← (do let __k_fl_3 ← (pure vs); let __k_fi_4 ← (pure ([] : List String)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (do let __k_e_6 ← (KayoBody.lift (__kayo_fn_render_variant v)); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_4); pure (__kayo_fn_bracket __k_arg_7)); pure ["enum", n, (__kayo_fn_render_type_params ps), __k_el_8]); pure (__kayo_fn_join_space __k_arg_9))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_render_param (p : Param) : Outcome String :=
  ((match p with | (Param.Arg v t) => (do let __k_arg_1 ← (do let __k_el_0 ← (KayoBody.lift (__kayo_fn_render_ty t)); pure [(__kayo_fn_render_var v), __k_el_0]); pure (__kayo_fn_paren __k_arg_1))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_render_fn (f : CoreFn) : Outcome String :=
  ((match f with | (CoreFn.Fn n is_partial tps ps t req dec body) => (do let __k_arg_10 ← (do let __k_el_5 ← (do let __k_arg_4 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_3 ← (KayoBody.lift (__kayo_fn_render_param p)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (__kayo_fn_bracket __k_arg_4)); let __k_el_6 ← (KayoBody.lift (__kayo_fn_render_ty t)); let __k_el_7 ← (KayoBody.lift (__kayo_fn_render_maybe req)); let __k_el_8 ← (KayoBody.lift (__kayo_fn_render_maybe dec)); let __k_el_9 ← (KayoBody.lift (__kayo_fn_render_expr body)); pure ["fn", n, is_partial, (__kayo_fn_render_type_params tps), __k_el_5, __k_el_6, __k_el_7, __k_el_8, __k_el_9]); pure (__kayo_fn_join_space __k_arg_10))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_render_test (t : CoreTest) : Outcome String :=
  ((match t with | (CoreTest.Test n body) => (do let __k_arg_1 ← (do let __k_el_0 ← (KayoBody.lift (__kayo_fn_render_expr body)); pure ["test", n, __k_el_0]); pure (__kayo_fn_join_space __k_arg_1))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] def __kayo_fn_render_core_program (p : CoreProgram) : Outcome String :=
  ((match p with | (CoreProgram.Program datas consts fns tests) => (do let __k_arg_23 ← (do let __k_a_17 ← (do let __k_a_11 ← (do let __k_a_5 ← (do let __k_b_4 ← (do let __k_fl_0 ← (pure datas); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_e_3 ← (KayoBody.lift (__kayo_fn_render_data d)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (KayoConcat.kConcat ["core1"] __k_b_4)); let __k_b_10 ← (do let __k_fl_6 ← (pure consts); let __k_fi_7 ← (pure ([] : List String)); __k_fl_6.foldlM (fun __fold_acc_2 __fold_el_3 => (let c := __fold_el_3; (do let __k_e_9 ← (KayoBody.lift (__kayo_fn_render_const c)); pure (__fold_acc_2 ++ [__k_e_9])))) __k_fi_7); pure (KayoConcat.kConcat __k_a_5 __k_b_10)); let __k_b_16 ← (do let __k_fl_12 ← (pure fns); let __k_fi_13 ← (pure ([] : List String)); __k_fl_12.foldlM (fun __fold_acc_4 __fold_el_5 => (let f := __fold_el_5; (do let __k_e_15 ← (KayoBody.lift (__kayo_fn_render_fn f)); pure (__fold_acc_4 ++ [__k_e_15])))) __k_fi_13); pure (KayoConcat.kConcat __k_a_11 __k_b_16)); let __k_b_22 ← (do let __k_fl_18 ← (pure tests); let __k_fi_19 ← (pure ([] : List String)); __k_fl_18.foldlM (fun __fold_acc_6 __fold_el_7 => (let t := __fold_el_7; (do let __k_e_21 ← (KayoBody.lift (__kayo_fn_render_test t)); pure (__fold_acc_6 ++ [__k_e_21])))) __k_fi_19); pure (KayoConcat.kConcat __k_a_17 __k_b_22)); pure (__kayo_fn_join_space __k_arg_23))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] def __kayo_fn_lower_program_to_core_dump (checked : KChecked) : Outcome (Except String String) :=
  (KayoBody.finish ((do let __k_arg_2 ← (do let __k_arg_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_lower_program_typed checked)); KayoBody.err __k_tr_0); KayoBody.lift (__kayo_fn_render_core_program __k_arg_1)); pure (Except.ok __k_arg_2)) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_lower_kayo_to_core_typed (src : String) : Outcome (Except String CoreProgram) :=
  (KayoBody.finish ((let __k_scrut_0 := (__kayo_fn_KayoLang_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some prog) => (do let __k_arg_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_program_typed prog)); KayoBody.err __k_tr_1); KayoBody.lift (__kayo_fn_lower_program_typed __k_arg_2)))) : KayoBody Unit Unit String (Except String CoreProgram)) Except.error : KayoBody Unit Unit Empty (Except String CoreProgram)).run (fun _ => .timeout)

theorem lower_arith_raw_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step (__k + 1) (.call_lower_arith op a b ctx) =
      tagOutcome kayo_lower_allOut.ret_lower_arith (KayoProg.run (__kayo_body_lower_arith op a b ctx) (runFuel kayo_lower_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_arith op a b ctx) (runFuel kayo_lower_all_step __k) kayo_lower_allOut.ret_lower_arith

theorem lower_arith_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_arith_fuel (__k + 1) op a b ctx = KayoProg.run (__kayo_body_lower_arith op a b ctx) (runFuel kayo_lower_all_step __k) := by
  unfold __kayo_fn_lower_arith_fuel
  rw [lower_arith_raw_succ]
  cases KayoProg.run (__kayo_body_lower_arith op a b ctx) (runFuel kayo_lower_all_step __k) <;> rfl

theorem lower_arith_dispatch (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step __k (.call_lower_arith op a b ctx) = tagOutcome kayo_lower_allOut.ret_lower_arith (__kayo_fn_lower_arith_fuel __k op a b ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_arith_raw_succ, lower_arith_succ]

theorem lower_arith_request_eval {ε : Type} (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_arith (ε := ε) op a b ctx) (runFuel kayo_lower_all_step __k) =
      match __kayo_fn_lower_arith_fuel __k op a b ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_arith KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_arith_dispatch]
  cases __kayo_fn_lower_arith_fuel __k op a b ctx <;> rfl

theorem lower_block_raw_succ (__k : Nat) (b : KBlock) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step (__k + 1) (.call_lower_block b ctx) =
      tagOutcome kayo_lower_allOut.ret_lower_block (KayoProg.run (__kayo_body_lower_block b ctx) (runFuel kayo_lower_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_block b ctx) (runFuel kayo_lower_all_step __k) kayo_lower_allOut.ret_lower_block

theorem lower_block_succ (__k : Nat) (b : KBlock) (ctx : LowerCtx) :
    __kayo_fn_lower_block_fuel (__k + 1) b ctx = KayoProg.run (__kayo_body_lower_block b ctx) (runFuel kayo_lower_all_step __k) := by
  unfold __kayo_fn_lower_block_fuel
  rw [lower_block_raw_succ]
  cases KayoProg.run (__kayo_body_lower_block b ctx) (runFuel kayo_lower_all_step __k) <;> rfl

theorem lower_block_dispatch (__k : Nat) (b : KBlock) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step __k (.call_lower_block b ctx) = tagOutcome kayo_lower_allOut.ret_lower_block (__kayo_fn_lower_block_fuel __k b ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_block_raw_succ, lower_block_succ]

theorem lower_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_block (ε := ε) b ctx) (runFuel kayo_lower_all_step __k) =
      match __kayo_fn_lower_block_fuel __k b ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_block_dispatch]
  cases __kayo_fn_lower_block_fuel __k b ctx <;> rfl

theorem lower_compare_raw_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step (__k + 1) (.call_lower_compare op a b ctx) =
      tagOutcome kayo_lower_allOut.ret_lower_compare (KayoProg.run (__kayo_body_lower_compare op a b ctx) (runFuel kayo_lower_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_compare op a b ctx) (runFuel kayo_lower_all_step __k) kayo_lower_allOut.ret_lower_compare

theorem lower_compare_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_compare_fuel (__k + 1) op a b ctx = KayoProg.run (__kayo_body_lower_compare op a b ctx) (runFuel kayo_lower_all_step __k) := by
  unfold __kayo_fn_lower_compare_fuel
  rw [lower_compare_raw_succ]
  cases KayoProg.run (__kayo_body_lower_compare op a b ctx) (runFuel kayo_lower_all_step __k) <;> rfl

theorem lower_compare_dispatch (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step __k (.call_lower_compare op a b ctx) = tagOutcome kayo_lower_allOut.ret_lower_compare (__kayo_fn_lower_compare_fuel __k op a b ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_compare_raw_succ, lower_compare_succ]

theorem lower_compare_request_eval {ε : Type} (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_compare (ε := ε) op a b ctx) (runFuel kayo_lower_all_step __k) =
      match __kayo_fn_lower_compare_fuel __k op a b ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_compare KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_compare_dispatch]
  cases __kayo_fn_lower_compare_fuel __k op a b ctx <;> rfl

theorem lower_expr_raw_succ (__k : Nat) (e : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step (__k + 1) (.call_lower_expr e ctx) =
      tagOutcome kayo_lower_allOut.ret_lower_expr (KayoProg.run (__kayo_body_lower_expr e ctx) (runFuel kayo_lower_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_expr e ctx) (runFuel kayo_lower_all_step __k) kayo_lower_allOut.ret_lower_expr

theorem lower_expr_succ (__k : Nat) (e : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_expr_fuel (__k + 1) e ctx = KayoProg.run (__kayo_body_lower_expr e ctx) (runFuel kayo_lower_all_step __k) := by
  unfold __kayo_fn_lower_expr_fuel
  rw [lower_expr_raw_succ]
  cases KayoProg.run (__kayo_body_lower_expr e ctx) (runFuel kayo_lower_all_step __k) <;> rfl

theorem lower_expr_dispatch (__k : Nat) (e : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step __k (.call_lower_expr e ctx) = tagOutcome kayo_lower_allOut.ret_lower_expr (__kayo_fn_lower_expr_fuel __k e ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_expr_raw_succ, lower_expr_succ]

theorem lower_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_expr (ε := ε) e ctx) (runFuel kayo_lower_all_step __k) =
      match __kayo_fn_lower_expr_fuel __k e ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_expr_dispatch]
  cases __kayo_fn_lower_expr_fuel __k e ctx <;> rfl

theorem lower_if_raw_succ (__k : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step (__k + 1) (.call_lower_if e «cond» then_b else_opt ctx) =
      tagOutcome kayo_lower_allOut.ret_lower_if (KayoProg.run (__kayo_body_lower_if e «cond» then_b else_opt ctx) (runFuel kayo_lower_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_if e «cond» then_b else_opt ctx) (runFuel kayo_lower_all_step __k) kayo_lower_allOut.ret_lower_if

theorem lower_if_succ (__k : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) :
    __kayo_fn_lower_if_fuel (__k + 1) e «cond» then_b else_opt ctx = KayoProg.run (__kayo_body_lower_if e «cond» then_b else_opt ctx) (runFuel kayo_lower_all_step __k) := by
  unfold __kayo_fn_lower_if_fuel
  rw [lower_if_raw_succ]
  cases KayoProg.run (__kayo_body_lower_if e «cond» then_b else_opt ctx) (runFuel kayo_lower_all_step __k) <;> rfl

theorem lower_if_dispatch (__k : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step __k (.call_lower_if e «cond» then_b else_opt ctx) = tagOutcome kayo_lower_allOut.ret_lower_if (__kayo_fn_lower_if_fuel __k e «cond» then_b else_opt ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_if_raw_succ, lower_if_succ]

theorem lower_if_request_eval {ε : Type} (__k : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_if (ε := ε) e «cond» then_b else_opt ctx) (runFuel kayo_lower_all_step __k) =
      match __kayo_fn_lower_if_fuel __k e «cond» then_b else_opt ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_if KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_if_dispatch]
  cases __kayo_fn_lower_if_fuel __k e «cond» then_b else_opt ctx <;> rfl

theorem lower_inst_raw_succ (__k : Nat) (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step (__k + 1) (.call_lower_inst ts target ctx) =
      tagOutcome kayo_lower_allOut.ret_lower_inst (KayoProg.run (__kayo_body_lower_inst ts target ctx) (runFuel kayo_lower_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_inst ts target ctx) (runFuel kayo_lower_all_step __k) kayo_lower_allOut.ret_lower_inst

theorem lower_inst_succ (__k : Nat) (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_inst_fuel (__k + 1) ts target ctx = KayoProg.run (__kayo_body_lower_inst ts target ctx) (runFuel kayo_lower_all_step __k) := by
  unfold __kayo_fn_lower_inst_fuel
  rw [lower_inst_raw_succ]
  cases KayoProg.run (__kayo_body_lower_inst ts target ctx) (runFuel kayo_lower_all_step __k) <;> rfl

theorem lower_inst_dispatch (__k : Nat) (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step __k (.call_lower_inst ts target ctx) = tagOutcome kayo_lower_allOut.ret_lower_inst (__kayo_fn_lower_inst_fuel __k ts target ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_inst_raw_succ, lower_inst_succ]

theorem lower_inst_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_inst (ε := ε) ts target ctx) (runFuel kayo_lower_all_step __k) =
      match __kayo_fn_lower_inst_fuel __k ts target ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_inst KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_inst_dispatch]
  cases __kayo_fn_lower_inst_fuel __k ts target ctx <;> rfl

theorem lower_let_head_raw_succ (__k : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step (__k + 1) (.call_lower_let_head p ann rhs ctx) =
      tagOutcome kayo_lower_allOut.ret_lower_let_head (KayoProg.run (__kayo_body_lower_let_head p ann rhs ctx) (runFuel kayo_lower_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_let_head p ann rhs ctx) (runFuel kayo_lower_all_step __k) kayo_lower_allOut.ret_lower_let_head

theorem lower_let_head_succ (__k : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_let_head_fuel (__k + 1) p ann rhs ctx = KayoProg.run (__kayo_body_lower_let_head p ann rhs ctx) (runFuel kayo_lower_all_step __k) := by
  unfold __kayo_fn_lower_let_head_fuel
  rw [lower_let_head_raw_succ]
  cases KayoProg.run (__kayo_body_lower_let_head p ann rhs ctx) (runFuel kayo_lower_all_step __k) <;> rfl

theorem lower_let_head_dispatch (__k : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step __k (.call_lower_let_head p ann rhs ctx) = tagOutcome kayo_lower_allOut.ret_lower_let_head (__kayo_fn_lower_let_head_fuel __k p ann rhs ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_let_head_raw_succ, lower_let_head_succ]

theorem lower_let_head_request_eval {ε : Type} (__k : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_let_head (ε := ε) p ann rhs ctx) (runFuel kayo_lower_all_step __k) =
      match __kayo_fn_lower_let_head_fuel __k p ann rhs ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_let_head KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_let_head_dispatch]
  cases __kayo_fn_lower_let_head_fuel __k p ann rhs ctx <;> rfl

theorem lower_logical_raw_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step (__k + 1) (.call_lower_logical op a b ctx) =
      tagOutcome kayo_lower_allOut.ret_lower_logical (KayoProg.run (__kayo_body_lower_logical op a b ctx) (runFuel kayo_lower_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_logical op a b ctx) (runFuel kayo_lower_all_step __k) kayo_lower_allOut.ret_lower_logical

theorem lower_logical_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    __kayo_fn_lower_logical_fuel (__k + 1) op a b ctx = KayoProg.run (__kayo_body_lower_logical op a b ctx) (runFuel kayo_lower_all_step __k) := by
  unfold __kayo_fn_lower_logical_fuel
  rw [lower_logical_raw_succ]
  cases KayoProg.run (__kayo_body_lower_logical op a b ctx) (runFuel kayo_lower_all_step __k) <;> rfl

theorem lower_logical_dispatch (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    runFuel kayo_lower_all_step __k (.call_lower_logical op a b ctx) = tagOutcome kayo_lower_allOut.ret_lower_logical (__kayo_fn_lower_logical_fuel __k op a b ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_logical_raw_succ, lower_logical_succ]

theorem lower_logical_request_eval {ε : Type} (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_logical (ε := ε) op a b ctx) (runFuel kayo_lower_all_step __k) =
      match __kayo_fn_lower_logical_fuel __k op a b ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_logical KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_logical_dispatch]
  cases __kayo_fn_lower_logical_fuel __k op a b ctx <;> rfl

theorem lower_pattern_raw_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_pattern_step (__k + 1) (.call_lower_pattern p ty ctx) =
      tagOutcome kayo_lower_patternOut.ret_lower_pattern (KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) kayo_lower_patternOut.ret_lower_pattern

theorem lower_pattern_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_pattern_fuel (__k + 1) p ty ctx = KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) := by
  unfold __kayo_fn_lower_pattern_fuel
  rw [lower_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) <;> rfl

end KayoSpec
