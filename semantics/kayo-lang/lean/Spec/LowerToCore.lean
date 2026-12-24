module
public import Spec.LowerToCoreDecls
public import Spec.LowerToCoreCmp
public import Spec.LowerToCoreCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Syntax
public import Spec.Check
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_known (t : KType) : (Option KType) :=
  Id.run ((match t with | (KType.Any ) | (KType.Conflict ) => (pure Option.none) | _ => (pure (Option.some t))) : Id (Option KType))
def __kayo_fn_known_opt (t : (Option KType)) : (Option KType) :=
  (match t with | (Option.some x) => (__kayo_fn_known x) | Option.none => Option.none)
def __kayo_fn_bind_fresh (ctx : LowerCtx) (name : String) (ty : (Option KType)) : (Int × LowerCtx) :=
  Id.run ((let id := (ctx).next_id; (do let __k_lv_2 ← (let __k_scrut_1 := (__kayo_fn_known_opt ty); (match __k_scrut_1 with | (Option.some t) => (pure (KayoMap.insert (ctx).types name t)) | Option.none => (pure (KayoMap.remove (ctx).types name)))); (let types := __k_lv_2; (pure (id, ({ ctx with vars := (KayoMap.insert (ctx).vars name id), types := types, next_id := ((id : Int) + (1 : Int)) } : LowerCtx)))))) : Id (Int × LowerCtx))
def __kayo_checked_bind_fresh (ctx : LowerCtx) (name : String) (ty : (Option KType)) : KayoRes (Int × LowerCtx) :=
  (let id := (ctx).next_id; (do let __k_lv_2 ← (let __k_scrut_1 := (__kayo_fn_known_opt ty); (match __k_scrut_1 with | (Option.some t) => (pure (KayoMap.insert (ctx).types name t)) | Option.none => (pure (KayoMap.remove (ctx).types name)))); (let types := __k_lv_2; (do let __k_t2_4 ← (do let __k_sf_3 ← (KayoLift.kLift (KayoInt.kAdd id (1 : Int))); pure ({ ctx with vars := (KayoMap.insert (ctx).vars name id), types := types, next_id := __k_sf_3 } : LowerCtx)); pure (id, __k_t2_4)))))
def __kayo_fn_built_fields (ds : (List KFieldDecl)) (ty : KType) (ctx : LowerCtx) : Outcome (List KFieldDecl) :=
  ((do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_member_bindings (Option.some ty) (ctx).env)); KayoBody.lift (__kayo_fn_member_fields ds __k_arg_0)) : KayoBody Unit Unit Empty (List KFieldDecl)).run (fun _ => .timeout)
def __kayo_fn_infer (e : KExpr) (ctx : LowerCtx) : Outcome (Option KType) :=
  ((do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_infer_simple_expr_type e (ctx).env (ctx).types (KayoMap.empty : KayoMap String (Bool × KType)))); pure (__kayo_fn_known_opt __k_arg_0)) : KayoBody Unit Unit Empty (Option KType)).run (fun _ => .timeout)
def __kayo_fn_pick (expected : (Option KType)) (inferred : (Option KType)) : Outcome (Option KType) :=
  ((let __k_scrut_0 := ((__kayo_fn_known_opt expected), (__kayo_fn_known_opt inferred)); (match __k_scrut_0 with | ((Option.some a), (Option.some b)) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_merge_components a b)); (match __k_scrut_1 with | (KType.Conflict ) => (pure (Option.some a)) | m => (pure (__kayo_fn_known m)))) | ((Option.some a), Option.none) => (pure (Option.some a)) | (Option.none, b) => (pure b))) : KayoBody Unit Unit Empty (Option KType)).run (fun _ => .timeout)
@[expose] section
inductive kayo_settledIn where
  | call_settled (ts : (List KType))
inductive kayo_settledOut where
  | ret_settled : (List KType) → kayo_settledOut
abbrev __kayo_req_settled {ε : Type} (ts : (List KType)) : KayoBody kayo_settledIn kayo_settledOut ε (List KType) :=
  KayoBody.bind (KayoBody.request (.call_settled ts)) fun
    | .ret_settled v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settled (ts : (List KType)) : KayoBody kayo_settledIn kayo_settledOut Empty (List KType) :=
  (do let __k_fl_0 ← (pure ts); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_9 ← (match t with | (KType.LiteralRange _ _) => (pure KType.Int) | (KType.Generic n args) => (do let __k_ca_4 ← (do let __k_arg_3 ← ((__kayo_req_settled (__kayo_fn_type_list_vec args))); KayoLift.kLift (__kayo_fn_inferred_types __k_arg_3)); pure (KType.Generic n __k_ca_4)) | (KType.Tuple a rest) => (do let __k_ca_6 ← (do let __k_l_5 ← ((__kayo_req_settled [a])); pure (kayoListGetOr __k_l_5 (0 : UInt64) a)); let __k_ca_8 ← (do let __k_arg_7 ← ((__kayo_req_settled (__kayo_fn_type_list_vec rest))); KayoLift.kLift (__kayo_fn_inferred_types __k_arg_7)); pure (KType.Tuple __k_ca_6 __k_ca_8)) | _ => (pure t)); pure (__fold_acc_0 ++ [__k_e_9])))) __k_fi_1)
def kayo_settled_body : kayo_settledIn → KayoBody kayo_settledIn kayo_settledOut Empty kayo_settledOut
  | .call_settled ts => do let v ← __kayo_body_settled ts; pure (.ret_settled v)
def kayo_settled_step (r : kayo_settledIn → Outcome kayo_settledOut) (s : kayo_settledIn) := (kayo_settled_body s).run r
theorem kayo_settled_fuel_mono : FuelMono (runFuel kayo_settled_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settled_body)
def __kayo_fn_settled_fuel (fuel : Nat) (ts : (List KType)) : Outcome (List KType) := do
  match ← runFuel kayo_settled_step fuel (.call_settled ts) with
  | .ret_settled v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settled := @__kayo_fn_settled_fuel
def __kayo_fn_settled (ts : (List KType)) : Outcome (List KType) := __kayo_fn_settled_fuel defaultFuel ts
end
def __kayo_fn_built_ty (n : String) (e : KExpr) (ctx : LowerCtx) : Outcome KType :=
  ((if (!(KayoMap.contains ((ctx).env).type_params n)) then (pure (KType.Named n)) else (do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_infer e ctx)); KayoBody.lift (__kayo_fn_pick (ctx).expected __k_arg_0)); (match __k_scrut_1 with | (Option.some (KType.Generic m ts)) => (if (m == n) then (do let __k_ca_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_settled (__kayo_fn_type_list_vec ts))); KayoLift.kLift (__kayo_fn_inferred_types __k_arg_2)); pure (KType.Generic n __k_ca_3)) else (pure (KType.Named n))) | _ => (pure (KType.Named n))))) : KayoBody Unit Unit Empty KType).run (fun _ => .timeout)
def __kayo_fn_collection_arg_types (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) : Outcome (List KType) :=
  ((do let __k_lv_0 ← (match args with | (b :: _) => (KayoBody.lift (__kayo_fn_infer b ctx)) | [] => (pure Option.none)); (let base := __k_lv_0; (let elem := (__kayo_fn_type_arg base (0 : UInt64)); (let val := (__kayo_fn_type_arg base (1 : UInt64)); (let __k_scrut_3 := (ns, op); (match __k_scrut_3 with | ("List", "push") | ("Set", "insert") | ("Set", "contains") | ("Map", "get") | ("Map", "contains") | ("Map", "remove") => (pure [KType.Any, elem]) | ("List", "get") | ("List", "take") | ("List", "drop") | ("Str", "byte_at") | ("Bytes", "get") => (pure [KType.Any, KType.U64]) | ("List", "get_or") | ("List", "set") => (pure [KType.Any, KType.U64, elem]) | ("Map", "insert") | ("Map", "get_or") => (pure [KType.Any, elem, val]) | ("Str", "slice") | ("Bytes", "slice") => (pure [KType.Any, KType.U64, KType.U64]) | ("Bytes", "get_or") => (pure [KType.Any, KType.U64, KType.U8]) | ("Bytes", "zeros") => (pure [KType.U64]) | ("Bytes", "from_u8") => (pure [KType.U8]) | ("Bytes", "from_list") => (pure [(__kayo_fn_container_type "List" KType.U8)]) | _ => (pure ([] : List KType)))))))) : KayoBody Unit Unit Empty (List KType)).run (fun _ => .timeout)
def __kayo_fn_builtin_arg_types (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) : Outcome (List KType) :=
  ((let __k_scrut_0 := (__kayo_fn_conversion_source ns op); (match __k_scrut_0 with | (Option.some src) => (pure [src]) | Option.none => (let __k_scrut_1 := (__kayo_fn_integer_type ns); (match __k_scrut_1 with | (Option.some w) => (if (op == "from_hex") then (pure [KType.Str]) else (if (op == "sext") then (pure [w, KType.U32]) else (pure [w, w, w]))) | Option.none => (let __k_scrut_2 := (__kayo_fn_float_type ns); (match __k_scrut_2 with | (Option.some w) => (if (op == "from_bits") then (do let __k_el_3 ← (if (ns == "F32") then (pure KType.U32) else (pure KType.U64)); pure [__k_el_3]) else (pure [w, w])) | Option.none => (KayoBody.lift (__kayo_fn_collection_arg_types ns op args ctx)))))))) : KayoBody Unit Unit Empty (List KType)).run (fun _ => .timeout)
def __kayo_fn_unwrap_pub (item : KTopItem) : KTopItem :=
  (match item with | (KTopItem.Pub inner) => (__kayo_fn_unwrap_pub inner) | other => other)
termination_by structural item
def __kayo_fn_collect_consts (items : (List KTopItem)) (names : (KayoSet String)) (tys : (KayoMap String KType)) : KayoRes ((KayoSet String) × (KayoMap String KType)) :=
  (match items with | [] => (pure (names, tys)) | (raw :: rest) => (let __k_scrut_0 := (__kayo_fn_unwrap_pub raw); (match __k_scrut_0 with | (KTopItem.Const n ty _) => (KayoLift.kLift (__kayo_fn_collect_consts rest (KayoSet.insert names n) (KayoMap.insert tys n ty))) | _ => (KayoLift.kLift (__kayo_fn_collect_consts rest names tys)))))
def __kayo_fn_const_param (n : String) (min : Int) : String :=
  Id.run ((if (min == (0 : Int)) then (pure (KayoConcat.kConcat (KayoConcat.kConcat "(const " n) ")")) else (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(const " n) " >= ") (toString (min : Int))) ")"))) : Id String)
def __kayo_fn_join_space (xs : (List String)) : String :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ""); __k_fl_0.foldlM (fun acc s => (if (acc == "") then (pure s) else (if (s == "") then (pure acc) else (pure (KayoConcat.kConcat (KayoConcat.kConcat acc " ") s))))) __k_fi_1) : Id String)
def __kayo_fn_data_ty (n : String) (args : (List String)) (ctx : LowerCtx) : String :=
  Id.run ((do let __k_lv_0 ← (if (KayoMap.contains ((ctx).env).struct_fields n) then (pure (KayoConcat.kConcat "Struct " n)) else (if (KayoMap.contains ((ctx).env).variants n) then (pure (KayoConcat.kConcat "Enum " n)) else (pure (KayoConcat.kConcat "Param " n)))); (let head := __k_lv_0; (pure (KayoConcat.kConcat (KayoConcat.kConcat "[" (__kayo_fn_join_space (KayoConcat.kConcat [head] args))) "]")))) : Id String)
@[expose] section
inductive kayo_determinedIn where
  | call_determined (t : KType)
inductive kayo_determinedOut where
  | ret_determined : Bool → kayo_determinedOut
abbrev __kayo_req_determined {ε : Type} (t : KType) : KayoBody kayo_determinedIn kayo_determinedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_determined t)) fun
    | .ret_determined v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_determined (t : KType) : KayoBody kayo_determinedIn kayo_determinedOut Empty Bool :=
  (match t with | (KType.Any ) | (KType.Conflict ) => (pure false) | (KType.Generic _ args) => (do let __k_fl_0 ← (pure (__kayo_fn_type_list_vec args)); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun ok x => (if ok then ((__kayo_req_determined x)) else pure false)) __k_fi_1) | (KType.Tuple a rest) => (do let __k_fl_2 ← (pure (__kayo_fn_type_list_vec rest)); let __k_fi_3 ← ((__kayo_req_determined a)); __k_fl_2.foldlM (fun ok x => (if ok then ((__kayo_req_determined x)) else pure false)) __k_fi_3) | _ => (pure true))
def kayo_determined_body : kayo_determinedIn → KayoBody kayo_determinedIn kayo_determinedOut Empty kayo_determinedOut
  | .call_determined t => do let v ← __kayo_body_determined t; pure (.ret_determined v)
def kayo_determined_step (r : kayo_determinedIn → Outcome kayo_determinedOut) (s : kayo_determinedIn) := (kayo_determined_body s).run r
theorem kayo_determined_fuel_mono : FuelMono (runFuel kayo_determined_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_determined_body)
def __kayo_fn_determined_fuel (fuel : Nat) (t : KType) : Outcome Bool := do
  match ← runFuel kayo_determined_step fuel (.call_determined t) with
  | .ret_determined v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_determined := @__kayo_fn_determined_fuel
def __kayo_fn_determined (t : KType) : Outcome Bool := __kayo_fn_determined_fuel defaultFuel t
end
def __kayo_fn_expected_or_inferred (e : KExpr) (ctx : LowerCtx) : Outcome (Option KType) :=
  ((let __k_scrut_0 := (ctx).expected; (match __k_scrut_0 with | (Option.some _) => (pure (ctx).expected) | Option.none => (KayoBody.lift (__kayo_fn_infer e ctx)))) : KayoBody Unit Unit Empty (Option KType)).run (fun _ => .timeout)
def __kayo_fn_expecting (ctx : LowerCtx) (t : (Option KType)) : LowerCtx :=
  Id.run ((pure ({ ctx with expected := (__kayo_fn_known_opt t) } : LowerCtx)) : Id LowerCtx)
def __kayo_fn_expecting_ty (ctx : LowerCtx) (t : KType) : LowerCtx :=
  (__kayo_fn_expecting ctx (Option.some t))
def __kayo_fn_is_container (n : String) : Bool :=
  Id.run ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (n == "List") then pure true else (pure (n == "Option"))); if __k_sc_0 then pure true else (pure (n == "Set"))); if __k_sc_1 then pure true else (pure (n == "Map"))); if __k_sc_2 then pure true else (pure (n == "Result"))) : Id Bool)
def __kayo_fn_spaced (xs : (List String)) : String :=
  Id.run ((if ((UInt64.ofNat (xs).length) == (0 : UInt64)) then (pure "") else (pure (KayoConcat.kConcat " " (__kayo_fn_join_space xs)))) : Id String)
def __kayo_fn_nat_ty (t : KType) : Outcome String :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_v2_nat_form t)); (match __k_scrut_0 with | (Option.some form) => (do let __k_a_6 ← (do let __k_b_5 ← (do let __k_arg_4 ← (do let __k_fl_1 ← (pure (form).terms); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (pure (__fold_acc_0 ++ [(KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" (e).fst) " ") (toString ((e).snd : Int))) ")")])))) __k_fi_2); pure (__kayo_fn_spaced __k_arg_4)); pure (KayoConcat.kConcat (KayoConcat.kConcat "(nat " (toString ((form).constant : Int))) __k_b_5)); pure (KayoConcat.kConcat __k_a_6 ")")) | Option.none => (pure "Unknown"))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] section
inductive kayo_pair_tyIn where
  | call_pair_ty (xs : (List String))
inductive kayo_pair_tyOut where
  | ret_pair_ty : String → kayo_pair_tyOut
abbrev __kayo_req_pair_ty {ε : Type} (xs : (List String)) : KayoBody kayo_pair_tyIn kayo_pair_tyOut ε String :=
  KayoBody.bind (KayoBody.request (.call_pair_ty xs)) fun
    | .ret_pair_ty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_pair_ty (xs : (List String)) : KayoBody kayo_pair_tyIn kayo_pair_tyOut Empty String :=
  (match xs with | [] => (pure "Unit") | [x] => (pure x) | (x :: rest) => (do let __k_a_1 ← (do let __k_b_0 ← ((__kayo_req_pair_ty rest)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "[Pair " x) " ") __k_b_0)); pure (KayoConcat.kConcat __k_a_1 "]")))
def kayo_pair_ty_body : kayo_pair_tyIn → KayoBody kayo_pair_tyIn kayo_pair_tyOut Empty kayo_pair_tyOut
  | .call_pair_ty xs => do let v ← __kayo_body_pair_ty xs; pure (.ret_pair_ty v)
def kayo_pair_ty_step (r : kayo_pair_tyIn → Outcome kayo_pair_tyOut) (s : kayo_pair_tyIn) := (kayo_pair_ty_body s).run r
theorem kayo_pair_ty_fuel_mono : FuelMono (runFuel kayo_pair_ty_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pair_ty_body)
def __kayo_fn_pair_ty_fuel (fuel : Nat) (xs : (List String)) : Outcome String := do
  match ← runFuel kayo_pair_ty_step fuel (.call_pair_ty xs) with
  | .ret_pair_ty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pair_ty := @__kayo_fn_pair_ty_fuel
def __kayo_fn_pair_ty (xs : (List String)) : Outcome String := __kayo_fn_pair_ty_fuel defaultFuel xs
end
def __kayo_fn_width_name (t : KType) : (Option String) :=
  Id.run ((match t with | (KType.U8 ) => (pure (Option.some "U8")) | (KType.U16 ) => (pure (Option.some "U16")) | (KType.U32 ) => (pure (Option.some "U32")) | (KType.U64 ) => (pure (Option.some "U64")) | (KType.I64 ) => (pure (Option.some "I64")) | (KType.U256 ) => (pure (Option.some "U256")) | (KType.Int ) | (KType.LiteralRange _ _) => (pure (Option.some "Int")) | (KType.F32 ) => (pure (Option.some "F32")) | (KType.F64 ) => (pure (Option.some "F64")) | _ => (pure Option.none)) : Id (Option String))
def __kayo_fn_scalar_atom (t : KType) : (Option String) :=
  (match t with | (KType.Bool ) => (Option.some "Bool") | (KType.Str ) => (Option.some "Str") | (KType.Bytes ) => (Option.some "Bytes") | (KType.Unit ) => (Option.some "Unit") | _ => (__kayo_fn_width_name t))
@[expose] section
inductive kayo_expr_tyIn where
  | call_expr_ty (t : (Option KType)) (ctx : LowerCtx)
inductive kayo_expr_tyOut where
  | ret_expr_ty : String → kayo_expr_tyOut
abbrev __kayo_req_expr_ty {ε : Type} (t : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_expr_tyIn kayo_expr_tyOut ε String :=
  KayoBody.bind (KayoBody.request (.call_expr_ty t ctx)) fun
    | .ret_expr_ty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_expr_ty (t : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_expr_tyIn kayo_expr_tyOut Empty String :=
  (let __k_scrut_0 := (__kayo_fn_known_opt t); (match __k_scrut_0 with | Option.none => (pure "Unknown") | (Option.some ty) => (let __k_scrut_1 := (__kayo_fn_scalar_atom ty); (match __k_scrut_1 with | (Option.some a) => (pure a) | Option.none => (match ty with | (KType.NatLit _) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (KayoBody.lift (__kayo_fn_nat_ty ty)) | (KType.Named n) => (if (KayoMap.contains ((ctx).env).nat_bounds n) then (KayoBody.lift (__kayo_fn_nat_ty ty)) else (pure (__kayo_fn_data_ty n ([] : List String) ctx))) | (KType.Generic n args) => (do let __k_lv_6 ← (do let __k_fl_2 ← (pure (__kayo_fn_type_list_vec args)); let __k_fi_3 ← (pure ([] : List String)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_e_5 ← ((__kayo_req_expr_ty (Option.some a) ctx)); pure (__fold_acc_0 ++ [__k_e_5])))) __k_fi_3); (let xs := __k_lv_6; (if (__kayo_fn_is_container n) then (pure (KayoConcat.kConcat (KayoConcat.kConcat "[" (__kayo_fn_join_space (KayoConcat.kConcat [n] xs))) "]")) else (pure (__kayo_fn_data_ty n xs ctx))))) | (KType.Tuple first rest) => (do let __k_arg_11 ← (do let __k_fl_7 ← (pure (KayoConcat.kConcat [first] (__kayo_fn_type_list_vec rest))); let __k_fi_8 ← (pure ([] : List String)); __k_fl_7.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_10 ← ((__kayo_req_expr_ty (Option.some x) ctx)); pure (__fold_acc_2 ++ [__k_e_10])))) __k_fi_8); KayoBody.lift (__kayo_fn_pair_ty __k_arg_11)) | _ => (pure "Unknown"))))))
def kayo_expr_ty_body : kayo_expr_tyIn → KayoBody kayo_expr_tyIn kayo_expr_tyOut Empty kayo_expr_tyOut
  | .call_expr_ty t ctx => do let v ← __kayo_body_expr_ty t ctx; pure (.ret_expr_ty v)
def kayo_expr_ty_step (r : kayo_expr_tyIn → Outcome kayo_expr_tyOut) (s : kayo_expr_tyIn) := (kayo_expr_ty_body s).run r
theorem kayo_expr_ty_fuel_mono : FuelMono (runFuel kayo_expr_ty_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_expr_ty_body)
def __kayo_fn_expr_ty_fuel (fuel : Nat) (t : (Option KType)) (ctx : LowerCtx) : Outcome String := do
  match ← runFuel kayo_expr_ty_step fuel (.call_expr_ty t ctx) with
  | .ret_expr_ty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_expr_ty := @__kayo_fn_expr_ty_fuel
def __kayo_fn_expr_ty (t : (Option KType)) (ctx : LowerCtx) : Outcome String := __kayo_fn_expr_ty_fuel defaultFuel t ctx
end
@[expose] section
inductive kayo_sig_tyIn where
  | call_sig_ty (t : KType) (nats : (KayoMap String Int))
inductive kayo_sig_tyOut where
  | ret_sig_ty : String → kayo_sig_tyOut
abbrev __kayo_req_sig_ty {ε : Type} (t : KType) (nats : (KayoMap String Int)) : KayoBody kayo_sig_tyIn kayo_sig_tyOut ε String :=
  KayoBody.bind (KayoBody.request (.call_sig_ty t nats)) fun
    | .ret_sig_ty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_sig_ty (t : KType) (nats : (KayoMap String Int)) : KayoBody kayo_sig_tyIn kayo_sig_tyOut Empty String :=
  (let __k_scrut_0 := (__kayo_fn_scalar_atom t); (match __k_scrut_0 with | (Option.some a) => (pure a) | Option.none => (match t with | (KType.NatLit _) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (KayoBody.lift (__kayo_fn_nat_ty t)) | (KType.Named n) => (if (KayoMap.contains nats n) then (KayoBody.lift (__kayo_fn_nat_ty t)) else (pure (KayoConcat.kConcat (KayoConcat.kConcat "[Named " n) "]"))) | (KType.Generic n args) => (do let __k_lv_5 ← (do let __k_fl_1 ← (pure (__kayo_fn_type_list_vec args)); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_e_4 ← ((__kayo_req_sig_ty a nats)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_2); (let xs := __k_lv_5; (if (__kayo_fn_is_container n) then (pure (KayoConcat.kConcat (KayoConcat.kConcat "[" (__kayo_fn_join_space (KayoConcat.kConcat [n] xs))) "]")) else (pure (KayoConcat.kConcat (KayoConcat.kConcat "[" (__kayo_fn_join_space (KayoConcat.kConcat [(KayoConcat.kConcat "Named " n)] xs))) "]"))))) | (KType.Tuple first rest) => (do let __k_arg_10 ← (do let __k_fl_6 ← (pure (KayoConcat.kConcat [first] (__kayo_fn_type_list_vec rest))); let __k_fi_7 ← (pure ([] : List String)); __k_fl_6.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_9 ← ((__kayo_req_sig_ty x nats)); pure (__fold_acc_2 ++ [__k_e_9])))) __k_fi_7); KayoBody.lift (__kayo_fn_pair_ty __k_arg_10)) | _ => (pure "Unknown"))))
def kayo_sig_ty_body : kayo_sig_tyIn → KayoBody kayo_sig_tyIn kayo_sig_tyOut Empty kayo_sig_tyOut
  | .call_sig_ty t nats => do let v ← __kayo_body_sig_ty t nats; pure (.ret_sig_ty v)
def kayo_sig_ty_step (r : kayo_sig_tyIn → Outcome kayo_sig_tyOut) (s : kayo_sig_tyIn) := (kayo_sig_ty_body s).run r
theorem kayo_sig_ty_fuel_mono : FuelMono (runFuel kayo_sig_ty_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_sig_ty_body)
def __kayo_fn_sig_ty_fuel (fuel : Nat) (t : KType) (nats : (KayoMap String Int)) : Outcome String := do
  match ← runFuel kayo_sig_ty_step fuel (.call_sig_ty t nats) with
  | .ret_sig_ty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sig_ty := @__kayo_fn_sig_ty_fuel
def __kayo_fn_sig_ty (t : KType) (nats : (KayoMap String Int)) : Outcome String := __kayo_fn_sig_ty_fuel defaultFuel t nats
end
@[expose] section
inductive kayo_field_decl_sigsIn where
  | call_field_decl_sigs (fs : (List KFieldDecl)) (nats : (KayoMap String Int))
inductive kayo_field_decl_sigsOut where
  | ret_field_decl_sigs : (List String) → kayo_field_decl_sigsOut
abbrev __kayo_req_field_decl_sigs {ε : Type} (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) : KayoBody kayo_field_decl_sigsIn kayo_field_decl_sigsOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_field_decl_sigs fs nats)) fun
    | .ret_field_decl_sigs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_field_decl_sigs (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) : KayoBody kayo_field_decl_sigsIn kayo_field_decl_sigsOut Empty (List String) :=
  (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let fd := __fold_el_1; (do let __k_e_8 ← (do let __k_lv_3 ← (pure fd); (match __k_lv_3 with | KFieldDecl.Field __k_cv_6 __k_cv_7 => (let fnm := __k_cv_6; (let fty := __k_cv_7; (do let __k_a_5 ← (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_sig_ty fty nats)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" fnm) " ") __k_b_4)); pure (KayoConcat.kConcat __k_a_5 ")")))))); pure (__fold_acc_0 ++ [__k_e_8])))) __k_fi_1)
def kayo_field_decl_sigs_body : kayo_field_decl_sigsIn → KayoBody kayo_field_decl_sigsIn kayo_field_decl_sigsOut Empty kayo_field_decl_sigsOut
  | .call_field_decl_sigs fs nats => do let v ← __kayo_body_field_decl_sigs fs nats; pure (.ret_field_decl_sigs v)
def kayo_field_decl_sigs_step (r : kayo_field_decl_sigsIn → Outcome kayo_field_decl_sigsOut) (s : kayo_field_decl_sigsIn) := (kayo_field_decl_sigs_body s).run r
theorem kayo_field_decl_sigs_fuel_mono : FuelMono (runFuel kayo_field_decl_sigs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_field_decl_sigs_body)
def __kayo_fn_field_decl_sigs_fuel (fuel : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) : Outcome (List String) := do
  match ← runFuel kayo_field_decl_sigs_step fuel (.call_field_decl_sigs fs nats) with
  | .ret_field_decl_sigs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_field_decl_sigs := @__kayo_fn_field_decl_sigs_fuel
def __kayo_fn_field_decl_sigs (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) : Outcome (List String) := __kayo_fn_field_decl_sigs_fuel defaultFuel fs nats
end
def __kayo_fn_find_decreases (attrs : (List KAttr)) : KayoRes (Option KExpr) :=
  (match attrs with | [] => (pure Option.none) | ((KAttr.Decreases e) :: _) => (pure (Option.some e)) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_find_decreases rest)))
def __kayo_fn_float_is_f32 (s : String) (hint : (Option KType)) : Bool :=
  Id.run ((if (kayoStrEndsWith s "f32") then (pure true) else (if (kayoStrEndsWith s "f64") then (pure false) else (pure (hint == (Option.some KType.F32))))) : Id Bool)
def __kayo_fn_float_bits (s : String) (hint : (Option KType)) : Outcome String :=
  ((let is32 := (__kayo_fn_float_is_f32 s hint); (do let __k_a_1 ← (if is32 then (pure "F32 ") else (pure "F64 ")); let __k_b_3 ← (do let __k_iv_2 ← (KayoBody.lift (__kayo_fn_parse_float_lit_bits s is32)); pure (toString (__k_iv_2 : Int))); pure (KayoConcat.kConcat __k_a_1 __k_b_3))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_float_builtin (w : String) (op : String) : (Option String) :=
  Id.run ((match op with | "from_bits" => (pure (Option.some (KayoConcat.kConcat "FloatFromBits " w))) | "to_bits" => (pure (Option.some (KayoConcat.kConcat "FloatToBits " w))) | "is_nan" => (pure (Option.some (KayoConcat.kConcat "FloatIsNaN " w))) | "is_infinite" => (pure (Option.some (KayoConcat.kConcat "FloatIsInfinite " w))) | "neg" => (pure (Option.some (KayoConcat.kConcat "FloatNeg " w))) | "abs" => (pure (Option.some (KayoConcat.kConcat "FloatAbs " w))) | "sqrt" => (pure (Option.some (KayoConcat.kConcat "FloatSqrt " w))) | "add" => (pure (Option.some (KayoConcat.kConcat "FloatAdd " w))) | "sub" => (pure (Option.some (KayoConcat.kConcat "FloatSub " w))) | "mul" => (pure (Option.some (KayoConcat.kConcat "FloatMul " w))) | "div" => (pure (Option.some (KayoConcat.kConcat "FloatDiv " w))) | "rem" => (pure (Option.some (KayoConcat.kConcat "FloatRem " w))) | "ieee_eq" => (pure (Option.some (KayoConcat.kConcat "FloatIeeeEq " w))) | "ieee_lt" => (pure (Option.some (KayoConcat.kConcat "FloatIeeeLt " w))) | "ieee_le" => (pure (Option.some (KayoConcat.kConcat "FloatIeeeLe " w))) | "ieee_gt" => (pure (Option.some (KayoConcat.kConcat "FloatIeeeGt " w))) | "ieee_ge" => (pure (Option.some (KayoConcat.kConcat "FloatIeeeGe " w))) | "to_f64" => (if (w == "F32") then (pure (Option.some "FloatCast F32 F64")) else (pure Option.none)) | "to_f32" => (if (w == "F64") then (pure (Option.some "FloatCast F64 F32")) else (pure Option.none)) | _ => (pure Option.none)) : Id (Option String))
def __kayo_fn_float_node (s : String) (hint : (Option KType)) : Outcome String :=
  ((do let __k_lv_0 ← (if (__kayo_fn_float_is_f32 s hint) then (pure "F32") else (pure "F64")); (let w := __k_lv_0; (do let __k_a_2 ← (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_float_bits s hint)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" w) " float ") __k_b_1)); pure (KayoConcat.kConcat __k_a_2 ")")))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_has_guard (arms : (List KMatchArm)) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure arms); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc arm => (match arm with | (KMatchArm.Arm _ (Option.some _) _) => (pure true) | (KMatchArm.Arm _ Option.none _) => (pure acc))) __k_fi_1)
def __kayo_fn_has_spread (items : (List KListElem)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc el => (match el with | (KListElem.Spread _) => (pure true) | (KListElem.Expr _) => (pure acc))) __k_fi_1) : Id Bool)
def __kayo_fn_head_ty (ts : (List KType)) : KayoRes (Option KType) :=
  (match ts with | (t :: _) => (pure (__kayo_fn_known t)) | [] => (pure Option.none))
def __kayo_fn_hint_struct_fields (hint : (Option KType)) (env : CheckEnv) : (List KFieldDecl) :=
  Id.run ((match hint with | (Option.some (KType.Named n)) | (Option.some (KType.Generic n _)) => (pure (KayoMap.getOr (env).struct_fields n ([] : List KFieldDecl))) | _ => (pure ([] : List KFieldDecl))) : Id (List KFieldDecl))
def __kayo_fn_int_builtin (w : String) (op : String) : (Option String) :=
  Id.run ((match op with | "wrapping_add" => (pure (Option.some (KayoConcat.kConcat "IntWrappingAdd " w))) | "wrapping_sub" => (pure (Option.some (KayoConcat.kConcat "IntWrappingSub " w))) | "wrapping_mul" => (pure (Option.some (KayoConcat.kConcat "IntWrappingMul " w))) | "checked_add" => (pure (Option.some (KayoConcat.kConcat "IntCheckedAdd " w))) | "checked_sub" => (pure (Option.some (KayoConcat.kConcat "IntCheckedSub " w))) | "checked_mul" => (pure (Option.some (KayoConcat.kConcat "IntCheckedMul " w))) | "checked_div" => (pure (Option.some (KayoConcat.kConcat "IntCheckedDiv " w))) | "checked_rem" => (pure (Option.some (KayoConcat.kConcat "IntCheckedRem " w))) | "trunc_div" => (pure (Option.some (KayoConcat.kConcat "IntTruncDiv " w))) | "trunc_rem" => (pure (Option.some (KayoConcat.kConcat "IntTruncRem " w))) | "saturating_add" => (pure (Option.some (KayoConcat.kConcat "IntSaturatingAdd " w))) | "saturating_sub" => (pure (Option.some (KayoConcat.kConcat "IntSaturatingSub " w))) | "saturating_mul" => (pure (Option.some (KayoConcat.kConcat "IntSaturatingMul " w))) | "to_str" => (pure (Option.some (KayoConcat.kConcat "IntToStr " w))) | "clz" => (pure (Option.some (KayoConcat.kConcat "IntClz " w))) | "ctz" => (pure (Option.some (KayoConcat.kConcat "IntCtz " w))) | "popcnt" => (pure (Option.some (KayoConcat.kConcat "IntPopcnt " w))) | "rotl" => (pure (Option.some (KayoConcat.kConcat "IntRotl " w))) | "rotr" => (pure (Option.some (KayoConcat.kConcat "IntRotr " w))) | "lt_s" => (pure (Option.some (KayoConcat.kConcat "IntLtS " w))) | "le_s" => (pure (Option.some (KayoConcat.kConcat "IntLeS " w))) | "gt_s" => (pure (Option.some (KayoConcat.kConcat "IntGtS " w))) | "ge_s" => (pure (Option.some (KayoConcat.kConcat "IntGeS " w))) | "div_s" => (pure (Option.some (KayoConcat.kConcat "IntDivS " w))) | "rem_s" => (pure (Option.some (KayoConcat.kConcat "IntRemS " w))) | "checked_div_s" => (pure (Option.some (KayoConcat.kConcat "IntCheckedDivS " w))) | "checked_rem_s" => (pure (Option.some (KayoConcat.kConcat "IntCheckedRemS " w))) | "shr_s_masked" => (pure (Option.some (KayoConcat.kConcat "IntShrSMasked " w))) | "shr_s_sat" => (pure (Option.some (KayoConcat.kConcat "IntShrSSat " w))) | "sext" => (pure (Option.some (KayoConcat.kConcat "IntSext " w))) | "to_u8" => (pure (Option.some (KayoConcat.kConcat (KayoConcat.kConcat "IntCast " w) " U8"))) | "to_u16" => (pure (Option.some (KayoConcat.kConcat (KayoConcat.kConcat "IntCast " w) " U16"))) | "to_u32" => (pure (Option.some (KayoConcat.kConcat (KayoConcat.kConcat "IntCast " w) " U32"))) | "to_u64" => (pure (Option.some (KayoConcat.kConcat (KayoConcat.kConcat "IntCast " w) " U64"))) | "to_i64" => (pure (Option.some (KayoConcat.kConcat (KayoConcat.kConcat "IntCast " w) " I64"))) | "to_u256" => (pure (Option.some (KayoConcat.kConcat (KayoConcat.kConcat "IntCast " w) " U256"))) | "to_int" => (pure (Option.some (KayoConcat.kConcat (KayoConcat.kConcat "IntCast " w) " Int"))) | _ => (pure Option.none)) : Id (Option String))
def __kayo_fn_is_numeric (t : KType) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_fixed_integer t) then pure true else (pure (t == KType.Int))); if __k_sc_0 then pure true else (pure (t == KType.F32))); if __k_sc_1 then pure true else (pure (t == KType.F64))) : Id Bool)
def __kayo_fn_literal_ty (expected : (Option KType)) : KType :=
  Id.run ((match expected with | (Option.some t) => (do let __k_if_0 ← (if (__kayo_fn_fixed_integer t) then pure true else (pure (t == KType.Int))); if __k_if_0 then (pure t) else (pure KType.Int)) | Option.none => (pure KType.Int)) : Id KType)
def __kayo_fn_numeric_expected (expected : (Option KType)) : (Option KType) :=
  (match expected with | (Option.some x) => (if (__kayo_fn_is_numeric x) then (Option.some x) else Option.none) | Option.none => Option.none)
def __kayo_fn_operand_ty (a : KExpr) (b : KExpr) (expected : (Option KType)) (ctx : LowerCtx) : Outcome (Option KType) :=
  ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_infer_simple_expr_type a (ctx).env (ctx).types (KayoMap.empty : KayoMap String (Bool × KType)))); pure (__kayo_fn_component_type __k_arg_0)); (let ta := __k_lv_1; (do let __k_lv_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_infer_simple_expr_type b (ctx).env (ctx).types (KayoMap.empty : KayoMap String (Bool × KType)))); pure (__kayo_fn_component_type __k_arg_2)); (let tb := __k_lv_3; (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_merge_components ta tb)); (match __k_scrut_4 with | (KType.LiteralRange _ _) => (let __k_scrut_5 := (__kayo_fn_numeric_expected expected); (match __k_scrut_5 with | (Option.some x) => (pure (Option.some x)) | Option.none => (pure (Option.some KType.Int)))) | (KType.Any ) | (KType.Conflict ) => (pure (__kayo_fn_numeric_expected expected)) | t => (pure (Option.some t)))))))) : KayoBody Unit Unit Empty (Option KType)).run (fun _ => .timeout)
def __kayo_fn_pat_binder (name : String) (ps : PatScope) : (Bool × (Int × PatScope)) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get (ps).binders name); (match __k_scrut_0 with | (Option.some id) => (pure (true, (id, ps))) | Option.none => (do let __k_lv_2 ← (let __k_scrut_1 := (KayoMap.get (ps).seed name); (match __k_scrut_1 with | (Option.some sid) => (pure (sid, (ps).outer)) | Option.none => (pure (((ps).outer).next_id, ({ (ps).outer with next_id := ((((ps).outer).next_id : Int) + (1 : Int)) } : LowerCtx))))); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let id := __k_p1_3; (let outer := __k_p2_4; (pure (false, (id, ({ ps with outer := outer, binders := (KayoMap.insert (ps).binders name id) } : PatScope)))))))))) : Id (Bool × (Int × PatScope)))
def __kayo_checked_pat_binder (name : String) (ps : PatScope) : KayoRes (Bool × (Int × PatScope)) :=
  (let __k_scrut_0 := (KayoMap.get (ps).binders name); (match __k_scrut_0 with | (Option.some id) => (pure (true, (id, ps))) | Option.none => (do let __k_lv_4 ← (let __k_scrut_1 := (KayoMap.get (ps).seed name); (match __k_scrut_1 with | (Option.some sid) => (pure (sid, (ps).outer)) | Option.none => (do let __k_t2_3 ← (do let __k_sf_2 ← (KayoLift.kLift (KayoInt.kAdd ((ps).outer).next_id (1 : Int))); pure ({ (ps).outer with next_id := __k_sf_2 } : LowerCtx)); pure (((ps).outer).next_id, __k_t2_3)))); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let id := __k_p1_5; (let outer := __k_p2_6; (pure (false, (id, ({ ps with outer := outer, binders := (KayoMap.insert (ps).binders name id) } : PatScope))))))))))
def __kayo_fn_lower_bit_parts (bfs : (List KBitField)) (ps : PatScope) (acc : (List String)) : Outcome (Except String ((List String) × PatScope)) :=
  ((match bfs with | [] => (pure (Except.ok (acc, ps))) | ((KBitField.Lit n w) :: rest) => (KayoBody.lift (__kayo_fn_lower_bit_parts rest ps (acc ++ [(KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "lit " (toString (n : Int))) " ") (toString (w : Int)))]))) | ((KBitField.HexLit h w) :: rest) => (do let __k_arg_5 ← (do let __k_e_4 ← (do let __k_a_3 ← (do let __k_a_2 ← (do let __k_b_1 ← (do let __k_iv_0 ← (KayoBody.lift (__kayo_fn_hex_integer h)); pure (toString (__k_iv_0 : Int))); pure (KayoConcat.kConcat "lit " __k_b_1)); pure (KayoConcat.kConcat __k_a_2 " ")); pure (KayoConcat.kConcat __k_a_3 (toString (w : Int)))); pure (acc ++ [__k_e_4])); KayoBody.lift (__kayo_fn_lower_bit_parts rest ps __k_arg_5)) | ((KBitField.Var name w) :: rest) => (do let __k_lv_6 ← (KayoLift.kLift (__kayo_checked_pat_binder name ps)); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let seen := __k_p1_7; (let __k_p1_9 := (__k_p2_8).1; let __k_p2_10 := (__k_p2_8).2; (let id := __k_p1_9; (let ps1 := __k_p2_10; (if seen then (pure (Except.error "unsupported:repeated-bits-binder")) else (KayoBody.lift (__kayo_fn_lower_bit_parts rest ps1 (acc ++ [(KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "take " (toString (id : Int))) " ") (toString (w : Int)))]))))))))))) : KayoBody Unit Unit Empty (Except String ((List String) × PatScope))).run (fun _ => .timeout)
def __kayo_fn_tail_tys (ts : (List KType)) : KayoRes (List KType) :=
  (match ts with | (_ :: rest) => (pure rest) | [] => (pure ([] : List KType)))
def __kayo_fn_lower_signed (n : Int) : String :=
  Id.run ((if (decide (n < (0 : Int))) then (pure (KayoConcat.kConcat "- " (toString ((((0 : Int) : Int) - n) : Int)))) else (pure (toString (n : Int)))) : Id String)
def __kayo_checked_lower_signed (n : Int) : KayoRes String :=
  (if (decide (n < (0 : Int))) then (do let __k_b_1 ← (do let __k_iv_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) n)); pure (toString (__k_iv_0 : Int))); pure (KayoConcat.kConcat "- " __k_b_1)) else (pure (toString (n : Int))))
def __kayo_fn_tuple_parts (t : (Option KType)) : (List KType) :=
  Id.run ((match t with | (Option.some (KType.Tuple first rest)) => (pure (KayoConcat.kConcat [first] (__kayo_fn_type_list_vec rest))) | _ => (pure ([] : List KType))) : Id (List KType))
def __kayo_fn_variant_decl (en : String) (vn : String) (env : CheckEnv) : (Option KVariantDecl) :=
  Id.run ((do let __k_fl_0 ← (pure (KayoMap.getOr (env).variants en ([] : List KVariantDecl))); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc v => (if ((__kayo_fn_variant_name v) == vn) then (pure (Option.some v)) else (pure acc))) __k_fi_1) : Id (Option KVariantDecl))
def __kayo_fn_variant_field_decls (en : String) (vn : String) (env : CheckEnv) : (List KFieldDecl) :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_variant_decl en vn env); (match __k_scrut_0 with | (Option.some (KVariantDecl.Struct _ fs)) | (Option.some (KVariantDecl.TermStruct _ fs)) => (pure fs) | _ => (pure ([] : List KFieldDecl)))) : Id (List KFieldDecl))
def __kayo_fn_variant_tuple_types_m13lower_to_core (en : String) (vn : String) (env : CheckEnv) : (List KType) :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_variant_decl en vn env); (match __k_scrut_0 with | (Option.some (KVariantDecl.Tuple _ ts)) | (Option.some (KVariantDecl.TermTuple _ ts)) => (pure (__kayo_fn_type_list_vec ts)) | _ => (pure ([] : List KType)))) : Id (List KType))
@[expose] section
inductive kayo_lower_field_pat_seqIn where
  | call_lower_field_pat_seq (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String))
  | call_lower_field_pats (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope)
  | call_lower_pat_in (p : KPat) (hint : (Option KType)) (ps : PatScope)
  | call_lower_pat_list (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope)
  | call_lower_pat_seq (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String))
  | call_lower_pat_tuple (items : (List KPat)) (tys : (List KType)) (ps : PatScope)
  | call_lower_pat_wrap (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope)
inductive kayo_lower_field_pat_seqOut where
  | ret_lower_field_pat_seq : (Except String ((List String) × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_field_pats : (Except String ((List String) × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_pat_in : (Except String (String × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_pat_list : (Except String (String × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_pat_seq : (Except String ((List String) × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_pat_tuple : (Except String (String × PatScope)) → kayo_lower_field_pat_seqOut
  | ret_lower_pat_wrap : (Except String (String × PatScope)) → kayo_lower_field_pat_seqOut
abbrev __kayo_req_lower_field_pat_seq {ε : Type} (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String ((List String) × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_field_pat_seq fs decls ps acc)) fun
    | .ret_lower_field_pat_seq v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_field_pats {ε : Type} (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String ((List String) × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_field_pats fps decls ps)) fun
    | .ret_lower_field_pats v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_pat_in {ε : Type} (p : KPat) (hint : (Option KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String (String × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pat_in p hint ps)) fun
    | .ret_lower_pat_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_pat_list {ε : Type} (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String (String × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pat_list elems elem whole ps)) fun
    | .ret_lower_pat_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_pat_seq {ε : Type} (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String ((List String) × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pat_seq items tys ps acc)) fun
    | .ret_lower_pat_seq v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_pat_tuple {ε : Type} (items : (List KPat)) (tys : (List KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String (String × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pat_tuple items tys ps)) fun
    | .ret_lower_pat_tuple v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_pat_wrap {ε : Type} (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut ε (Except String (String × PatScope)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pat_wrap tag items inner ps)) fun
    | .ret_lower_pat_wrap v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_field_pat_seq (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String ((List String) × PatScope)) :=
  KayoBody.finish ((match fs with | [] => (pure (Except.ok (acc, ps))) | ((KFieldPat.Shorthand f) :: rest) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_field_type decls f)); (__kayo_req_lower_pat_in (KPat.Var f) __k_arg_1 ps)); KayoBody.err __k_tr_0); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let s := __k_p1_3; (let ps1 := __k_p2_4; ((__kayo_req_lower_field_pat_seq rest decls ps1 (acc ++ [(KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" f) " ") s) ")")]))))))) | ((KFieldPat.Field f x) :: rest) => (do let __k_lv_7 ← (do let __k_tr_5 ← (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_field_type decls f)); (__kayo_req_lower_pat_in x __k_arg_6 ps)); KayoBody.err __k_tr_5); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let s := __k_p1_8; (let ps1 := __k_p2_9; ((__kayo_req_lower_field_pat_seq rest decls ps1 (acc ++ [(KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" f) " ") s) ")")])))))))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String ((List String) × PatScope))) Except.error
def __kayo_body_lower_field_pats (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String ((List String) × PatScope)) :=
  KayoBody.finish ((do let __k_lv_0 ← (pure (__kayo_fn_field_pat_list_unpack fps)); (let __k_p1_7 := (__k_lv_0).1; let __k_p2_8 := (__k_lv_0).2; (let fields := __k_p1_7; (let rest := __k_p2_8; (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_lower_field_pat_seq fields decls ps ([] : List String))); KayoBody.err __k_tr_1); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let parts := __k_p1_5; (let ps1 := __k_p2_6; (do let __k_arg_4 ← (do let __k_t1_3 ← (if rest then (pure (parts ++ [".."])) else (pure parts)); pure (__k_t1_3, ps1)); pure (Except.ok __k_arg_4)))))))))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String ((List String) × PatScope))) Except.error
def __kayo_body_lower_pat_in (p : KPat) (hint : (Option KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String (String × PatScope)) :=
  KayoBody.finish ((match p with | (KPat.Wild ) | (KPat.Unit ) => (pure (Except.ok ("(wild)", ps))) | (KPat.Var name) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_pat_binder name ps)); (let __k_p1_5 := (__k_lv_0).1; let __k_p2_6 := (__k_lv_0).2; (let seen := __k_p1_5; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (let id := __k_p1_7; (let ps1 := __k_p2_8; (do let __k_arg_4 ← (do let __k_t1_3 ← (do let __k_a_2 ← (do let __k_a_1 ← (if seen then (pure "(eqvar ") else (pure "(bind ")); pure (KayoConcat.kConcat __k_a_1 (toString (id : Int)))); pure (KayoConcat.kConcat __k_a_2 ")")); pure (__k_t1_3, ps1)); pure (Except.ok __k_arg_4)))))))) | (KPat.IntLit n) | (KPat.DecLit n) => (do let __k_arg_12 ← (do let __k_t1_11 ← (do let __k_a_10 ← (do let __k_b_9 ← (KayoLift.kLift (__kayo_checked_lower_signed n)); pure (KayoConcat.kConcat "(num " __k_b_9)); pure (KayoConcat.kConcat __k_a_10 ")")); pure (__k_t1_11, ps)); pure (Except.ok __k_arg_12)) | (KPat.HexLit h) => (do let __k_arg_17 ← (do let __k_t1_16 ← (do let __k_a_15 ← (do let __k_b_14 ← (do let __k_arg_13 ← (KayoBody.lift (__kayo_fn_hex_integer h)); KayoLift.kLift (__kayo_checked_lower_signed __k_arg_13)); pure (KayoConcat.kConcat "(num " __k_b_14)); pure (KayoConcat.kConcat __k_a_15 ")")); pure (__k_t1_16, ps)); pure (Except.ok __k_arg_17)) | (KPat.FloatLit s) => (do let __k_arg_21 ← (do let __k_t1_20 ← (do let __k_a_19 ← (do let __k_b_18 ← (KayoBody.lift (__kayo_fn_float_bits s hint)); pure (KayoConcat.kConcat "(float " __k_b_18)); pure (KayoConcat.kConcat __k_a_19 ")")); pure (__k_t1_20, ps)); pure (Except.ok __k_arg_21)) | (KPat.BoolTrue ) => (pure (Except.ok ("(true)", ps))) | (KPat.BoolFalse ) => (pure (Except.ok ("(false)", ps))) | (KPat.StrLit s) => (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat "(str " s) ")"), ps))) | (KPat.Tuple first rest) => ((__kayo_req_lower_pat_tuple (KayoConcat.kConcat [first] (__kayo_fn_pat_list_vec rest)) (__kayo_fn_tuple_parts hint) ps)) | (KPat.List elems) => ((__kayo_req_lower_pat_list (__kayo_fn_list_pat_elem_list_vec elems) (__kayo_fn_known (__kayo_fn_type_arg hint (0 : UInt64))) hint ps)) | (KPat.CtorUnit en vn) => (do let __k_if_22 ← (if (en == "Option") then (pure (vn == "None")) else pure false); if __k_if_22 then (pure (Except.ok ("(none)", ps))) else (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(ctor " en) " ") vn) ")"), ps)))) | (KPat.CtorTuple en vn items_l) => (let items := (__kayo_fn_pat_list_vec items_l); (do let __k_if_24 ← (if (en == "Option") then (pure (vn == "Some")) else pure false); if __k_if_24 then ((__kayo_req_lower_pat_wrap "some" items (__kayo_fn_type_arg hint (0 : UInt64)) ps)) else (do let __k_if_25 ← (if (en == "Result") then (pure (vn == "Ok")) else pure false); if __k_if_25 then ((__kayo_req_lower_pat_wrap "ok" items (__kayo_fn_type_arg hint (0 : UInt64)) ps)) else (do let __k_if_26 ← (if (en == "Result") then (pure (vn == "Err")) else pure false); if __k_if_26 then ((__kayo_req_lower_pat_wrap "err" items (__kayo_fn_type_arg hint (1 : UInt64)) ps)) else (do let __k_lv_28 ← (do let __k_tr_27 ← ((__kayo_req_lower_pat_seq items (__kayo_fn_variant_tuple_types_m13lower_to_core en vn ((ps).outer).env) ps ([] : List String))); KayoBody.err __k_tr_27); (let __k_p1_29 := (__k_lv_28).1; let __k_p2_30 := (__k_lv_28).2; (let parts := __k_p1_29; (let ps1 := __k_p2_30; (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(ctor " en) " ") vn) (__kayo_fn_spaced parts)) ")"), ps1))))))))))) | (KPat.CtorStruct en vn fps) => (do let __k_lv_32 ← (do let __k_tr_31 ← ((__kayo_req_lower_field_pats fps (__kayo_fn_variant_field_decls en vn ((ps).outer).env) ps)); KayoBody.err __k_tr_31); (let __k_p1_33 := (__k_lv_32).1; let __k_p2_34 := (__k_lv_32).2; (let parts := __k_p1_33; (let ps1 := __k_p2_34; (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(variant " en) " ") vn) (__kayo_fn_spaced parts)) ")"), ps1))))))) | (KPat.Struct sn fps) => (do let __k_lv_36 ← (do let __k_tr_35 ← ((__kayo_req_lower_field_pats fps (KayoMap.getOr (((ps).outer).env).struct_fields sn ([] : List KFieldDecl)) ps)); KayoBody.err __k_tr_35); (let __k_p1_37 := (__k_lv_36).1; let __k_p2_38 := (__k_lv_36).2; (let parts := __k_p1_37; (let ps1 := __k_p2_38; (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(record " sn) (__kayo_fn_spaced parts)) ")"), ps1))))))) | (KPat.AnonStruct fps) => (do let __k_lv_40 ← (do let __k_tr_39 ← ((__kayo_req_lower_field_pats fps (__kayo_fn_hint_struct_fields hint ((ps).outer).env) ps)); KayoBody.err __k_tr_39); (let __k_p1_41 := (__k_lv_40).1; let __k_p2_42 := (__k_lv_40).2; (let parts := __k_p1_41; (let ps1 := __k_p2_42; (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat "(record _" (__kayo_fn_spaced parts)) ")"), ps1))))))) | (KPat.Bits bfs) => (do let __k_lv_44 ← (do let __k_tr_43 ← (KayoBody.lift (__kayo_fn_lower_bit_parts bfs ps ([] : List String))); KayoBody.err __k_tr_43); (let __k_p1_45 := (__k_lv_44).1; let __k_p2_46 := (__k_lv_44).2; (let parts := __k_p1_45; (let ps1 := __k_p2_46; (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat "(bits" (__kayo_fn_spaced parts)) ")"), ps1))))))) | (KPat.At name inner) => (do let __k_lv_47 ← (KayoLift.kLift (__kayo_checked_pat_binder name ps)); (let __k_p1_52 := (__k_lv_47).1; let __k_p2_53 := (__k_lv_47).2; (let seen := __k_p1_52; (let __k_p1_54 := (__k_p2_53).1; let __k_p2_55 := (__k_p2_53).2; (let id := __k_p1_54; (let ps1 := __k_p2_55; (if seen then (pure (Except.error "unsupported:repeated-at-binder")) else (do let __k_lv_49 ← (do let __k_tr_48 ← ((__kayo_req_lower_pat_in inner hint ps1)); KayoBody.err __k_tr_48); (let __k_p1_50 := (__k_lv_49).1; let __k_p2_51 := (__k_lv_49).2; (let ip := __k_p1_50; (let ps2 := __k_p2_51; (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(at " (toString (id : Int))) " ") ip) ")"), ps2)))))))))))))) | (KPat.Or a b) => (do let __k_lv_57 ← (do let __k_tr_56 ← ((__kayo_req_lower_pat_in a hint ps)); KayoBody.err __k_tr_56); (let __k_p1_68 := (__k_lv_57).1; let __k_p2_69 := (__k_lv_57).2; (let sa := __k_p1_68; (let psa := __k_p2_69; (do let __k_lv_60 ← (do let __k_fl_58 ← (pure ((psa).binders).entries); let __k_fi_59 ← (pure (ps).seed); __k_fl_58.foldlM (fun m kv => (if (KayoMap.contains (ps).binders (kv).fst) then (pure m) else (pure (KayoMap.insert m (kv).fst (kv).snd)))) __k_fi_59); (let seed := __k_lv_60; (do let __k_lv_62 ← (do let __k_tr_61 ← ((__kayo_req_lower_pat_in b hint ({ outer := (psa).outer, binders := (ps).binders, seed := seed } : PatScope))); KayoBody.err __k_tr_61); (let __k_p1_66 := (__k_lv_62).1; let __k_p2_67 := (__k_lv_62).2; (let sb := __k_p1_66; (let psb := __k_p2_67; (do let __k_lv_65 ← (do let __k_fl_63 ← (pure ((psb).binders).entries); let __k_fi_64 ← (pure (psa).binders); __k_fl_63.foldlM (fun m kv => (pure (KayoMap.insert m (kv).fst (kv).snd))) __k_fi_64); (let joined := __k_lv_65; (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(or " sa) " ") sb) ")"), ({ outer := (psb).outer, binders := joined, seed := (ps).seed } : PatScope))))))))))))))))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String (String × PatScope))) Except.error
def __kayo_body_lower_pat_list (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String (String × PatScope)) :=
  KayoBody.finish ((match elems with | [] => (pure (Except.ok ("(nil)", ps))) | [(KListPatElem.RestWild )] => (pure (Except.ok ("(wild)", ps))) | [(KListPatElem.RestBind n)] => ((__kayo_req_lower_pat_in (KPat.Var n) whole ps)) | [(KListPatElem.Elem x)] => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_pat_in x elem ps)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let s := __k_p1_2; (let ps1 := __k_p2_3; (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat "(single " s) ")"), ps1))))))) | ((KListPatElem.Elem x) :: rest) => (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_pat_in x elem ps)); KayoBody.err __k_tr_4); (let __k_p1_10 := (__k_lv_5).1; let __k_p2_11 := (__k_lv_5).2; (let h := __k_p1_10; (let ps1 := __k_p2_11; (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_lower_pat_list rest elem whole ps1)); KayoBody.err __k_tr_6); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let t := __k_p1_8; (let ps2 := __k_p2_9; (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(cons " h) " ") t) ")"), ps2))))))))))) | _ => (pure (Except.error "unsupported:list-pattern-inner-rest"))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String (String × PatScope))) Except.error
def __kayo_body_lower_pat_seq (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String ((List String) × PatScope)) :=
  KayoBody.finish ((match items with | [] => (pure (Except.ok (acc, ps))) | (x :: rest) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); (__kayo_req_lower_pat_in x __k_arg_1 ps)); KayoBody.err __k_tr_0); (let __k_p1_4 := (__k_lv_2).1; let __k_p2_5 := (__k_lv_2).2; (let s := __k_p1_4; (let ps1 := __k_p2_5; (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_tail_tys tys)); (__kayo_req_lower_pat_seq rest __k_arg_3 ps1 (acc ++ [s])))))))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String ((List String) × PatScope))) Except.error
def __kayo_body_lower_pat_tuple (items : (List KPat)) (tys : (List KType)) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String (String × PatScope)) :=
  KayoBody.finish ((match items with | [] => (pure (Except.ok ("(wild)", ps))) | [x] => (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); (__kayo_req_lower_pat_in x __k_arg_0 ps)) | (x :: rest) => (do let __k_lv_3 ← (do let __k_tr_1 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); (__kayo_req_lower_pat_in x __k_arg_2 ps)); KayoBody.err __k_tr_1); (let __k_p1_9 := (__k_lv_3).1; let __k_p2_10 := (__k_lv_3).2; (let a := __k_p1_9; (let ps1 := __k_p2_10; (do let __k_lv_6 ← (do let __k_tr_4 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_tail_tys tys)); (__kayo_req_lower_pat_tuple rest __k_arg_5 ps1)); KayoBody.err __k_tr_4); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let b := __k_p1_7; (let ps2 := __k_p2_8; (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(pair " a) " ") b) ")"), ps2)))))))))))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String (String × PatScope))) Except.error
def __kayo_body_lower_pat_wrap (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut Empty (Except String (String × PatScope)) :=
  KayoBody.finish ((match items with | [x] => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_pat_in x (__kayo_fn_known inner) ps)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let s := __k_p1_2; (let ps1 := __k_p2_3; (pure (Except.ok ((KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" tag) " ") s) ")"), ps1))))))) | _ => (pure (Except.error (KayoConcat.kConcat (KayoConcat.kConcat "invalid-" tag) "-pattern-arity")))) : KayoBody kayo_lower_field_pat_seqIn kayo_lower_field_pat_seqOut String (Except String (String × PatScope))) Except.error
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
theorem kayo_lower_field_pat_seq_step_eq (__r : kayo_lower_field_pat_seqIn → Outcome kayo_lower_field_pat_seqOut) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) :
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
theorem kayo_lower_pat_seq_step_eq (__r : kayo_lower_field_pat_seqIn → Outcome kayo_lower_field_pat_seqOut) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) :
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
theorem kayo_lower_pat_wrap_step_eq (__r : kayo_lower_field_pat_seqIn → Outcome kayo_lower_field_pat_seqOut) (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) :
    kayo_lower_pat_wrap_step __r (.call_lower_pat_wrap tag items inner ps) =
      KayoProg.run (do let v ← __kayo_body_lower_pat_wrap tag items inner ps; pure (.ret_lower_pat_wrap v)) __r := rfl
def __kayo_fn_lower_field_pat_seq_fuel (fuel : Nat) (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) : Outcome (Except String ((List String) × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_field_pat_seq fs decls ps acc) with
  | .ret_lower_field_pat_seq v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_field_pat_seq := @__kayo_fn_lower_field_pat_seq_fuel
def __kayo_fn_lower_field_pat_seq (fs : (List KFieldPat)) (decls : (List KFieldDecl)) (ps : PatScope) (acc : (List String)) : Outcome (Except String ((List String) × PatScope)) := __kayo_fn_lower_field_pat_seq_fuel defaultFuel fs decls ps acc
def __kayo_fn_lower_field_pats_fuel (fuel : Nat) (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) : Outcome (Except String ((List String) × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_field_pats fps decls ps) with
  | .ret_lower_field_pats v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_field_pats := @__kayo_fn_lower_field_pats_fuel
def __kayo_fn_lower_field_pats (fps : KFieldPatList) (decls : (List KFieldDecl)) (ps : PatScope) : Outcome (Except String ((List String) × PatScope)) := __kayo_fn_lower_field_pats_fuel defaultFuel fps decls ps
def __kayo_fn_lower_pat_in_fuel (fuel : Nat) (p : KPat) (hint : (Option KType)) (ps : PatScope) : Outcome (Except String (String × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_pat_in p hint ps) with
  | .ret_lower_pat_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pat_in := @__kayo_fn_lower_pat_in_fuel
def __kayo_fn_lower_pat_in (p : KPat) (hint : (Option KType)) (ps : PatScope) : Outcome (Except String (String × PatScope)) := __kayo_fn_lower_pat_in_fuel defaultFuel p hint ps
def __kayo_fn_lower_pat_list_fuel (fuel : Nat) (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) : Outcome (Except String (String × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_pat_list elems elem whole ps) with
  | .ret_lower_pat_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pat_list := @__kayo_fn_lower_pat_list_fuel
def __kayo_fn_lower_pat_list (elems : (List KListPatElem)) (elem : (Option KType)) (whole : (Option KType)) (ps : PatScope) : Outcome (Except String (String × PatScope)) := __kayo_fn_lower_pat_list_fuel defaultFuel elems elem whole ps
def __kayo_fn_lower_pat_seq_fuel (fuel : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) : Outcome (Except String ((List String) × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_pat_seq items tys ps acc) with
  | .ret_lower_pat_seq v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pat_seq := @__kayo_fn_lower_pat_seq_fuel
def __kayo_fn_lower_pat_seq (items : (List KPat)) (tys : (List KType)) (ps : PatScope) (acc : (List String)) : Outcome (Except String ((List String) × PatScope)) := __kayo_fn_lower_pat_seq_fuel defaultFuel items tys ps acc
def __kayo_fn_lower_pat_tuple_fuel (fuel : Nat) (items : (List KPat)) (tys : (List KType)) (ps : PatScope) : Outcome (Except String (String × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_pat_tuple items tys ps) with
  | .ret_lower_pat_tuple v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pat_tuple := @__kayo_fn_lower_pat_tuple_fuel
def __kayo_fn_lower_pat_tuple (items : (List KPat)) (tys : (List KType)) (ps : PatScope) : Outcome (Except String (String × PatScope)) := __kayo_fn_lower_pat_tuple_fuel defaultFuel items tys ps
def __kayo_fn_lower_pat_wrap_fuel (fuel : Nat) (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) : Outcome (Except String (String × PatScope)) := do
  match ← runFuel kayo_lower_field_pat_seq_step fuel (.call_lower_pat_wrap tag items inner ps) with
  | .ret_lower_pat_wrap v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pat_wrap := @__kayo_fn_lower_pat_wrap_fuel
def __kayo_fn_lower_pat_wrap (tag : String) (items : (List KPat)) (inner : KType) (ps : PatScope) : Outcome (Except String (String × PatScope)) := __kayo_fn_lower_pat_wrap_fuel defaultFuel tag items inner ps
end
@[expose] section
inductive kayo_lower_patternIn where
  | call_lower_pattern (p : KPat) (ty : (Option KType)) (ctx : LowerCtx)
inductive kayo_lower_patternOut where
  | ret_lower_pattern : (Except String (String × LowerCtx)) → kayo_lower_patternOut
abbrev __kayo_req_lower_pattern {ε : Type} (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_lower_patternIn kayo_lower_patternOut ε (Except String (String × LowerCtx)) :=
  KayoBody.bind (KayoBody.request (.call_lower_pattern p ty ctx)) fun
    | .ret_lower_pattern v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_pattern (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_lower_patternIn kayo_lower_patternOut Empty (Except String (String × LowerCtx)) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_lower_pat_in p (__kayo_fn_known_opt ty) ({ outer := ctx, binders := (KayoMap.empty : KayoMap String Int), seed := (KayoMap.empty : KayoMap String Int) } : PatScope))); KayoBody.err __k_tr_0); (let __k_p1_10 := (__k_lv_1).1; let __k_p2_11 := (__k_lv_1).2; (let s := __k_p1_10; (let ps := __k_p2_11; (let entries := ((ps).binders).entries; (do let __k_lv_5 ← (do let __k_fl_3 ← (pure entries); let __k_fi_4 ← (pure ((ps).outer).vars); __k_fl_3.foldlM (fun m kv => (pure (KayoMap.insert m (kv).fst (kv).snd))) __k_fi_4); (let vars := __k_lv_5; (do let __k_lv_8 ← (do let __k_fl_6 ← (pure entries); let __k_fi_7 ← (pure ((ps).outer).types); __k_fl_6.foldlM (fun m kv => (pure (KayoMap.remove m (kv).fst))) __k_fi_7); (let cleared := __k_lv_8; (do let __k_lv_9 ← (KayoBody.lift (__kayo_fn_inferred_locals p (__kayo_fn_known_opt ty) (ctx).env cleared)); (let types := __k_lv_9; (pure (Except.ok (s, ({ (ps).outer with vars := vars, types := types } : LowerCtx))))))))))))))) : KayoBody kayo_lower_patternIn kayo_lower_patternOut String (Except String (String × LowerCtx))) Except.error
def kayo_lower_pattern_body : kayo_lower_patternIn → KayoBody kayo_lower_patternIn kayo_lower_patternOut Empty kayo_lower_patternOut
  | .call_lower_pattern p ty ctx => do let v ← __kayo_body_lower_pattern p ty ctx; pure (.ret_lower_pattern v)
def kayo_lower_pattern_step (r : kayo_lower_patternIn → Outcome kayo_lower_patternOut) (s : kayo_lower_patternIn) := (kayo_lower_pattern_body s).run r
theorem kayo_lower_pattern_fuel_mono : FuelMono (runFuel kayo_lower_pattern_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_pattern_body)
def __kayo_fn_lower_pattern_fuel (fuel : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) : Outcome (Except String (String × LowerCtx)) := do
  match ← runFuel kayo_lower_pattern_step fuel (.call_lower_pattern p ty ctx) with
  | .ret_lower_pattern v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_pattern := @__kayo_fn_lower_pattern_fuel
def __kayo_fn_lower_pattern (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) : Outcome (Except String (String × LowerCtx)) := __kayo_fn_lower_pattern_fuel defaultFuel p ty ctx
end
@[expose] section
inductive kayo_onesIn where
  | call_ones (k : Int) (s : String)
inductive kayo_onesOut where
  | ret_ones : String → kayo_onesOut
abbrev __kayo_req_ones {ε : Type} (k : Int) (s : String) : KayoBody kayo_onesIn kayo_onesOut ε String :=
  KayoBody.bind (KayoBody.request (.call_ones k s)) fun
    | .ret_ones v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ones (k : Int) (s : String) : KayoBody kayo_onesIn kayo_onesOut Empty String :=
  (if (decide (k <= (0 : Int))) then (pure s) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub k (1 : Int))); (__kayo_req_ones __k_arg_0 (KayoConcat.kConcat (KayoConcat.kConcat "(Unknown field \"1\" " s) ")"))))
def kayo_ones_body : kayo_onesIn → KayoBody kayo_onesIn kayo_onesOut Empty kayo_onesOut
  | .call_ones k s => do let v ← __kayo_body_ones k s; pure (.ret_ones v)
def kayo_ones_step (r : kayo_onesIn → Outcome kayo_onesOut) (s : kayo_onesIn) := (kayo_ones_body s).run r
theorem kayo_ones_fuel_mono : FuelMono (runFuel kayo_ones_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ones_body)
def __kayo_fn_ones_fuel (fuel : Nat) (k : Int) (s : String) : Outcome String := do
  match ← runFuel kayo_ones_step fuel (.call_ones k s) with
  | .ret_ones v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ones := @__kayo_fn_ones_fuel
def __kayo_fn_ones (k : Int) (s : String) : Outcome String := __kayo_fn_ones_fuel defaultFuel k s
end
def __kayo_fn_qual_builtin (ns : String) (op : String) : (Option String) :=
  (match (ns, op) with | ("Map", "empty") => (Option.some "MapEmpty") | ("Map", "insert") => (Option.some "MapInsert") | ("Map", "get") => (Option.some "MapGet") | ("Map", "get_or") => (Option.some "MapGetOr") | ("Map", "contains") => (Option.some "MapContains") | ("Map", "remove") => (Option.some "MapRemove") | ("Map", "entries") => (Option.some "MapEntries") | ("Set", "empty") => (Option.some "SetEmpty") | ("Set", "insert") => (Option.some "SetInsert") | ("Set", "contains") => (Option.some "SetContains") | ("List", "len") => (Option.some "ListLen") | ("List", "push") => (Option.some "ListPush") | ("List", "get") => (Option.some "ListGet") | ("List", "get_or") => (Option.some "ListGetOr") | ("List", "set") => (Option.some "ListSet") | ("List", "take") => (Option.some "ListTake") | ("List", "drop") => (Option.some "ListDrop") | ("List", "reverse") => (Option.some "ListReverse") | ("List", "concat") => (Option.some "ListConcat") | ("Str", "len") => (Option.some "StrLen") | ("Str", "concat") => (Option.some "StrConcat") | ("Str", "starts_with") => (Option.some "StrStartsWith") | ("Str", "ends_with") => (Option.some "StrEndsWith") | ("Str", "strip_prefix") => (Option.some "StrStripPrefix") | ("Str", "strip_suffix") => (Option.some "StrStripSuffix") | ("Str", "slice") => (Option.some "StrSlice") | ("Str", "byte_at") => (Option.some "StrByteAt") | ("Str", "unescape_lit") => (Option.some "StrUnescapeLit") | ("Bytes", "empty") => (Option.some "BytesEmpty") | ("Bytes", "from_u8") => (Option.some "BytesFromU8") | ("Bytes", "from_list") => (Option.some "BytesFromList") | ("Bytes", "zeros") => (Option.some "BytesZeros") | ("Bytes", "len") => (Option.some "BytesLen") | ("Bytes", "get") => (Option.some "BytesGet") | ("Bytes", "get_or") => (Option.some "BytesGetOr") | ("Bytes", "slice") => (Option.some "BytesSlice") | ("Bytes", "concat") => (Option.some "BytesConcat") | ("Bytes", "to_u256_be") => (Option.some "BytesToU256Be") | ("Bytes", "from_u256_be") => (Option.some "BytesFromU256Be") | ("U256", "to_hex") => (Option.some "U256ToHex") | ("U256", "from_hex") => (Option.some "U256FromHex") | ("U256", "from_int") => (Option.some "IntCast Int U256") | ("U256", "from_u64") => (Option.some "IntCast U64 U256") | _ => (match (__kayo_fn_integer_type ns) with | (Option.some _) => (__kayo_fn_int_builtin ns op) | Option.none => (match (__kayo_fn_float_type ns) with | (Option.some _) => (__kayo_fn_float_builtin ns op) | Option.none => Option.none)))
def __kayo_fn_split_unguarded (arms : (List KMatchArm)) (acc : (List KMatchArm)) : KayoRes ((List KMatchArm) × (List KMatchArm)) :=
  (match arms with | [] => (pure (acc, ([] : List KMatchArm))) | ((KMatchArm.Arm _ (Option.some _) _) :: _) => (pure (acc, arms)) | (arm :: rest) => (KayoLift.kLift (__kayo_fn_split_unguarded rest (acc ++ [arm]))))
def __kayo_fn_lower_var (name : String) (ctx : LowerCtx) : Outcome (Except String String) :=
  ((let __k_scrut_0 := (KayoMap.get (ctx).vars name); (match __k_scrut_0 with | (Option.some id) => (do let __k_arg_5 ← (do let __k_a_4 ← (do let __k_a_3 ← (do let __k_a_2 ← (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_expr_ty (KayoMap.get (ctx).types name) ctx)); pure (KayoConcat.kConcat "(" __k_b_1)); pure (KayoConcat.kConcat __k_a_2 " var ")); pure (KayoConcat.kConcat __k_a_3 (toString (id : Int)))); pure (KayoConcat.kConcat __k_a_4 ")")); pure (Except.ok __k_arg_5)) | Option.none => (if (KayoSet.contains (ctx).consts name) then (do let __k_arg_10 ← (do let __k_a_9 ← (do let __k_a_8 ← (do let __k_a_7 ← (do let __k_b_6 ← (KayoBody.lift (__kayo_fn_expr_ty (KayoMap.get (ctx).types name) ctx)); pure (KayoConcat.kConcat "(" __k_b_6)); pure (KayoConcat.kConcat __k_a_7 " const ")); pure (KayoConcat.kConcat __k_a_8 name)); pure (KayoConcat.kConcat __k_a_9 ")")); pure (Except.ok __k_arg_10)) else (pure (Except.error (KayoConcat.kConcat "unbound-var:" name)))))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_fn_num_node (t : KType) (n : Int) : String :=
  Id.run ((do let __k_lv_1 ← (let __k_scrut_0 := (__kayo_fn_width_name t); (match __k_scrut_0 with | (Option.some x) => (pure x) | Option.none => (pure "Int"))); (let w := __k_lv_1; (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" w) " num ") (__kayo_fn_lower_signed n)) ")")))) : Id String)
def __kayo_checked_num_node (t : KType) (n : Int) : KayoRes String :=
  (do let __k_lv_1 ← (let __k_scrut_0 := (__kayo_fn_width_name t); (match __k_scrut_0 with | (Option.some x) => (pure x) | Option.none => (pure "Int"))); (let w := __k_lv_1; (do let __k_a_3 ← (do let __k_b_2 ← (KayoLift.kLift (__kayo_checked_lower_signed n)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" w) " num ") __k_b_2)); pure (KayoConcat.kConcat __k_a_3 ")"))))
@[expose] section
inductive kayo_lower_allIn where
  | call_lower_all (xs : (List KExpr)) (ctx : LowerCtx)
  | call_lower_args (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx)
  | call_lower_arith (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx)
  | call_lower_arms (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx)
  | call_lower_block (b : KBlock) (ctx : LowerCtx)
  | call_lower_builtin (ns : String) (op : String) (bop : String) (args : (List KExpr)) (typed : (List KExpr)) (ctx : LowerCtx)
  | call_lower_call (name : String) (args : (List KExpr)) (ctx : LowerCtx)
  | call_lower_compare (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx)
  | call_lower_concat (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx)
  | call_lower_expr (e : KExpr) (ctx : LowerCtx)
  | call_lower_field_inits (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String))
  | call_lower_fold (args : (List KExpr)) (ctx : LowerCtx)
  | call_lower_generic_call (name : String) (args : (List KExpr)) (explicit : (List KType)) (ctx : LowerCtx)
  | call_lower_guarded (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx)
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
  | call_lower_where (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx)
  | call_lower_wrap (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx)
inductive kayo_lower_allOut where
  | ret_lower_all : (Except String (List String)) → kayo_lower_allOut
  | ret_lower_args : (Except String (List String)) → kayo_lower_allOut
  | ret_lower_arith : (Except String String) → kayo_lower_allOut
  | ret_lower_arms : (Except String (List String)) → kayo_lower_allOut
  | ret_lower_block : (Except String String) → kayo_lower_allOut
  | ret_lower_builtin : (Except String String) → kayo_lower_allOut
  | ret_lower_call : (Except String String) → kayo_lower_allOut
  | ret_lower_compare : (Except String String) → kayo_lower_allOut
  | ret_lower_concat : (Except String String) → kayo_lower_allOut
  | ret_lower_expr : (Except String String) → kayo_lower_allOut
  | ret_lower_field_inits : (Except String (String × (List String))) → kayo_lower_allOut
  | ret_lower_fold : (Except String String) → kayo_lower_allOut
  | ret_lower_generic_call : (Except String String) → kayo_lower_allOut
  | ret_lower_guarded : (Except String String) → kayo_lower_allOut
  | ret_lower_if : (Except String String) → kayo_lower_allOut
  | ret_lower_index : (Except String String) → kayo_lower_allOut
  | ret_lower_inst : (Except String String) → kayo_lower_allOut
  | ret_lower_let_head : (Except String (String × (String × (String × LowerCtx)))) → kayo_lower_allOut
  | ret_lower_list : (Except String String) → kayo_lower_allOut
  | ret_lower_list_spread : (Except String String) → kayo_lower_allOut
  | ret_lower_logical : (Except String String) → kayo_lower_allOut
  | ret_lower_match : (Except String String) → kayo_lower_allOut
  | ret_lower_qual_call : (Except String String) → kayo_lower_allOut
  | ret_lower_quant : (Except String String) → kayo_lower_allOut
  | ret_lower_try : (Except String String) → kayo_lower_allOut
  | ret_lower_tuple_expr : (Except String String) → kayo_lower_allOut
  | ret_lower_where : (Except String String) → kayo_lower_allOut
  | ret_lower_wrap : (Except String String) → kayo_lower_allOut
abbrev __kayo_req_lower_all {ε : Type} (xs : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String (List String)) :=
  KayoBody.bind (KayoBody.request (.call_lower_all xs ctx)) fun
    | .ret_lower_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_args {ε : Type} (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String (List String)) :=
  KayoBody.bind (KayoBody.request (.call_lower_args xs tys ctx)) fun
    | .ret_lower_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_arith {ε : Type} (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_arith op a b ctx)) fun
    | .ret_lower_arith v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_arms {ε : Type} (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String (List String)) :=
  KayoBody.bind (KayoBody.request (.call_lower_arms arms sty ctx)) fun
    | .ret_lower_arms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_block {ε : Type} (b : KBlock) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_block b ctx)) fun
    | .ret_lower_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_builtin {ε : Type} (ns : String) (op : String) (bop : String) (args : (List KExpr)) (typed : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_builtin ns op bop args typed ctx)) fun
    | .ret_lower_builtin v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_call {ε : Type} (name : String) (args : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_call name args ctx)) fun
    | .ret_lower_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_compare {ε : Type} (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_compare op a b ctx)) fun
    | .ret_lower_compare v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_concat {ε : Type} (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_concat e a b ctx)) fun
    | .ret_lower_concat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_expr {ε : Type} (e : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_expr e ctx)) fun
    | .ret_lower_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_field_inits {ε : Type} (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String (String × (List String))) :=
  KayoBody.bind (KayoBody.request (.call_lower_field_inits fs decls ctx base acc)) fun
    | .ret_lower_field_inits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_fold {ε : Type} (args : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_fold args ctx)) fun
    | .ret_lower_fold v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_generic_call {ε : Type} (name : String) (args : (List KExpr)) (explicit : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_generic_call name args explicit ctx)) fun
    | .ret_lower_generic_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_guarded {ε : Type} (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_guarded arms sref sty t ctx)) fun
    | .ret_lower_guarded v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_if {ε : Type} (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_if e «cond» then_b else_opt ctx)) fun
    | .ret_lower_if v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_index {ε : Type} (base : KExpr) (idx : Int) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_index base idx ctx)) fun
    | .ret_lower_index v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_inst {ε : Type} (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_inst ts target ctx)) fun
    | .ret_lower_inst v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_let_head {ε : Type} (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String (String × (String × (String × LowerCtx)))) :=
  KayoBody.bind (KayoBody.request (.call_lower_let_head p ann rhs ctx)) fun
    | .ret_lower_let_head v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_list {ε : Type} (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_list e items ctx)) fun
    | .ret_lower_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_list_spread {ε : Type} (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_list_spread items whole elem)) fun
    | .ret_lower_list_spread v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_logical {ε : Type} (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_logical op a b ctx)) fun
    | .ret_lower_logical v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_match {ε : Type} (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_match e scrut arms ctx)) fun
    | .ret_lower_match v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_qual_call {ε : Type} (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_qual_call ns op args ctx)) fun
    | .ret_lower_qual_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_quant {ε : Type} (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_quant universal v xs body ctx)) fun
    | .ret_lower_quant v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_try {ε : Type} (inner : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_try inner ctx)) fun
    | .ret_lower_try v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_tuple_expr {ε : Type} (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_tuple_expr xs tys ctx)) fun
    | .ret_lower_tuple_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_where {ε : Type} (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_where b body fall t ctx)) fun
    | .ret_lower_where v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lower_wrap {ε : Type} (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_wrap tag args inner ctx)) fun
    | .ret_lower_wrap v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_all (xs : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String (List String)) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok ([] : List String))) | (x :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr x ctx)); KayoBody.err __k_tr_0); (let s := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_all rest ctx)); KayoBody.err __k_tr_2); (let tail := __k_lv_3; (pure (Except.ok (KayoConcat.kConcat [s] tail)))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String (List String))) Except.error
def __kayo_body_lower_args (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String (List String)) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok ([] : List String))) | (x :: rest) => (do let __k_lv_3 ← (do let __k_tr_0 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); pure (__kayo_fn_expecting ctx __k_arg_1)); (__kayo_req_lower_expr x __k_arg_2)); KayoBody.err __k_tr_0); (let s := __k_lv_3; (do let __k_lv_6 ← (do let __k_tr_4 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_tail_tys tys)); (__kayo_req_lower_args rest __k_arg_5 ctx)); KayoBody.err __k_tr_4); (let tail := __k_lv_6; (pure (Except.ok (KayoConcat.kConcat [s] tail)))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String (List String))) Except.error
def __kayo_body_lower_arith (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_operand_ty a b (ctx).expected ctx)); (match __k_scrut_0 with | (Option.some w) => (let __k_scrut_1 := (__kayo_fn_width_name w); (match __k_scrut_1 with | (Option.some mode) => (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr a (__kayo_fn_expecting_ty ctx w))); KayoBody.err __k_tr_2); (let la := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_expr b (__kayo_fn_expecting_ty ctx w))); KayoBody.err __k_tr_4); (let lb := __k_lv_5; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" mode) " binary ") op) " ") mode) " ") la) " ") lb) ")"))))))) | Option.none => (pure (Except.error "untyped-binary-operand")))) | Option.none => (pure (Except.error "untyped-binary-operand")))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_arms (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String (List String)) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok ([] : List String))) | ((KMatchArm.Arm p _ body) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_lower_pattern p sty ctx)); KayoBody.err __k_tr_0); (let __k_p1_6 := (__k_lv_1).1; let __k_p2_7 := (__k_lv_1).2; (let lp := __k_p1_6; (let c1 := __k_p2_7; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr body c1)); KayoBody.err __k_tr_2); (let lb := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_arms rest sty ctx)); KayoBody.err __k_tr_4); (let tail := __k_lv_5; (pure (Except.ok (KayoConcat.kConcat [(KayoConcat.kConcat (KayoConcat.kConcat lp " ") lb)] tail)))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String (List String))) Except.error
def __kayo_body_lower_block (b : KBlock) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((match b with | (KBlock.Empty ) => (pure (Except.ok "(Unit unit)")) | (KBlock.Tail e) => ((__kayo_req_lower_expr e ctx)) | (KBlock.ExprSeq e rest) | (KBlock.StmtSeq (KStmt.Expr e) rest) | (KBlock.StmtSeq (KStmt.Discard e) rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr e (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_0); (let le := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_block rest ctx)); KayoBody.err __k_tr_2); (let lr := __k_lv_3; (do let __k_arg_10 ← (do let __k_a_9 ← (do let __k_a_8 ← (do let __k_a_7 ← (do let __k_a_6 ← (do let __k_a_5 ← (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (KayoConcat.kConcat "(" __k_b_4)); pure (KayoConcat.kConcat __k_a_5 " let (wild) Unknown ")); pure (KayoConcat.kConcat __k_a_6 le)); pure (KayoConcat.kConcat __k_a_7 " ")); pure (KayoConcat.kConcat __k_a_8 lr)); pure (KayoConcat.kConcat __k_a_9 ")")); pure (Except.ok __k_arg_10)))))) | (KBlock.StmtSeq (KStmt.Let p ann rhs) rest) => (do let __k_lv_12 ← (do let __k_tr_11 ← ((__kayo_req_lower_let_head p ann rhs ctx)); KayoBody.err __k_tr_11); (let __k_p1_26 := (__k_lv_12).1; let __k_p2_27 := (__k_lv_12).2; (let lp := __k_p1_26; (let __k_p1_28 := (__k_p2_27).1; let __k_p2_29 := (__k_p2_27).2; (let ty_s := __k_p1_28; (let __k_p1_30 := (__k_p2_29).1; let __k_p2_31 := (__k_p2_29).2; (let lrhs := __k_p1_30; (let c1 := __k_p2_31; (do let __k_lv_14 ← (do let __k_tr_13 ← ((__kayo_req_lower_block rest c1)); KayoBody.err __k_tr_13); (let lr := __k_lv_14; (do let __k_arg_25 ← (do let __k_a_24 ← (do let __k_a_23 ← (do let __k_a_22 ← (do let __k_a_21 ← (do let __k_a_20 ← (do let __k_a_19 ← (do let __k_a_18 ← (do let __k_a_17 ← (do let __k_a_16 ← (do let __k_b_15 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (KayoConcat.kConcat "(" __k_b_15)); pure (KayoConcat.kConcat __k_a_16 " let ")); pure (KayoConcat.kConcat __k_a_17 lp)); pure (KayoConcat.kConcat __k_a_18 " ")); pure (KayoConcat.kConcat __k_a_19 ty_s)); pure (KayoConcat.kConcat __k_a_20 " ")); pure (KayoConcat.kConcat __k_a_21 lrhs)); pure (KayoConcat.kConcat __k_a_22 " ")); pure (KayoConcat.kConcat __k_a_23 lr)); pure (KayoConcat.kConcat __k_a_24 ")")); pure (Except.ok __k_arg_25)))))))))))) | (KBlock.StmtSeq (KStmt.Requires c) rest) => (do let __k_lv_33 ← (do let __k_tr_32 ← ((__kayo_req_lower_expr c (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_32); (let lc := __k_lv_33; (do let __k_lv_35 ← (do let __k_tr_34 ← ((__kayo_req_lower_block rest ctx)); KayoBody.err __k_tr_34); (let lr := __k_lv_35; (do let __k_arg_42 ← (do let __k_a_41 ← (do let __k_a_40 ← (do let __k_a_39 ← (do let __k_a_38 ← (do let __k_a_37 ← (do let __k_b_36 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (KayoConcat.kConcat "(" __k_b_36)); pure (KayoConcat.kConcat __k_a_37 " assert ")); pure (KayoConcat.kConcat __k_a_38 lc)); pure (KayoConcat.kConcat __k_a_39 " ")); pure (KayoConcat.kConcat __k_a_40 lr)); pure (KayoConcat.kConcat __k_a_41 ")")); pure (Except.ok __k_arg_42)))))) | (KBlock.StmtSeq (KStmt.Emit _) _) => (pure (Except.error "unsupported:emit"))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_builtin (ns : String) (op : String) (bop : String) (args : (List KExpr)) (typed : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_builtin_arg_types ns op typed ctx)); (__kayo_req_lower_args args __k_arg_1 ctx)); KayoBody.err __k_tr_0); (let ls := __k_lv_2; (do let __k_lv_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_infer_call ns op typed (ctx).env (ctx).types (KayoMap.empty : KayoMap String (Bool × KType)))); KayoBody.lift (__kayo_fn_expr_ty __k_arg_3 ctx)); (let ty := __k_lv_4; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" ty) " builtin ") bop) (__kayo_fn_spaced ls)) ")"))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_call (name : String) (args : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((if (name == "assert") then (match args with | [c] => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr c (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_0); (let lc := __k_lv_1; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat "(Unit assert " lc) " _)"))))) | _ => (pure (Except.error "invalid-assert-arity"))) else (if (name == "undef") then (pure (Except.error "non-pure expression")) else (if (KayoMap.contains ((ctx).env).generic_fns name) then ((__kayo_req_lower_generic_call name args ([] : List KType) ctx)) else (do let __k_lv_4 ← (do let __k_tr_2 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_call_arg_types name args (ctx).env (ctx).types)); (__kayo_req_lower_args args __k_arg_3 ctx)); KayoBody.err __k_tr_2); (let ls := __k_lv_4; (do let __k_arg_10 ← (do let __k_a_9 ← (do let __k_a_8 ← (do let __k_a_7 ← (do let __k_a_6 ← (do let __k_b_5 ← (KayoBody.lift (__kayo_fn_expr_ty (KayoMap.get ((ctx).env).fns_ret name) ctx)); pure (KayoConcat.kConcat "(" __k_b_5)); pure (KayoConcat.kConcat __k_a_6 " call ")); pure (KayoConcat.kConcat __k_a_7 name)); pure (KayoConcat.kConcat __k_a_8 (__kayo_fn_spaced ls))); pure (KayoConcat.kConcat __k_a_9 ")")); pure (Except.ok __k_arg_10))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_compare (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_operand_ty a b Option.none ctx)); (let w := __k_lv_0; (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_lower_expr a (__kayo_fn_expecting ctx w))); KayoBody.err __k_tr_1); (let la := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_lower_expr b (__kayo_fn_expecting ctx w))); KayoBody.err __k_tr_3); (let lb := __k_lv_4; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(Bool binary " op) " Comparison ") la) " ") lb) ")"))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_concat (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_expected_or_inferred e ctx)); pure (__kayo_fn_expecting ctx __k_arg_0)); (let c := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr a c)); KayoBody.err __k_tr_2); (let la := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_expr b c)); KayoBody.err __k_tr_4); (let lb := __k_lv_5; (do let __k_arg_12 ← (do let __k_a_11 ← (do let __k_a_10 ← (do let __k_a_9 ← (do let __k_a_8 ← (do let __k_a_7 ← (do let __k_b_6 ← (KayoBody.lift (__kayo_fn_expr_ty (c).expected c)); pure (KayoConcat.kConcat "(" __k_b_6)); pure (KayoConcat.kConcat __k_a_7 " binary Concat Concat ")); pure (KayoConcat.kConcat __k_a_8 la)); pure (KayoConcat.kConcat __k_a_9 " ")); pure (KayoConcat.kConcat __k_a_10 lb)); pure (KayoConcat.kConcat __k_a_11 ")")); pure (Except.ok __k_arg_12)))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_expr (e : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((match e with | (KExpr.Unconstrained t) => (do let __k_arg_2 ← (do let __k_a_1 ← (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some t) ctx)); pure (KayoConcat.kConcat "(" __k_b_0)); pure (KayoConcat.kConcat __k_a_1 " unconstrained)")); pure (Except.ok __k_arg_2)) | (KExpr.Unit ) => (pure (Except.ok "(Unit unit)")) | (KExpr.IntLit n) => (do let __k_arg_3 ← (KayoLift.kLift (__kayo_checked_num_node (__kayo_fn_literal_ty (ctx).expected) n)); pure (Except.ok __k_arg_3)) | (KExpr.FixedLit t n) => (do let __k_arg_4 ← (KayoLift.kLift (__kayo_checked_num_node t n)); pure (Except.ok __k_arg_4)) | (KExpr.HexLit h) => (do let __k_arg_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_hex_integer h)); KayoLift.kLift (__kayo_checked_num_node (__kayo_fn_literal_ty (ctx).expected) __k_arg_5)); pure (Except.ok __k_arg_6)) | (KExpr.FloatLit s) => (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_float_node s (ctx).expected)); pure (Except.ok __k_arg_7)) | (KExpr.BoolTrue ) => (pure (Except.ok "(Bool true)")) | (KExpr.BoolFalse ) => (pure (Except.ok "(Bool false)")) | (KExpr.StrLit s) => (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat "(Str str " s) ")"))) | (KExpr.Var name) => (KayoBody.lift (__kayo_fn_lower_var name ctx)) | (KExpr.Block b) => ((__kayo_req_lower_block b ctx)) | (KExpr.Tuple first rest) => (do let __k_arg_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_expected_or_inferred e ctx)); pure (__kayo_fn_tuple_parts __k_arg_8)); (__kayo_req_lower_tuple_expr (KayoConcat.kConcat [first] rest) __k_arg_9 ctx)) | (KExpr.List elems) => ((__kayo_req_lower_list e elems ctx)) | (KExpr.StructLit sn fs) => (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_built_ty sn e ctx)); (let ty := __k_lv_10; (do let __k_lv_13 ← (do let __k_tr_11 ← (do let __k_arg_12 ← (KayoBody.lift (__kayo_fn_built_fields (KayoMap.getOr ((ctx).env).struct_fields sn ([] : List KFieldDecl)) ty ctx)); (__kayo_req_lower_field_inits fs __k_arg_12 ctx "_" ([] : List String))); KayoBody.err __k_tr_11); (let __k_p1_22 := (__k_lv_13).1; let __k_p2_23 := (__k_lv_13).2; (let base := __k_p1_22; (let fields := __k_p2_23; (do let __k_arg_21 ← (do let __k_a_20 ← (do let __k_a_19 ← (do let __k_a_18 ← (do let __k_a_17 ← (do let __k_a_16 ← (do let __k_a_15 ← (do let __k_b_14 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some ty) ctx)); pure (KayoConcat.kConcat "(" __k_b_14)); pure (KayoConcat.kConcat __k_a_15 " record ")); pure (KayoConcat.kConcat __k_a_16 sn)); pure (KayoConcat.kConcat __k_a_17 " ")); pure (KayoConcat.kConcat __k_a_18 base)); pure (KayoConcat.kConcat __k_a_19 (__kayo_fn_spaced fields))); pure (KayoConcat.kConcat __k_a_20 ")")); pure (Except.ok __k_arg_21)))))))) | (KExpr.Call name args) => ((__kayo_req_lower_call name args ctx)) | (KExpr.Inst ts target) => ((__kayo_req_lower_inst ts target ctx)) | (KExpr.Turbofish n ts tail) => ((__kayo_req_lower_expr (__kayo_fn_turbofish_inst n ts tail) ctx)) | (KExpr.QualPath en vn) => (do let __k_if_24 ← (if (en == "Option") then (pure (vn == "None")) else pure false); if __k_if_24 then (do let __k_arg_27 ← (do let __k_a_26 ← (do let __k_b_25 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (KayoConcat.kConcat "(" __k_b_25)); pure (KayoConcat.kConcat __k_a_26 " none)")); pure (Except.ok __k_arg_27)) else (if (KayoMap.contains ((ctx).env).variants en) then (do let __k_arg_36 ← (do let __k_a_35 ← (do let __k_a_34 ← (do let __k_a_33 ← (do let __k_a_32 ← (do let __k_a_31 ← (do let __k_b_30 ← (do let __k_arg_29 ← (do let __k_arg_28 ← (KayoBody.lift (__kayo_fn_built_ty en e ctx)); pure (Option.some __k_arg_28)); KayoBody.lift (__kayo_fn_expr_ty __k_arg_29 ctx)); pure (KayoConcat.kConcat "(" __k_b_30)); pure (KayoConcat.kConcat __k_a_31 " ctor ")); pure (KayoConcat.kConcat __k_a_32 en)); pure (KayoConcat.kConcat __k_a_33 " ")); pure (KayoConcat.kConcat __k_a_34 vn)); pure (KayoConcat.kConcat __k_a_35 ")")); pure (Except.ok __k_arg_36)) else (pure (Except.error (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "unsupported:qualpath:" en) "::") vn))))) | (KExpr.QualCall ns op args) => ((__kayo_req_lower_qual_call ns op args ctx)) | (KExpr.QualStruct en vn fs) => (do let __k_lv_37 ← (KayoBody.lift (__kayo_fn_built_ty en e ctx)); (let ty := __k_lv_37; (do let __k_lv_40 ← (do let __k_tr_38 ← (do let __k_arg_39 ← (KayoBody.lift (__kayo_fn_built_fields (__kayo_fn_variant_field_decls en vn (ctx).env) ty ctx)); (__kayo_req_lower_field_inits fs __k_arg_39 ctx "_" ([] : List String))); KayoBody.err __k_tr_38); (let __k_p1_49 := (__k_lv_40).1; let __k_p2_50 := (__k_lv_40).2; (let base := __k_p1_49; (let fields := __k_p2_50; (if (base != "_") then (pure (Except.error "unsupported:variant-spread")) else (do let __k_arg_48 ← (do let __k_a_47 ← (do let __k_a_46 ← (do let __k_a_45 ← (do let __k_a_44 ← (do let __k_a_43 ← (do let __k_a_42 ← (do let __k_b_41 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some ty) ctx)); pure (KayoConcat.kConcat "(" __k_b_41)); pure (KayoConcat.kConcat __k_a_42 " variant ")); pure (KayoConcat.kConcat __k_a_43 en)); pure (KayoConcat.kConcat __k_a_44 " ")); pure (KayoConcat.kConcat __k_a_45 vn)); pure (KayoConcat.kConcat __k_a_46 (__kayo_fn_spaced fields))); pure (KayoConcat.kConcat __k_a_47 ")")); pure (Except.ok __k_arg_48))))))))) | (KExpr.Field base f) => (do let __k_lv_52 ← (do let __k_tr_51 ← ((__kayo_req_lower_expr base (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_51); (let lb := __k_lv_52; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(Unknown field \"" f) "\" ") lb) ")"))))) | (KExpr.Index base idx) => ((__kayo_req_lower_index base idx ctx)) | (KExpr.Try inner) => ((__kayo_req_lower_try inner ctx)) | (KExpr.IsPat base pat) => (do let __k_lv_53 ← (KayoBody.lift (__kayo_fn_infer base ctx)); (let sty := __k_lv_53; (do let __k_lv_55 ← (do let __k_tr_54 ← ((__kayo_req_lower_expr base (__kayo_fn_expecting ctx sty))); KayoBody.err __k_tr_54); (let lb := __k_lv_55; (do let __k_lv_57 ← (do let __k_tr_56 ← (KayoBody.lift (__kayo_fn_lower_pattern pat sty ctx)); KayoBody.err __k_tr_56); (let __k_p1_58 := (__k_lv_57).1; let __k_p2_59 := (__k_lv_57).2; (let lp := __k_p1_58; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(Bool is " lb) " ") lp) ")")))))))))) | (KExpr.Neg (KExpr.IntLit n)) => (do let __k_arg_61 ← (do let __k_arg_60 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) n)); KayoLift.kLift (__kayo_checked_num_node (__kayo_fn_literal_ty (ctx).expected) __k_arg_60)); pure (Except.ok __k_arg_61)) | (KExpr.Neg x) => (do let __k_lv_63 ← (do let __k_tr_62 ← ((__kayo_req_lower_expr x ctx)); KayoBody.err __k_tr_62); (let lx := __k_lv_63; (do let __k_arg_69 ← (do let __k_a_68 ← (do let __k_a_67 ← (do let __k_a_66 ← (do let __k_b_65 ← (do let __k_arg_64 ← (KayoBody.lift (__kayo_fn_expected_or_inferred e ctx)); KayoBody.lift (__kayo_fn_expr_ty __k_arg_64 ctx)); pure (KayoConcat.kConcat "(" __k_b_65)); pure (KayoConcat.kConcat __k_a_66 " unary Neg ")); pure (KayoConcat.kConcat __k_a_67 lx)); pure (KayoConcat.kConcat __k_a_68 ")")); pure (Except.ok __k_arg_69)))) | (KExpr.Not x) => (do let __k_lv_71 ← (do let __k_tr_70 ← ((__kayo_req_lower_expr x (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_70); (let lx := __k_lv_71; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat "(Bool unary Not " lx) ")"))))) | (KExpr.Add a b) => ((__kayo_req_lower_arith "Add" a b ctx)) | (KExpr.Sub a b) => ((__kayo_req_lower_arith "Sub" a b ctx)) | (KExpr.Mul a b) => ((__kayo_req_lower_arith "Mul" a b ctx)) | (KExpr.Div a b) => ((__kayo_req_lower_arith "Div" a b ctx)) | (KExpr.Rem a b) => ((__kayo_req_lower_arith "Rem" a b ctx)) | (KExpr.Shl a b) => ((__kayo_req_lower_arith "Shl" a b ctx)) | (KExpr.Shr a b) => ((__kayo_req_lower_arith "Shr" a b ctx)) | (KExpr.BitAnd a b) => ((__kayo_req_lower_arith "BitAnd" a b ctx)) | (KExpr.BitXor a b) => ((__kayo_req_lower_arith "BitXor" a b ctx)) | (KExpr.BitOr a b) => ((__kayo_req_lower_arith "BitOr" a b ctx)) | (KExpr.Concat a b) => ((__kayo_req_lower_concat e a b ctx)) | (KExpr.Eq a b) => ((__kayo_req_lower_compare "Eq" a b ctx)) | (KExpr.Ne a b) => ((__kayo_req_lower_compare "Ne" a b ctx)) | (KExpr.Lt a b) => ((__kayo_req_lower_compare "Lt" a b ctx)) | (KExpr.Le a b) => ((__kayo_req_lower_compare "Le" a b ctx)) | (KExpr.Gt a b) => ((__kayo_req_lower_compare "Gt" a b ctx)) | (KExpr.Ge a b) => ((__kayo_req_lower_compare "Ge" a b ctx)) | (KExpr.And a b) => ((__kayo_req_lower_logical "And" a b ctx)) | (KExpr.Or a b) => ((__kayo_req_lower_logical "Or" a b ctx)) | (KExpr.Implies a b) => ((__kayo_req_lower_logical "Implies" a b ctx)) | (KExpr.Pipe a (KExpr.QualCall ns op args)) => ((__kayo_req_lower_qual_call ns op (KayoConcat.kConcat [a] args) ctx)) | (KExpr.Pipe a (KExpr.Call name args)) => ((__kayo_req_lower_call name (KayoConcat.kConcat [a] args) ctx)) | (KExpr.Pipe a (KExpr.Var name)) => ((__kayo_req_lower_call name [a] ctx)) | (KExpr.Pipe a (KExpr.QualPath ns op)) => ((__kayo_req_lower_qual_call ns op [a] ctx)) | (KExpr.Pipe a (KExpr.Inst ts (KExpr.Call name args))) => ((__kayo_req_lower_inst ts (KExpr.Call name (KayoConcat.kConcat [a] args)) ctx)) | (KExpr.Pipe a (KExpr.Inst ts (KExpr.QualCall ns op args))) => ((__kayo_req_lower_inst ts (KExpr.QualCall ns op (KayoConcat.kConcat [a] args)) ctx)) | (KExpr.Pipe a (KExpr.Inst ts (KExpr.QualPath ns op))) => ((__kayo_req_lower_inst ts (KExpr.QualCall ns op [a]) ctx)) | (KExpr.Pipe a (KExpr.Turbofish n ts tail)) => ((__kayo_req_lower_expr (KExpr.Pipe a (__kayo_fn_turbofish_inst n ts tail)) ctx)) | (KExpr.Pipe _ _) => (pure (Except.error "unsupported:pipe-target")) | (KExpr.If (KCondExpr.Wrap «cond») then_b else_opt) => ((__kayo_req_lower_if e «cond» then_b else_opt ctx)) | (KExpr.Match (KCondExpr.Wrap scrut) arms) => ((__kayo_req_lower_match e scrut arms ctx)) | (KExpr.Let p ann rhs body) => (do let __k_lv_73 ← (do let __k_tr_72 ← ((__kayo_req_lower_let_head p ann rhs ctx)); KayoBody.err __k_tr_72); (let __k_p1_87 := (__k_lv_73).1; let __k_p2_88 := (__k_lv_73).2; (let lp := __k_p1_87; (let __k_p1_89 := (__k_p2_88).1; let __k_p2_90 := (__k_p2_88).2; (let ty_s := __k_p1_89; (let __k_p1_91 := (__k_p2_90).1; let __k_p2_92 := (__k_p2_90).2; (let lrhs := __k_p1_91; (let c1 := __k_p2_92; (do let __k_lv_75 ← (do let __k_tr_74 ← ((__kayo_req_lower_expr body c1)); KayoBody.err __k_tr_74); (let lb := __k_lv_75; (do let __k_arg_86 ← (do let __k_a_85 ← (do let __k_a_84 ← (do let __k_a_83 ← (do let __k_a_82 ← (do let __k_a_81 ← (do let __k_a_80 ← (do let __k_a_79 ← (do let __k_a_78 ← (do let __k_a_77 ← (do let __k_b_76 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (KayoConcat.kConcat "(" __k_b_76)); pure (KayoConcat.kConcat __k_a_77 " let ")); pure (KayoConcat.kConcat __k_a_78 lp)); pure (KayoConcat.kConcat __k_a_79 " ")); pure (KayoConcat.kConcat __k_a_80 ty_s)); pure (KayoConcat.kConcat __k_a_81 " ")); pure (KayoConcat.kConcat __k_a_82 lrhs)); pure (KayoConcat.kConcat __k_a_83 " ")); pure (KayoConcat.kConcat __k_a_84 lb)); pure (KayoConcat.kConcat __k_a_85 ")")); pure (Except.ok __k_arg_86)))))))))))) | (KExpr.Forall v xs body) => ((__kayo_req_lower_quant true v xs body ctx)) | (KExpr.Exists v xs body) => ((__kayo_req_lower_quant false v xs body ctx)) | (KExpr.Lambda _ _) => (pure (Except.error "unsupported:lambda")) | (KExpr.MachineInit _ _) | (KExpr.MachineRun _ _) | (KExpr.MethodCall _ _ _) => (pure (Except.error "unsupported:machine-expr")) | (KExpr.Handle _ _) | (KExpr.HandleEffect _ _) => (pure (Except.error "unsupported:effect-handler"))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_field_inits (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String (String × (List String))) :=
  KayoBody.finish ((match fs with | [] => (pure (Except.ok (base, acc))) | ((KFieldInit.Spread x) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr x (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_0); (let b := __k_lv_1; ((__kayo_req_lower_field_inits rest decls ctx b acc)))) | ((KFieldInit.Shorthand n) :: rest) => (do let __k_lv_5 ← (do let __k_tr_2 ← (do let __k_arg_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_field_type decls n)); pure (__kayo_fn_expecting ctx __k_arg_3)); (__kayo_req_lower_expr (KExpr.Var n) __k_arg_4)); KayoBody.err __k_tr_2); (let v := __k_lv_5; ((__kayo_req_lower_field_inits rest decls ctx base (acc ++ [(KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" n) " ") v) ")")]))))) | ((KFieldInit.Init n x) :: rest) => (do let __k_lv_9 ← (do let __k_tr_6 ← (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_field_type decls n)); pure (__kayo_fn_expecting ctx __k_arg_7)); (__kayo_req_lower_expr x __k_arg_8)); KayoBody.err __k_tr_6); (let v := __k_lv_9; ((__kayo_req_lower_field_inits rest decls ctx base (acc ++ [(KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" n) " ") v) ")")])))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String (String × (List String)))) Except.error
def __kayo_body_lower_fold (args : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((match args with | (xs :: (z :: [(KExpr.Lambda ps_l body)])) => (let __k_scrut_0 := (__kayo_fn_pat_list_vec ps_l); (match __k_scrut_0 with | ((KPat.Var a) :: [(KPat.Var v)]) => (do let __k_lv_2 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_infer_call "List" "fold" args (ctx).env (ctx).types (KayoMap.empty : KayoMap String (Bool × KType)))); KayoBody.lift (__kayo_fn_pick (ctx).expected __k_arg_1)); (let acc_ty := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_lower_expr xs (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_3); (let lxs := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_lower_expr z (__kayo_fn_expecting ctx acc_ty))); KayoBody.err __k_tr_5); (let lz := __k_lv_6; (do let __k_lv_7 ← (KayoLift.kLift (__kayo_checked_bind_fresh ctx a acc_ty)); (let __k_p1_29 := (__k_lv_7).1; let __k_p2_30 := (__k_lv_7).2; (let aid := __k_p1_29; (let c1 := __k_p2_30; (do let __k_lv_11 ← (do let __k_arg_10 ← (do let __k_arg_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_infer xs ctx)); pure (__kayo_fn_type_arg __k_arg_8 (0 : UInt64))); pure (__kayo_fn_known __k_arg_9)); KayoLift.kLift (__kayo_checked_bind_fresh c1 v __k_arg_10)); (let __k_p1_27 := (__k_lv_11).1; let __k_p2_28 := (__k_lv_11).2; (let vid := __k_p1_27; (let c2 := __k_p2_28; (do let __k_lv_13 ← (do let __k_tr_12 ← ((__kayo_req_lower_expr body (__kayo_fn_expecting c2 acc_ty))); KayoBody.err __k_tr_12); (let lb := __k_lv_13; (do let __k_arg_26 ← (do let __k_a_25 ← (do let __k_a_24 ← (do let __k_a_23 ← (do let __k_a_22 ← (do let __k_a_21 ← (do let __k_a_20 ← (do let __k_a_19 ← (do let __k_a_18 ← (do let __k_a_17 ← (do let __k_a_16 ← (do let __k_a_15 ← (do let __k_b_14 ← (KayoBody.lift (__kayo_fn_expr_ty acc_ty ctx)); pure (KayoConcat.kConcat "(" __k_b_14)); pure (KayoConcat.kConcat __k_a_15 " fold ")); pure (KayoConcat.kConcat __k_a_16 lxs)); pure (KayoConcat.kConcat __k_a_17 " ")); pure (KayoConcat.kConcat __k_a_18 lz)); pure (KayoConcat.kConcat __k_a_19 " ")); pure (KayoConcat.kConcat __k_a_20 (toString (aid : Int)))); pure (KayoConcat.kConcat __k_a_21 " ")); pure (KayoConcat.kConcat __k_a_22 (toString (vid : Int)))); pure (KayoConcat.kConcat __k_a_23 " ")); pure (KayoConcat.kConcat __k_a_24 lb)); pure (KayoConcat.kConcat __k_a_25 ")")); pure (Except.ok __k_arg_26)))))))))))))))))) | _ => (pure (Except.error "unsupported:fold-lambda-pattern")))) | _ => (pure (Except.error "unsupported:fold-arguments"))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_generic_call (name : String) (args : (List KExpr)) (explicit : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_0 ← (pure (KayoMap.getOr ((ctx).env).generic_fns name (([] : List String), ([] : List KType)))); (let __k_p1_34 := (__k_lv_0).1; let __k_p2_35 := (__k_lv_0).2; (let names := __k_p1_34; (let formals := __k_p2_35; (do let __k_lv_1 ← (if ((UInt64.ofNat (explicit).length) == (0 : UInt64)) then (KayoBody.lift (__kayo_fn_generic_call_subst name names formals args (__kayo_fn_component_type (ctx).expected) ({ (ctx).env with local_types := (ctx).types } : CheckEnv))) else (KayoBody.lift (__kayo_fn_bind_types names explicit))); (let subst := __k_lv_1; (do let __k_lv_6 ← (do let __k_arg_5 ← (do let __k_fl_2 ← (pure names); let __k_fi_3 ← (pure ([] : List KType)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let n := __fold_el_1; (pure (__fold_acc_0 ++ [(KayoMap.getOr subst n KType.Any)])))) __k_fi_3); KayoBody.lift (__kayo_fn_settled __k_arg_5)); (let ts := __k_lv_6; (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_bind_types names ts)); (let solved := __k_lv_7; (do let __k_lv_14 ← (do let __k_tr_8 ← (do let __k_arg_13 ← (do let __k_fl_9 ← (pure formals); let __k_fi_10 ← (pure ([] : List KType)); __k_fl_9.foldlM (fun __fold_acc_2 __fold_el_3 => (let t := __fold_el_3; (do let __k_e_12 ← (KayoBody.lift (__kayo_fn_substitute_type t solved)); pure (__fold_acc_2 ++ [__k_e_12])))) __k_fi_10); (__kayo_req_lower_args args __k_arg_13 ctx)); KayoBody.err __k_tr_8); (let ls := __k_lv_14; (do let __k_lv_15 ← (KayoBody.lift (__kayo_fn_substitute_type (KayoMap.getOr ((ctx).env).fns_ret name KType.Any) solved)); (let ret := __k_lv_15; (do let __k_lv_26 ← (do let __k_if_18 ← (do let __k_fl_16 ← (pure ts); let __k_fi_17 ← (pure true); __k_fl_16.foldlM (fun ok t => (if ok then (KayoBody.lift (__kayo_fn_determined t)) else pure false)) __k_fi_17); if __k_if_18 then (do let __k_a_25 ← (do let __k_b_24 ← (do let __k_arg_23 ← (do let __k_fl_19 ← (pure ts); let __k_fi_20 ← (pure ([] : List String)); __k_fl_19.foldlM (fun __fold_acc_4 __fold_el_5 => (let t := __fold_el_5; (do let __k_e_22 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some t) ctx)); pure (__fold_acc_4 ++ [__k_e_22])))) __k_fi_20); pure (__kayo_fn_join_space __k_arg_23)); pure (KayoConcat.kConcat " [" __k_b_24)); pure (KayoConcat.kConcat __k_a_25 "]")) else (pure "")); (let shown := __k_lv_26; (do let __k_arg_33 ← (do let __k_a_32 ← (do let __k_a_31 ← (do let __k_a_30 ← (do let __k_a_29 ← (do let __k_a_28 ← (do let __k_b_27 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some ret) ctx)); pure (KayoConcat.kConcat "(" __k_b_27)); pure (KayoConcat.kConcat __k_a_28 " call ")); pure (KayoConcat.kConcat __k_a_29 name)); pure (KayoConcat.kConcat __k_a_30 shown)); pure (KayoConcat.kConcat __k_a_31 (__kayo_fn_spaced ls))); pure (KayoConcat.kConcat __k_a_32 ")")); pure (Except.ok __k_arg_33)))))))))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_guarded (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_split_unguarded arms ([] : List KMatchArm))); (let __k_p1_12 := (__k_lv_0).1; let __k_p2_13 := (__k_lv_0).2; (let plain := __k_p1_12; (let rest := __k_p2_13; (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_lower_arms plain sty ctx)); KayoBody.err __k_tr_1); (let la := __k_lv_2; (match rest with | [] => (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" t) " match ") sref) (__kayo_fn_spaced la)) ")"))) | ((KMatchArm.Arm p guard body) :: more) => (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_lower_guarded more sref sty t ctx)); KayoBody.err __k_tr_3); (let fall := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_lower_pattern p sty ctx)); KayoBody.err __k_tr_5); (let __k_p1_10 := (__k_lv_6).1; let __k_p2_11 := (__k_lv_6).2; (let lp := __k_p1_10; (let c1 := __k_p2_11; (do let __k_lv_9 ← (match guard with | (Option.some g) => (do let __k_tr_7 ← ((__kayo_req_lower_where g body fall t c1)); KayoBody.err __k_tr_7) | Option.none => (do let __k_tr_8 ← ((__kayo_req_lower_expr body c1)); KayoBody.err __k_tr_8)); (let lb := __k_lv_9; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" t) " match ") sref) (__kayo_fn_spaced (KayoConcat.kConcat la [(KayoConcat.kConcat (KayoConcat.kConcat lp " ") lb), (KayoConcat.kConcat "(wild) " fall)]))) ")")))))))))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_if (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_expected_or_inferred e ctx)); pure (__kayo_fn_expecting ctx __k_arg_0)); (let c := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr «cond» (__kayo_fn_expecting_ty c KType.Bool))); KayoBody.err __k_tr_2); (let lc := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_block then_b c)); KayoBody.err __k_tr_4); (let lt := __k_lv_5; (do let __k_lv_7 ← (match else_opt with | (Option.some x) => (do let __k_tr_6 ← ((__kayo_req_lower_expr x c)); KayoBody.err __k_tr_6) | Option.none => (pure "(Unit unit)")); (let le := __k_lv_7; (do let __k_arg_16 ← (do let __k_a_15 ← (do let __k_a_14 ← (do let __k_a_13 ← (do let __k_a_12 ← (do let __k_a_11 ← (do let __k_a_10 ← (do let __k_a_9 ← (do let __k_b_8 ← (KayoBody.lift (__kayo_fn_expr_ty (c).expected c)); pure (KayoConcat.kConcat "(" __k_b_8)); pure (KayoConcat.kConcat __k_a_9 " if ")); pure (KayoConcat.kConcat __k_a_10 lc)); pure (KayoConcat.kConcat __k_a_11 " ")); pure (KayoConcat.kConcat __k_a_12 lt)); pure (KayoConcat.kConcat __k_a_13 " ")); pure (KayoConcat.kConcat __k_a_14 le)); pure (KayoConcat.kConcat __k_a_15 ")")); pure (Except.ok __k_arg_16)))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_index (base : KExpr) (idx : Int) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr base (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_0); (let lb := __k_lv_1; (do let __k_lv_3 ← (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_infer base ctx)); (match __k_scrut_2 with | (Option.some (KType.Tuple _ rest)) => (KayoLift.kLift (KayoInt.kAdd (1 : Int) (Int.ofNat (UInt64.ofNat ((__kayo_fn_type_list_vec rest)).length).toNat))) | _ => (pure (0 : Int)))); (let arity := __k_lv_3; (if (idx == (0 : Int)) then (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat "(Unknown field \"0\" " lb) ")"))) else (if (arity == (0 : Int)) then (pure (Except.error "untyped-tuple-index")) else (if (decide (idx >= arity)) then (pure (Except.error "tuple-index-out-of-range")) else (do let __k_if_5 ← (do let __k_cmp_4 ← (KayoLift.kLift (KayoInt.kSub arity (1 : Int))); pure (idx == __k_cmp_4)); if __k_if_5 then (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_ones idx lb)); pure (Except.ok __k_arg_6)) else (do let __k_arg_9 ← (do let __k_a_8 ← (do let __k_b_7 ← (KayoBody.lift (__kayo_fn_ones idx lb)); pure (KayoConcat.kConcat "(Unknown field \"0\" " __k_b_7)); pure (KayoConcat.kConcat __k_a_8 ")")); pure (Except.ok __k_arg_9)))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_inst (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  (match target with | (KExpr.Call name args) => ((__kayo_req_lower_generic_call name args ts ctx)) | (KExpr.QualCall ns op (base :: rest)) => (let __k_scrut_0 := (__kayo_fn_qual_builtin ns op); (match __k_scrut_0 with | (Option.some bop) => (if (__kayo_fn_builtin_constructor op) then (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_inst_type ns ts)); pure (__kayo_fn_expecting_ty ctx __k_arg_1)); (__kayo_req_lower_expr target __k_arg_2)) else (do let __k_lv_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_inst_type ns ts)); KayoBody.lift (__kayo_fn_inst_base __k_arg_3 base (ctx).env (ctx).types (KayoMap.empty : KayoMap String (Bool × KType)))); (let typed := __k_lv_4; ((__kayo_req_lower_builtin ns op bop (KayoConcat.kConcat [base] rest) (KayoConcat.kConcat [(KExpr.Unconstrained typed)] rest) ctx))))) | Option.none => (do let __k_if_5 ← (if (ns == "List") then (pure (op == "fold")) else pure false); if __k_if_5 then ((__kayo_req_lower_expr target ctx)) else (do let __k_arg_7 ← (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_inst_type ns ts)); pure (__kayo_fn_expecting_ty ctx __k_arg_6)); (__kayo_req_lower_expr target __k_arg_7))))) | _ => (do let __k_arg_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_inst_type ((__kayo_fn_inst_target target)).snd ts)); pure (__kayo_fn_expecting_ty ctx __k_arg_8)); (__kayo_req_lower_expr target __k_arg_9)))
def __kayo_body_lower_let_head (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String (String × (String × (String × LowerCtx)))) :=
  KayoBody.finish ((do let __k_lv_0 ← (match ann with | (Option.some t) => (pure (Option.some t)) | Option.none => (KayoBody.lift (__kayo_fn_infer rhs ctx))); (let rhs_ty := __k_lv_0; (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_lower_expr rhs (__kayo_fn_expecting ctx rhs_ty))); KayoBody.err __k_tr_1); (let lrhs := __k_lv_2; (do let __k_lv_3 ← (match ann with | (Option.some t) => (KayoBody.lift (__kayo_fn_sig_ty t ((ctx).env).nat_bounds)) | Option.none => (pure "Unknown")); (let ty_s := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_lower_pattern p rhs_ty ctx)); KayoBody.err __k_tr_4); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let lp := __k_p1_6; (let c1 := __k_p2_7; (pure (Except.ok (lp, (ty_s, (lrhs, c1))))))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String (String × (String × (String × LowerCtx))))) Except.error
def __kayo_body_lower_list (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_expected_or_inferred e ctx)); pure (__kayo_fn_expecting ctx __k_arg_0)); (let whole := __k_lv_1; (let elem := (__kayo_fn_expecting ctx (__kayo_fn_known (__kayo_fn_type_arg (whole).expected (0 : UInt64)))); (if (__kayo_fn_has_spread items) then ((__kayo_req_lower_list_spread items whole elem)) else (do let __k_lv_9 ← (do let __k_tr_3 ← (do let __k_arg_8 ← (do let __k_fl_4 ← (pure items); let __k_fi_5 ← (pure ([] : List KExpr)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let el := __fold_el_1; (do let __k_e_7 ← (match el with | (KListElem.Expr x) | (KListElem.Spread x) => (pure x)); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_5); (__kayo_req_lower_all __k_arg_8 elem)); KayoBody.err __k_tr_3); (let ls := __k_lv_9; (do let __k_arg_14 ← (do let __k_a_13 ← (do let __k_a_12 ← (do let __k_a_11 ← (do let __k_b_10 ← (KayoBody.lift (__kayo_fn_expr_ty (whole).expected whole)); pure (KayoConcat.kConcat "(" __k_b_10)); pure (KayoConcat.kConcat __k_a_11 " list")); pure (KayoConcat.kConcat __k_a_12 (__kayo_fn_spaced ls))); pure (KayoConcat.kConcat __k_a_13 ")")); pure (Except.ok __k_arg_14)))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_list_spread (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((match items with | [] => (do let __k_arg_2 ← (do let __k_a_1 ← (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_expr_ty (whole).expected whole)); pure (KayoConcat.kConcat "(" __k_b_0)); pure (KayoConcat.kConcat __k_a_1 " list)")); pure (Except.ok __k_arg_2)) | [(KListElem.Spread x)] => ((__kayo_req_lower_expr x whole)) | ((KListElem.Spread x) :: rest) => (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_lower_expr x whole)); KayoBody.err __k_tr_3); (let lx := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_lower_list_spread rest whole elem)); KayoBody.err __k_tr_5); (let lr := __k_lv_6; (do let __k_arg_13 ← (do let __k_a_12 ← (do let __k_a_11 ← (do let __k_a_10 ← (do let __k_a_9 ← (do let __k_a_8 ← (do let __k_b_7 ← (KayoBody.lift (__kayo_fn_expr_ty (whole).expected whole)); pure (KayoConcat.kConcat "(" __k_b_7)); pure (KayoConcat.kConcat __k_a_8 " binary Concat Concat ")); pure (KayoConcat.kConcat __k_a_9 lx)); pure (KayoConcat.kConcat __k_a_10 " ")); pure (KayoConcat.kConcat __k_a_11 lr)); pure (KayoConcat.kConcat __k_a_12 ")")); pure (Except.ok __k_arg_13)))))) | ((KListElem.Expr x) :: rest) => (do let __k_lv_15 ← (do let __k_tr_14 ← ((__kayo_req_lower_expr x elem)); KayoBody.err __k_tr_14); (let lx := __k_lv_15; (do let __k_lv_17 ← (do let __k_tr_16 ← ((__kayo_req_lower_list_spread rest whole elem)); KayoBody.err __k_tr_16); (let lr := __k_lv_17; (do let __k_arg_24 ← (do let __k_a_23 ← (do let __k_a_22 ← (do let __k_a_21 ← (do let __k_a_20 ← (do let __k_a_19 ← (do let __k_b_18 ← (KayoBody.lift (__kayo_fn_expr_ty (whole).expected whole)); pure (KayoConcat.kConcat "(" __k_b_18)); pure (KayoConcat.kConcat __k_a_19 " cons ")); pure (KayoConcat.kConcat __k_a_20 lx)); pure (KayoConcat.kConcat __k_a_21 " ")); pure (KayoConcat.kConcat __k_a_22 lr)); pure (KayoConcat.kConcat __k_a_23 ")")); pure (Except.ok __k_arg_24))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_logical (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr a (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_0); (let la := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr b (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_2); (let lb := __k_lv_3; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(Bool binary " op) " Logical ") la) " ") lb) ")"))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_match (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_expected_or_inferred e ctx)); pure (__kayo_fn_expecting ctx __k_arg_0)); (let c := __k_lv_1; (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_infer scrut c)); (let sty := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_lower_expr scrut (__kayo_fn_expecting c sty))); KayoBody.err __k_tr_3); (let ls := __k_lv_4; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_expr_ty (c).expected c)); (let t := __k_lv_5; (do let __k_if_6 ← (KayoLift.kLift (__kayo_fn_has_guard arms)); if __k_if_6 then (let sid := (c).next_id; (do let __k_lv_9 ← (do let __k_sf_8 ← (KayoLift.kLift (KayoInt.kAdd sid (1 : Int))); pure ({ c with next_id := __k_sf_8 } : LowerCtx)); (let c1 := __k_lv_9; (do let __k_lv_14 ← (do let __k_a_13 ← (do let __k_a_12 ← (do let __k_a_11 ← (do let __k_b_10 ← (KayoBody.lift (__kayo_fn_expr_ty sty c)); pure (KayoConcat.kConcat "(" __k_b_10)); pure (KayoConcat.kConcat __k_a_11 " var ")); pure (KayoConcat.kConcat __k_a_12 (toString (sid : Int)))); pure (KayoConcat.kConcat __k_a_13 ")")); (let sref := __k_lv_14; (do let __k_lv_16 ← (do let __k_tr_15 ← ((__kayo_req_lower_guarded arms sref sty t c1)); KayoBody.err __k_tr_15); (let body := __k_lv_16; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" t) " let (bind ") (toString (sid : Int))) ") Unknown ") ls) " ") body) ")")))))))))) else (do let __k_lv_18 ← (do let __k_tr_17 ← ((__kayo_req_lower_arms arms sty c)); KayoBody.err __k_tr_17); (let la := __k_lv_18; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" t) " match ") ls) (__kayo_fn_spaced la)) ")")))))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_qual_call (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_if_0 ← (if (ns == "Option") then (pure (op == "Some")) else pure false); if __k_if_0 then ((__kayo_req_lower_wrap "some" args (__kayo_fn_type_arg (ctx).expected (0 : UInt64)) ctx)) else (do let __k_if_1 ← (if (ns == "Result") then (pure (op == "Ok")) else pure false); if __k_if_1 then ((__kayo_req_lower_wrap "ok" args (__kayo_fn_type_arg (ctx).expected (0 : UInt64)) ctx)) else (do let __k_if_2 ← (if (ns == "Result") then (pure (op == "Err")) else pure false); if __k_if_2 then ((__kayo_req_lower_wrap "err" args (__kayo_fn_type_arg (ctx).expected (1 : UInt64)) ctx)) else (do let __k_if_3 ← (if (ns == "List") then (pure (op == "fold")) else pure false); if __k_if_3 then ((__kayo_req_lower_fold args ctx)) else (if (KayoMap.contains ((ctx).env).variants ns) then (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_built_ty ns (KExpr.QualCall ns op args) ctx)); (let ty := __k_lv_4; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_member_bindings (Option.some ty) (ctx).env)); (let subst := __k_lv_5; (do let __k_lv_12 ← (do let __k_tr_6 ← (do let __k_arg_11 ← (do let __k_fl_7 ← (pure (__kayo_fn_variant_tuple_types_m13lower_to_core ns op (ctx).env)); let __k_fi_8 ← (pure ([] : List KType)); __k_fl_7.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_10 ← (KayoBody.lift (__kayo_fn_substitute_type t subst)); pure (__fold_acc_0 ++ [__k_e_10])))) __k_fi_8); (__kayo_req_lower_args args __k_arg_11 ctx)); KayoBody.err __k_tr_6); (let ls := __k_lv_12; (do let __k_arg_20 ← (do let __k_a_19 ← (do let __k_a_18 ← (do let __k_a_17 ← (do let __k_a_16 ← (do let __k_a_15 ← (do let __k_a_14 ← (do let __k_b_13 ← (KayoBody.lift (__kayo_fn_expr_ty (Option.some ty) ctx)); pure (KayoConcat.kConcat "(" __k_b_13)); pure (KayoConcat.kConcat __k_a_14 " ctor ")); pure (KayoConcat.kConcat __k_a_15 ns)); pure (KayoConcat.kConcat __k_a_16 " ")); pure (KayoConcat.kConcat __k_a_17 op)); pure (KayoConcat.kConcat __k_a_18 (__kayo_fn_spaced ls))); pure (KayoConcat.kConcat __k_a_19 ")")); pure (Except.ok __k_arg_20)))))))) else (do let __k_if_21 ← (if (KayoSet.contains ((ctx).env).hooks ns) then pure true else (pure (KayoMap.contains ((ctx).env).effect_ops ns))); if __k_if_21 then (pure (Except.error "unsupported:hook-call")) else (let __k_scrut_22 := (__kayo_fn_qual_builtin ns op); (match __k_scrut_22 with | (Option.some bop) => ((__kayo_req_lower_builtin ns op bop args args ctx)) | Option.none => (pure (Except.error (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "unsupported:qualcall:" ns) "::") op))))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_quant (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((let __k_scrut_0 := (KayoMap.get (ctx).vars xs); (match __k_scrut_0 with | (Option.some lid) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_checked_bind_fresh ctx v (__kayo_fn_known (__kayo_fn_type_arg (KayoMap.get (ctx).types xs) (0 : UInt64))))); (let __k_p1_13 := (__k_lv_1).1; let __k_p2_14 := (__k_lv_1).2; (let vid := __k_p1_13; (let c1 := __k_p2_14; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr body (__kayo_fn_expecting_ty c1 KType.Bool))); KayoBody.err __k_tr_2); (let lb := __k_lv_3; (do let __k_arg_12 ← (do let __k_a_11 ← (do let __k_a_10 ← (do let __k_a_9 ← (do let __k_a_8 ← (do let __k_a_7 ← (do let __k_a_6 ← (do let __k_a_5 ← (do let __k_b_4 ← (if universal then (pure "true") else (pure "false")); pure (KayoConcat.kConcat "(Bool quant " __k_b_4)); pure (KayoConcat.kConcat __k_a_5 " ")); pure (KayoConcat.kConcat __k_a_6 (toString (vid : Int)))); pure (KayoConcat.kConcat __k_a_7 " ")); pure (KayoConcat.kConcat __k_a_8 (toString (lid : Int)))); pure (KayoConcat.kConcat __k_a_9 " ")); pure (KayoConcat.kConcat __k_a_10 lb)); pure (KayoConcat.kConcat __k_a_11 ")")); pure (Except.ok __k_arg_12)))))))) | Option.none => (pure (Except.error (KayoConcat.kConcat "unsupported:quantifier-domain:" xs))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_try (inner : KExpr) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_infer inner ctx)); (let it := __k_lv_0; (do let __k_lv_1 ← (match it with | (Option.some (KType.Generic "Option" _)) => (pure "Option") | (Option.some (KType.Generic "Result" _)) => (pure "Result") | _ => (pure "")); (let kind := __k_lv_1; (if (kind == "") then (pure (Except.error "untyped-try-operand")) else (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr inner (__kayo_fn_expecting ctx it))); KayoBody.err __k_tr_2); (let li := __k_lv_3; (do let __k_arg_10 ← (do let __k_a_9 ← (do let __k_a_8 ← (do let __k_a_7 ← (do let __k_a_6 ← (do let __k_a_5 ← (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_expr_ty (__kayo_fn_known (__kayo_fn_type_arg it (0 : UInt64))) ctx)); pure (KayoConcat.kConcat "(" __k_b_4)); pure (KayoConcat.kConcat __k_a_5 " try ")); pure (KayoConcat.kConcat __k_a_6 kind)); pure (KayoConcat.kConcat __k_a_7 " ")); pure (KayoConcat.kConcat __k_a_8 li)); pure (KayoConcat.kConcat __k_a_9 ")")); pure (Except.ok __k_arg_10))))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_tuple_expr (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok "(Unit unit)")) | [x] => (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); pure (__kayo_fn_expecting ctx __k_arg_0)); (__kayo_req_lower_expr x __k_arg_1)) | (x :: rest) => (do let __k_lv_5 ← (do let __k_tr_2 ← (do let __k_arg_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_head_ty tys)); pure (__kayo_fn_expecting ctx __k_arg_3)); (__kayo_req_lower_expr x __k_arg_4)); KayoBody.err __k_tr_2); (let a := __k_lv_5; (do let __k_lv_8 ← (do let __k_tr_6 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_tail_tys tys)); (__kayo_req_lower_tuple_expr rest __k_arg_7 ctx)); KayoBody.err __k_tr_6); (let b := __k_lv_8; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(Unknown pair " a) " ") b) ")")))))))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_where (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((match b with | (KBlock.Empty ) => ((__kayo_req_lower_expr body ctx)) | (KBlock.Tail e) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr e (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_0); (let le := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_lower_expr body ctx)); KayoBody.err __k_tr_2); (let lb := __k_lv_3; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" t) " let (wild) Unknown ") le) " ") lb) ")"))))))) | (KBlock.ExprSeq e rest) | (KBlock.StmtSeq (KStmt.Expr e) rest) | (KBlock.StmtSeq (KStmt.Discard e) rest) => (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_expr e (__kayo_fn_expecting ctx Option.none))); KayoBody.err __k_tr_4); (let le := __k_lv_5; (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_lower_where rest body fall t ctx)); KayoBody.err __k_tr_6); (let lr := __k_lv_7; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" t) " let (wild) Unknown ") le) " ") lr) ")"))))))) | (KBlock.StmtSeq (KStmt.Requires c) rest) => (do let __k_lv_9 ← (do let __k_tr_8 ← ((__kayo_req_lower_expr c (__kayo_fn_expecting_ty ctx KType.Bool))); KayoBody.err __k_tr_8); (let lc := __k_lv_9; (do let __k_lv_11 ← (do let __k_tr_10 ← ((__kayo_req_lower_where rest body fall t ctx)); KayoBody.err __k_tr_10); (let lr := __k_lv_11; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" t) " if ") lc) " ") lr) " ") fall) ")"))))))) | (KBlock.StmtSeq (KStmt.Let p Option.none rhs) rest) => (do let __k_lv_13 ← (do let __k_tr_12 ← ((__kayo_req_lower_let_head p Option.none rhs ctx)); KayoBody.err __k_tr_12); (let __k_p1_16 := (__k_lv_13).1; let __k_p2_17 := (__k_lv_13).2; (let lp := __k_p1_16; (let __k_p1_18 := (__k_p2_17).1; let __k_p2_19 := (__k_p2_17).2; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (let lrhs := __k_p1_20; (let c1 := __k_p2_21; (do let __k_lv_15 ← (do let __k_tr_14 ← ((__kayo_req_lower_where rest body fall t c1)); KayoBody.err __k_tr_14); (let lr := __k_lv_15; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" t) " match ") lrhs) " ") lp) " ") lr) " (wild) ") fall) ")")))))))))))) | (KBlock.StmtSeq (KStmt.Let p ann rhs) rest) => (let sid := (ctx).next_id; (do let __k_lv_26 ← (do let __k_tr_23 ← (do let __k_arg_25 ← (do let __k_sf_24 ← (KayoLift.kLift (KayoInt.kAdd sid (1 : Int))); pure ({ ctx with next_id := __k_sf_24 } : LowerCtx)); (__kayo_req_lower_let_head p ann rhs __k_arg_25)); KayoBody.err __k_tr_23); (let __k_p1_34 := (__k_lv_26).1; let __k_p2_35 := (__k_lv_26).2; (let lp := __k_p1_34; (let __k_p1_36 := (__k_p2_35).1; let __k_p2_37 := (__k_p2_35).2; (let ty_s := __k_p1_36; (let __k_p1_38 := (__k_p2_37).1; let __k_p2_39 := (__k_p2_37).2; (let lrhs := __k_p1_38; (let c1 := __k_p2_39; (do let __k_lv_28 ← (do let __k_tr_27 ← ((__kayo_req_lower_where rest body fall t c1)); KayoBody.err __k_tr_27); (let lr := __k_lv_28; (do let __k_lv_33 ← (do let __k_a_32 ← (do let __k_a_31 ← (do let __k_a_30 ← (do let __k_b_29 ← (KayoBody.lift (__kayo_fn_expr_ty ann ctx)); pure (KayoConcat.kConcat "(" __k_b_29)); pure (KayoConcat.kConcat __k_a_30 " var ")); pure (KayoConcat.kConcat __k_a_31 (toString (sid : Int)))); pure (KayoConcat.kConcat __k_a_32 ")")); (let sref := __k_lv_33; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" t) " let (bind ") (toString (sid : Int))) ") ") ty_s) " ") lrhs) " (") t) " match ") sref) " ") lp) " ") lr) " (wild) ") fall) "))")))))))))))))))) | (KBlock.StmtSeq (KStmt.Emit _) _) => (pure (Except.error "unsupported:emit"))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def __kayo_body_lower_wrap (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) : KayoBody kayo_lower_allIn kayo_lower_allOut Empty (Except String String) :=
  KayoBody.finish ((match args with | [x] => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_lower_expr x (__kayo_fn_expecting ctx (__kayo_fn_known inner)))); KayoBody.err __k_tr_0); (let lx := __k_lv_1; (do let __k_arg_8 ← (do let __k_a_7 ← (do let __k_a_6 ← (do let __k_a_5 ← (do let __k_a_4 ← (do let __k_a_3 ← (do let __k_b_2 ← (KayoBody.lift (__kayo_fn_expr_ty (ctx).expected ctx)); pure (KayoConcat.kConcat "(" __k_b_2)); pure (KayoConcat.kConcat __k_a_3 " ")); pure (KayoConcat.kConcat __k_a_4 tag)); pure (KayoConcat.kConcat __k_a_5 " ")); pure (KayoConcat.kConcat __k_a_6 lx)); pure (KayoConcat.kConcat __k_a_7 ")")); pure (Except.ok __k_arg_8)))) | _ => (pure (Except.error (KayoConcat.kConcat (KayoConcat.kConcat "invalid-" tag) "-arity")))) : KayoBody kayo_lower_allIn kayo_lower_allOut String (Except String String)) Except.error
def kayo_lower_all_body : kayo_lower_allIn → KayoBody kayo_lower_allIn kayo_lower_allOut Empty kayo_lower_allOut
  | .call_lower_all xs ctx => do let v ← __kayo_body_lower_all xs ctx; pure (.ret_lower_all v)
  | .call_lower_args xs tys ctx => do let v ← __kayo_body_lower_args xs tys ctx; pure (.ret_lower_args v)
  | .call_lower_arith op a b ctx => do let v ← __kayo_body_lower_arith op a b ctx; pure (.ret_lower_arith v)
  | .call_lower_arms arms sty ctx => do let v ← __kayo_body_lower_arms arms sty ctx; pure (.ret_lower_arms v)
  | .call_lower_block b ctx => do let v ← __kayo_body_lower_block b ctx; pure (.ret_lower_block v)
  | .call_lower_builtin ns op bop args typed ctx => do let v ← __kayo_body_lower_builtin ns op bop args typed ctx; pure (.ret_lower_builtin v)
  | .call_lower_call name args ctx => do let v ← __kayo_body_lower_call name args ctx; pure (.ret_lower_call v)
  | .call_lower_compare op a b ctx => do let v ← __kayo_body_lower_compare op a b ctx; pure (.ret_lower_compare v)
  | .call_lower_concat e a b ctx => do let v ← __kayo_body_lower_concat e a b ctx; pure (.ret_lower_concat v)
  | .call_lower_expr e ctx => do let v ← __kayo_body_lower_expr e ctx; pure (.ret_lower_expr v)
  | .call_lower_field_inits fs decls ctx base acc => do let v ← __kayo_body_lower_field_inits fs decls ctx base acc; pure (.ret_lower_field_inits v)
  | .call_lower_fold args ctx => do let v ← __kayo_body_lower_fold args ctx; pure (.ret_lower_fold v)
  | .call_lower_generic_call name args explicit ctx => do let v ← __kayo_body_lower_generic_call name args explicit ctx; pure (.ret_lower_generic_call v)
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
abbrev kayo_lower_builtinIn := kayo_lower_allIn
abbrev kayo_lower_builtinOut := kayo_lower_allOut
abbrev kayo_lower_builtin_step := kayo_lower_all_step
theorem kayo_lower_builtin_fuel_mono : FuelMono (runFuel kayo_lower_builtin_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_builtin_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (ns : String) (op : String) (bop : String) (args : (List KExpr)) (typed : (List KExpr)) (ctx : LowerCtx) :
    kayo_lower_builtin_step __r (.call_lower_builtin ns op bop args typed ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_builtin ns op bop args typed ctx; pure (.ret_lower_builtin v)) __r := rfl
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
theorem kayo_lower_field_inits_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) :
    kayo_lower_field_inits_step __r (.call_lower_field_inits fs decls ctx base acc) =
      KayoProg.run (do let v ← __kayo_body_lower_field_inits fs decls ctx base acc; pure (.ret_lower_field_inits v)) __r := rfl
abbrev kayo_lower_foldIn := kayo_lower_allIn
abbrev kayo_lower_foldOut := kayo_lower_allOut
abbrev kayo_lower_fold_step := kayo_lower_all_step
theorem kayo_lower_fold_fuel_mono : FuelMono (runFuel kayo_lower_fold_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_fold_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (args : (List KExpr)) (ctx : LowerCtx) :
    kayo_lower_fold_step __r (.call_lower_fold args ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_fold args ctx; pure (.ret_lower_fold v)) __r := rfl
abbrev kayo_lower_generic_callIn := kayo_lower_allIn
abbrev kayo_lower_generic_callOut := kayo_lower_allOut
abbrev kayo_lower_generic_call_step := kayo_lower_all_step
theorem kayo_lower_generic_call_fuel_mono : FuelMono (runFuel kayo_lower_generic_call_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_generic_call_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (name : String) (args : (List KExpr)) (explicit : (List KType)) (ctx : LowerCtx) :
    kayo_lower_generic_call_step __r (.call_lower_generic_call name args explicit ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_generic_call name args explicit ctx; pure (.ret_lower_generic_call v)) __r := rfl
abbrev kayo_lower_guardedIn := kayo_lower_allIn
abbrev kayo_lower_guardedOut := kayo_lower_allOut
abbrev kayo_lower_guarded_step := kayo_lower_all_step
theorem kayo_lower_guarded_fuel_mono : FuelMono (runFuel kayo_lower_guarded_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_guarded_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) :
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
theorem kayo_lower_where_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) :
    kayo_lower_where_step __r (.call_lower_where b body fall t ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_where b body fall t ctx; pure (.ret_lower_where v)) __r := rfl
abbrev kayo_lower_wrapIn := kayo_lower_allIn
abbrev kayo_lower_wrapOut := kayo_lower_allOut
abbrev kayo_lower_wrap_step := kayo_lower_all_step
theorem kayo_lower_wrap_fuel_mono : FuelMono (runFuel kayo_lower_wrap_step) := kayo_lower_all_fuel_mono
theorem kayo_lower_wrap_step_eq (__r : kayo_lower_allIn → Outcome kayo_lower_allOut) (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) :
    kayo_lower_wrap_step __r (.call_lower_wrap tag args inner ctx) =
      KayoProg.run (do let v ← __kayo_body_lower_wrap tag args inner ctx; pure (.ret_lower_wrap v)) __r := rfl
def __kayo_fn_lower_all_fuel (fuel : Nat) (xs : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String (List String)) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_all xs ctx) with
  | .ret_lower_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_all := @__kayo_fn_lower_all_fuel
def __kayo_fn_lower_all (xs : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String (List String)) := __kayo_fn_lower_all_fuel defaultFuel xs ctx
def __kayo_fn_lower_args_fuel (fuel : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : Outcome (Except String (List String)) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_args xs tys ctx) with
  | .ret_lower_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_args := @__kayo_fn_lower_args_fuel
def __kayo_fn_lower_args (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : Outcome (Except String (List String)) := __kayo_fn_lower_args_fuel defaultFuel xs tys ctx
def __kayo_fn_lower_arith_fuel (fuel : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_arith op a b ctx) with
  | .ret_lower_arith v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_arith := @__kayo_fn_lower_arith_fuel
def __kayo_fn_lower_arith (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_arith_fuel defaultFuel op a b ctx
def __kayo_fn_lower_arms_fuel (fuel : Nat) (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) : Outcome (Except String (List String)) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_arms arms sty ctx) with
  | .ret_lower_arms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_arms := @__kayo_fn_lower_arms_fuel
def __kayo_fn_lower_arms (arms : (List KMatchArm)) (sty : (Option KType)) (ctx : LowerCtx) : Outcome (Except String (List String)) := __kayo_fn_lower_arms_fuel defaultFuel arms sty ctx
def __kayo_fn_lower_block_fuel (fuel : Nat) (b : KBlock) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_block b ctx) with
  | .ret_lower_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_block := @__kayo_fn_lower_block_fuel
def __kayo_fn_lower_block (b : KBlock) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_block_fuel defaultFuel b ctx
def __kayo_fn_lower_builtin_fuel (fuel : Nat) (ns : String) (op : String) (bop : String) (args : (List KExpr)) (typed : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_builtin ns op bop args typed ctx) with
  | .ret_lower_builtin v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_builtin := @__kayo_fn_lower_builtin_fuel
def __kayo_fn_lower_builtin (ns : String) (op : String) (bop : String) (args : (List KExpr)) (typed : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_builtin_fuel defaultFuel ns op bop args typed ctx
def __kayo_fn_lower_call_fuel (fuel : Nat) (name : String) (args : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_call name args ctx) with
  | .ret_lower_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_call := @__kayo_fn_lower_call_fuel
def __kayo_fn_lower_call (name : String) (args : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_call_fuel defaultFuel name args ctx
def __kayo_fn_lower_compare_fuel (fuel : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_compare op a b ctx) with
  | .ret_lower_compare v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_compare := @__kayo_fn_lower_compare_fuel
def __kayo_fn_lower_compare (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_compare_fuel defaultFuel op a b ctx
def __kayo_fn_lower_concat_fuel (fuel : Nat) (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_concat e a b ctx) with
  | .ret_lower_concat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_concat := @__kayo_fn_lower_concat_fuel
def __kayo_fn_lower_concat (e : KExpr) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_concat_fuel defaultFuel e a b ctx
def __kayo_fn_lower_expr_fuel (fuel : Nat) (e : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_expr e ctx) with
  | .ret_lower_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_expr := @__kayo_fn_lower_expr_fuel
def __kayo_fn_lower_expr (e : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_expr_fuel defaultFuel e ctx
def __kayo_fn_lower_field_inits_fuel (fuel : Nat) (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) : Outcome (Except String (String × (List String))) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_field_inits fs decls ctx base acc) with
  | .ret_lower_field_inits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_field_inits := @__kayo_fn_lower_field_inits_fuel
def __kayo_fn_lower_field_inits (fs : (List KFieldInit)) (decls : (List KFieldDecl)) (ctx : LowerCtx) (base : String) (acc : (List String)) : Outcome (Except String (String × (List String))) := __kayo_fn_lower_field_inits_fuel defaultFuel fs decls ctx base acc
def __kayo_fn_lower_fold_fuel (fuel : Nat) (args : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_fold args ctx) with
  | .ret_lower_fold v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_fold := @__kayo_fn_lower_fold_fuel
def __kayo_fn_lower_fold (args : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_fold_fuel defaultFuel args ctx
def __kayo_fn_lower_generic_call_fuel (fuel : Nat) (name : String) (args : (List KExpr)) (explicit : (List KType)) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_generic_call name args explicit ctx) with
  | .ret_lower_generic_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_generic_call := @__kayo_fn_lower_generic_call_fuel
def __kayo_fn_lower_generic_call (name : String) (args : (List KExpr)) (explicit : (List KType)) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_generic_call_fuel defaultFuel name args explicit ctx
def __kayo_fn_lower_guarded_fuel (fuel : Nat) (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_guarded arms sref sty t ctx) with
  | .ret_lower_guarded v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_guarded := @__kayo_fn_lower_guarded_fuel
def __kayo_fn_lower_guarded (arms : (List KMatchArm)) (sref : String) (sty : (Option KType)) (t : String) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_guarded_fuel defaultFuel arms sref sty t ctx
def __kayo_fn_lower_if_fuel (fuel : Nat) (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_if e «cond» then_b else_opt ctx) with
  | .ret_lower_if v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_if := @__kayo_fn_lower_if_fuel
def __kayo_fn_lower_if (e : KExpr) («cond» : KExpr) (then_b : KBlock) (else_opt : (Option KExpr)) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_if_fuel defaultFuel e «cond» then_b else_opt ctx
def __kayo_fn_lower_index_fuel (fuel : Nat) (base : KExpr) (idx : Int) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_index base idx ctx) with
  | .ret_lower_index v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_index := @__kayo_fn_lower_index_fuel
def __kayo_fn_lower_index (base : KExpr) (idx : Int) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_index_fuel defaultFuel base idx ctx
def __kayo_fn_lower_inst_fuel (fuel : Nat) (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_inst ts target ctx) with
  | .ret_lower_inst v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_inst := @__kayo_fn_lower_inst_fuel
def __kayo_fn_lower_inst (ts : (List KType)) (target : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_inst_fuel defaultFuel ts target ctx
def __kayo_fn_lower_let_head_fuel (fuel : Nat) (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) : Outcome (Except String (String × (String × (String × LowerCtx)))) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_let_head p ann rhs ctx) with
  | .ret_lower_let_head v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_let_head := @__kayo_fn_lower_let_head_fuel
def __kayo_fn_lower_let_head (p : KPat) (ann : (Option KType)) (rhs : KExpr) (ctx : LowerCtx) : Outcome (Except String (String × (String × (String × LowerCtx)))) := __kayo_fn_lower_let_head_fuel defaultFuel p ann rhs ctx
def __kayo_fn_lower_list_fuel (fuel : Nat) (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_list e items ctx) with
  | .ret_lower_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_list := @__kayo_fn_lower_list_fuel
def __kayo_fn_lower_list (e : KExpr) (items : (List KListElem)) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_list_fuel defaultFuel e items ctx
def __kayo_fn_lower_list_spread_fuel (fuel : Nat) (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_list_spread items whole elem) with
  | .ret_lower_list_spread v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_list_spread := @__kayo_fn_lower_list_spread_fuel
def __kayo_fn_lower_list_spread (items : (List KListElem)) (whole : LowerCtx) (elem : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_list_spread_fuel defaultFuel items whole elem
def __kayo_fn_lower_logical_fuel (fuel : Nat) (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_logical op a b ctx) with
  | .ret_lower_logical v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_logical := @__kayo_fn_lower_logical_fuel
def __kayo_fn_lower_logical (op : String) (a : KExpr) (b : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_logical_fuel defaultFuel op a b ctx
def __kayo_fn_lower_match_fuel (fuel : Nat) (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_match e scrut arms ctx) with
  | .ret_lower_match v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_match := @__kayo_fn_lower_match_fuel
def __kayo_fn_lower_match (e : KExpr) (scrut : KExpr) (arms : (List KMatchArm)) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_match_fuel defaultFuel e scrut arms ctx
def __kayo_fn_lower_qual_call_fuel (fuel : Nat) (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_qual_call ns op args ctx) with
  | .ret_lower_qual_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_qual_call := @__kayo_fn_lower_qual_call_fuel
def __kayo_fn_lower_qual_call (ns : String) (op : String) (args : (List KExpr)) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_qual_call_fuel defaultFuel ns op args ctx
def __kayo_fn_lower_quant_fuel (fuel : Nat) (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_quant universal v xs body ctx) with
  | .ret_lower_quant v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_quant := @__kayo_fn_lower_quant_fuel
def __kayo_fn_lower_quant (universal : Bool) (v : String) (xs : String) (body : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_quant_fuel defaultFuel universal v xs body ctx
def __kayo_fn_lower_try_fuel (fuel : Nat) (inner : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_try inner ctx) with
  | .ret_lower_try v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_try := @__kayo_fn_lower_try_fuel
def __kayo_fn_lower_try (inner : KExpr) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_try_fuel defaultFuel inner ctx
def __kayo_fn_lower_tuple_expr_fuel (fuel : Nat) (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_tuple_expr xs tys ctx) with
  | .ret_lower_tuple_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_tuple_expr := @__kayo_fn_lower_tuple_expr_fuel
def __kayo_fn_lower_tuple_expr (xs : (List KExpr)) (tys : (List KType)) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_tuple_expr_fuel defaultFuel xs tys ctx
def __kayo_fn_lower_where_fuel (fuel : Nat) (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_where b body fall t ctx) with
  | .ret_lower_where v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_where := @__kayo_fn_lower_where_fuel
def __kayo_fn_lower_where (b : KBlock) (body : KExpr) (fall : String) (t : String) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_where_fuel defaultFuel b body fall t ctx
def __kayo_fn_lower_wrap_fuel (fuel : Nat) (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_all_step fuel (.call_lower_wrap tag args inner ctx) with
  | .ret_lower_wrap v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_wrap := @__kayo_fn_lower_wrap_fuel
def __kayo_fn_lower_wrap (tag : String) (args : (List KExpr)) (inner : KType) (ctx : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_wrap_fuel defaultFuel tag args inner ctx
end
@[expose] section
inductive kayo_lower_fn_paramsIn where
  | call_lower_fn_params (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String))
inductive kayo_lower_fn_paramsOut where
  | ret_lower_fn_params : ((List String) × LowerCtx) → kayo_lower_fn_paramsOut
abbrev __kayo_req_lower_fn_params {ε : Type} (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) : KayoBody kayo_lower_fn_paramsIn kayo_lower_fn_paramsOut ε ((List String) × LowerCtx) :=
  KayoBody.bind (KayoBody.request (.call_lower_fn_params ps ctx acc)) fun
    | .ret_lower_fn_params v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_fn_params (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) : KayoBody kayo_lower_fn_paramsIn kayo_lower_fn_paramsOut Empty ((List String) × LowerCtx) :=
  (match ps with | [] => (pure (acc, ctx)) | ((KParam.Param n ty) :: rest) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_bind_fresh ctx n (Option.some ty))); (let __k_p1_5 := (__k_lv_0).1; let __k_p2_6 := (__k_lv_0).2; (let id := __k_p1_5; (let c1 := __k_p2_6; (do let __k_arg_4 ← (do let __k_e_3 ← (do let __k_a_2 ← (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_sig_ty ty ((ctx).env).nat_bounds)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" (toString (id : Int))) " ") __k_b_1)); pure (KayoConcat.kConcat __k_a_2 ")")); pure (acc ++ [__k_e_3])); (__kayo_req_lower_fn_params rest c1 __k_arg_4)))))))
def kayo_lower_fn_params_body : kayo_lower_fn_paramsIn → KayoBody kayo_lower_fn_paramsIn kayo_lower_fn_paramsOut Empty kayo_lower_fn_paramsOut
  | .call_lower_fn_params ps ctx acc => do let v ← __kayo_body_lower_fn_params ps ctx acc; pure (.ret_lower_fn_params v)
def kayo_lower_fn_params_step (r : kayo_lower_fn_paramsIn → Outcome kayo_lower_fn_paramsOut) (s : kayo_lower_fn_paramsIn) := (kayo_lower_fn_params_body s).run r
theorem kayo_lower_fn_params_fuel_mono : FuelMono (runFuel kayo_lower_fn_params_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_fn_params_body)
def __kayo_fn_lower_fn_params_fuel (fuel : Nat) (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) : Outcome ((List String) × LowerCtx) := do
  match ← runFuel kayo_lower_fn_params_step fuel (.call_lower_fn_params ps ctx acc) with
  | .ret_lower_fn_params v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_fn_params := @__kayo_fn_lower_fn_params_fuel
def __kayo_fn_lower_fn_params (ps : (List KParam)) (ctx : LowerCtx) (acc : (List String)) : Outcome ((List String) × LowerCtx) := __kayo_fn_lower_fn_params_fuel defaultFuel ps ctx acc
end
def __kayo_fn_lower_type_params (g : KGenericParams) : KayoRes (Except String String) :=
  kayoFinishErr ((do let __k_lv_5 ← (do let __k_tr_0 ← (do let __k_fl_1 ← (pure (__kayo_fn_v2_generic_params g)); let __k_fi_2 ← (pure (Except.ok ([] : List String))); __k_fl_1.foldlM (fun prev p => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure prev); kayoUnwrapErr __k_tr_3); (let acc := __k_lv_4; (match p with | (KGenericParam.Type n) => (pure (Except.ok (acc ++ [n]))) | (KGenericParam.ConstNat n) => (pure (Except.ok (acc ++ [(__kayo_fn_const_param n (0 : Int))]))) | (KGenericParam.ConstNatGe n min) => (pure (Except.ok (acc ++ [(__kayo_fn_const_param n min)]))) | (KGenericParam.Bound _ _) | (KGenericParam.RefBound _ _ _) => (pure (Except.error "unsupported:bounded-generic-param")))))) __k_fi_2); kayoUnwrapErr __k_tr_0); (let ps := __k_lv_5; (pure (Except.ok (KayoConcat.kConcat (KayoConcat.kConcat "[" (__kayo_fn_join_space ps)) "]"))))) : KayoErr String (Except String String))
@[expose] section
inductive kayo_lower_fn_partsIn where
  | call_lower_fn_parts (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx)
inductive kayo_lower_fn_partsOut where
  | ret_lower_fn_parts : (Except String String) → kayo_lower_fn_partsOut
abbrev __kayo_req_lower_fn_parts {ε : Type} (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) : KayoBody kayo_lower_fn_partsIn kayo_lower_fn_partsOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base)) fun
    | .ret_lower_fn_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_fn_parts (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) : KayoBody kayo_lower_fn_partsIn kayo_lower_fn_partsOut Empty (Except String String) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_lower_type_params tps)); KayoBody.err __k_tr_0); (let tps_s := __k_lv_1; (do let __k_lv_4 ← (do let __k_arg_3 ← (do let __k_sf_2 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params tps) (base).env)); pure ({ base with env := __k_sf_2 } : LowerCtx)); KayoBody.lift (__kayo_fn_lower_fn_params ps __k_arg_3 ([] : List String))); (let __k_p1_27 := (__k_lv_4).1; let __k_p2_28 := (__k_lv_4).2; (let p_strs := __k_p1_27; (let c1 := __k_p2_28; (do let __k_lv_6 ← (match req_opt with | Option.none => (pure "_") | (Option.some re) => (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_lower_expr re (__kayo_fn_expecting_ty c1 KType.Bool))); KayoBody.err __k_tr_5)); (let req_s := __k_lv_6; (do let __k_lv_9 ← (do let __k_scrut_7 ← (KayoLift.kLift (__kayo_fn_find_decreases attrs)); (match __k_scrut_7 with | Option.none => (pure "_") | (Option.some de) => (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_lower_expr de (__kayo_fn_expecting c1 Option.none))); KayoBody.err __k_tr_8))); (let dec_s := __k_lv_9; (do let __k_lv_11 ← (do let __k_tr_10 ← (KayoBody.lift (__kayo_fn_lower_block body (__kayo_fn_expecting_ty c1 ret_ty))); KayoBody.err __k_tr_10); (let body_s := __k_lv_11; (do let __k_arg_26 ← (do let __k_a_25 ← (do let __k_a_24 ← (do let __k_a_23 ← (do let __k_a_22 ← (do let __k_a_21 ← (do let __k_a_20 ← (do let __k_a_18 ← (do let __k_a_17 ← (do let __k_a_16 ← (do let __k_a_15 ← (do let __k_a_14 ← (do let __k_a_13 ← (do let __k_b_12 ← (if is_partial then (pure "true") else (pure "false")); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "fn " name) " ") __k_b_12)); pure (KayoConcat.kConcat __k_a_13 " ")); pure (KayoConcat.kConcat __k_a_14 tps_s)); pure (KayoConcat.kConcat __k_a_15 " [")); pure (KayoConcat.kConcat __k_a_16 (__kayo_fn_join_space p_strs))); pure (KayoConcat.kConcat __k_a_17 "] ")); let __k_b_19 ← (KayoBody.lift (__kayo_fn_sig_ty ret_ty ((c1).env).nat_bounds)); pure (KayoConcat.kConcat __k_a_18 __k_b_19)); pure (KayoConcat.kConcat __k_a_20 " ")); pure (KayoConcat.kConcat __k_a_21 req_s)); pure (KayoConcat.kConcat __k_a_22 " ")); pure (KayoConcat.kConcat __k_a_23 dec_s)); pure (KayoConcat.kConcat __k_a_24 " ")); pure (KayoConcat.kConcat __k_a_25 body_s)); pure (Except.ok __k_arg_26)))))))))))))) : KayoBody kayo_lower_fn_partsIn kayo_lower_fn_partsOut String (Except String String)) Except.error
def kayo_lower_fn_parts_body : kayo_lower_fn_partsIn → KayoBody kayo_lower_fn_partsIn kayo_lower_fn_partsOut Empty kayo_lower_fn_partsOut
  | .call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base => do let v ← __kayo_body_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base; pure (.ret_lower_fn_parts v)
def kayo_lower_fn_parts_step (r : kayo_lower_fn_partsIn → Outcome kayo_lower_fn_partsOut) (s : kayo_lower_fn_partsIn) := (kayo_lower_fn_parts_body s).run r
theorem kayo_lower_fn_parts_fuel_mono : FuelMono (runFuel kayo_lower_fn_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_fn_parts_body)
def __kayo_fn_lower_fn_parts_fuel (fuel : Nat) (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_fn_parts_step fuel (.call_lower_fn_parts is_partial attrs name tps ps ret_ty req_opt body base) with
  | .ret_lower_fn_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_fn_parts := @__kayo_fn_lower_fn_parts_fuel
def __kayo_fn_lower_fn_parts (is_partial : Bool) (attrs : (List KAttr)) (name : String) (tps : KGenericParams) (ps : (List KParam)) (ret_ty : KType) (req_opt : (Option KExpr)) (body : KBlock) (base : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_fn_parts_fuel defaultFuel is_partial attrs name tps ps ret_ty req_opt body base
end
@[expose] section
inductive kayo_lower_fn_declIn where
  | call_lower_fn_decl (f : KFnDecl) (base : LowerCtx)
inductive kayo_lower_fn_declOut where
  | ret_lower_fn_decl : (Except String String) → kayo_lower_fn_declOut
abbrev __kayo_req_lower_fn_decl {ε : Type} (f : KFnDecl) (base : LowerCtx) : KayoBody kayo_lower_fn_declIn kayo_lower_fn_declOut ε (Except String String) :=
  KayoBody.bind (KayoBody.request (.call_lower_fn_decl f base)) fun
    | .ret_lower_fn_decl v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_fn_decl (f : KFnDecl) (base : LowerCtx) : KayoBody kayo_lower_fn_declIn kayo_lower_fn_declOut Empty (Except String String) :=
  (match f with | (KFnDecl.Fn a n t p r q b) | (KFnDecl.TransparentFn a n t p r q b) => (KayoBody.lift (__kayo_fn_lower_fn_parts false a n t p r q b base)) | (KFnDecl.PartialFn a n t p r q b) | (KFnDecl.TransparentPartialFn a n t p r q b) => (KayoBody.lift (__kayo_fn_lower_fn_parts true a n t p r q b base)))
def kayo_lower_fn_decl_body : kayo_lower_fn_declIn → KayoBody kayo_lower_fn_declIn kayo_lower_fn_declOut Empty kayo_lower_fn_declOut
  | .call_lower_fn_decl f base => do let v ← __kayo_body_lower_fn_decl f base; pure (.ret_lower_fn_decl v)
def kayo_lower_fn_decl_step (r : kayo_lower_fn_declIn → Outcome kayo_lower_fn_declOut) (s : kayo_lower_fn_declIn) := (kayo_lower_fn_decl_body s).run r
theorem kayo_lower_fn_decl_fuel_mono : FuelMono (runFuel kayo_lower_fn_decl_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_fn_decl_body)
def __kayo_fn_lower_fn_decl_fuel (fuel : Nat) (f : KFnDecl) (base : LowerCtx) : Outcome (Except String String) := do
  match ← runFuel kayo_lower_fn_decl_step fuel (.call_lower_fn_decl f base) with
  | .ret_lower_fn_decl v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_fn_decl := @__kayo_fn_lower_fn_decl_fuel
def __kayo_fn_lower_fn_decl (f : KFnDecl) (base : LowerCtx) : Outcome (Except String String) := __kayo_fn_lower_fn_decl_fuel defaultFuel f base
end
def __kayo_fn_lv2_abi_laws (its : (List KAbiItem)) : (List KLawDecl) :=
  Id.run ((do let __k_fl_0 ← (pure its); let __k_fi_1 ← (pure ([] : List KLawDecl)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_3 ← (match it with | (KAbiItem.Law l) => (pure (Option.some l)) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List KLawDecl))
@[expose] section
inductive kayo_variant_sigIn where
  | call_variant_sig (vd : KVariantDecl) (nats : (KayoMap String Int))
inductive kayo_variant_sigOut where
  | ret_variant_sig : String → kayo_variant_sigOut
abbrev __kayo_req_variant_sig {ε : Type} (vd : KVariantDecl) (nats : (KayoMap String Int)) : KayoBody kayo_variant_sigIn kayo_variant_sigOut ε String :=
  KayoBody.bind (KayoBody.request (.call_variant_sig vd nats)) fun
    | .ret_variant_sig v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_variant_sig (vd : KVariantDecl) (nats : (KayoMap String Int)) : KayoBody kayo_variant_sigIn kayo_variant_sigOut Empty String :=
  (match vd with | (KVariantDecl.Unit vn) | (KVariantDecl.TermUnit vn) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "(" vn) " unit)")) | (KVariantDecl.Tuple vn ts) | (KVariantDecl.TermTuple vn ts) => (do let __k_a_6 ← (do let __k_b_5 ← (do let __k_arg_4 ← (do let __k_fl_0 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_3 ← (KayoBody.lift (__kayo_fn_sig_ty t nats)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (__kayo_fn_spaced __k_arg_4)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" vn) " tuple") __k_b_5)); pure (KayoConcat.kConcat __k_a_6 ")")) | (KVariantDecl.Struct vn fs) | (KVariantDecl.TermStruct vn fs) => (do let __k_a_9 ← (do let __k_b_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_field_decl_sigs fs nats)); pure (__kayo_fn_spaced __k_arg_7)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(" vn) " record") __k_b_8)); pure (KayoConcat.kConcat __k_a_9 ")")))
def kayo_variant_sig_body : kayo_variant_sigIn → KayoBody kayo_variant_sigIn kayo_variant_sigOut Empty kayo_variant_sigOut
  | .call_variant_sig vd nats => do let v ← __kayo_body_variant_sig vd nats; pure (.ret_variant_sig v)
def kayo_variant_sig_step (r : kayo_variant_sigIn → Outcome kayo_variant_sigOut) (s : kayo_variant_sigIn) := (kayo_variant_sig_body s).run r
theorem kayo_variant_sig_fuel_mono : FuelMono (runFuel kayo_variant_sig_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_variant_sig_body)
def __kayo_fn_variant_sig_fuel (fuel : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) : Outcome String := do
  match ← runFuel kayo_variant_sig_step fuel (.call_variant_sig vd nats) with
  | .ret_variant_sig v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_variant_sig := @__kayo_fn_variant_sig_fuel
def __kayo_fn_variant_sig (vd : KVariantDecl) (nats : (KayoMap String Int)) : Outcome String := __kayo_fn_variant_sig_fuel defaultFuel vd nats
end
@[expose] section
inductive kayo_lower_itemsIn where
  | call_lower_items (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String))
inductive kayo_lower_itemsOut where
  | ret_lower_items : (Except String ((List String) × ((List String) × (List String)))) → kayo_lower_itemsOut
abbrev __kayo_req_lower_items {ε : Type} (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) : KayoBody kayo_lower_itemsIn kayo_lower_itemsOut ε (Except String ((List String) × ((List String) × (List String)))) :=
  KayoBody.bind (KayoBody.request (.call_lower_items items base datas c_decls f_decls)) fun
    | .ret_lower_items v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_items (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) : KayoBody kayo_lower_itemsIn kayo_lower_itemsOut Empty (Except String ((List String) × ((List String) × (List String)))) :=
  KayoBody.finish ((match items with | [] => (pure (Except.ok (datas, (c_decls, f_decls)))) | (raw :: rest) => (let __k_scrut_0 := (__kayo_fn_unwrap_pub raw); (match __k_scrut_0 with | (KTopItem.Import _ _) | (KTopItem.TokensGroup _ _) => ((__kayo_req_lower_items rest base datas c_decls f_decls)) | (KTopItem.Struct n tps fs) | (KTopItem.LinearStruct n tps fs) | (KTopItem.AffineStruct n tps fs) => (do let __k_lv_2 ← (do let __k_fb_1 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params tps) (base).env)); pure (__k_fb_1).nat_bounds); (let nats := __k_lv_2; (do let __k_lv_10 ← (do let __k_a_9 ← (do let __k_a_6 ← (do let __k_a_5 ← (do let __k_b_4 ← (do let __k_tr_3 ← (KayoLift.kLift (__kayo_fn_lower_type_params tps)); KayoBody.err __k_tr_3); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "struct " n) " ") __k_b_4)); pure (KayoConcat.kConcat __k_a_5 " [")); let __k_b_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_field_decl_sigs fs nats)); pure (__kayo_fn_join_space __k_arg_7)); pure (KayoConcat.kConcat __k_a_6 __k_b_8)); pure (KayoConcat.kConcat __k_a_9 "]")); (let decl := __k_lv_10; ((__kayo_req_lower_items rest base (datas ++ [decl]) c_decls f_decls)))))) | (KTopItem.Enum n tps vs) => (do let __k_lv_12 ← (do let __k_fb_11 ← (KayoLift.kLift (__kayo_fn_with_generics (__kayo_fn_v2_generic_params tps) (base).env)); pure (__k_fb_11).nat_bounds); (let nats := __k_lv_12; (do let __k_lv_24 ← (do let __k_a_23 ← (do let __k_a_16 ← (do let __k_a_15 ← (do let __k_b_14 ← (do let __k_tr_13 ← (KayoLift.kLift (__kayo_fn_lower_type_params tps)); KayoBody.err __k_tr_13); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "enum " n) " ") __k_b_14)); pure (KayoConcat.kConcat __k_a_15 " [")); let __k_b_22 ← (do let __k_arg_21 ← (do let __k_fl_17 ← (pure vs); let __k_fi_18 ← (pure ([] : List String)); __k_fl_17.foldlM (fun __fold_acc_0 __fold_el_1 => (let vd := __fold_el_1; (do let __k_e_20 ← (KayoBody.lift (__kayo_fn_variant_sig vd nats)); pure (__fold_acc_0 ++ [__k_e_20])))) __k_fi_18); pure (__kayo_fn_join_space __k_arg_21)); pure (KayoConcat.kConcat __k_a_16 __k_b_22)); pure (KayoConcat.kConcat __k_a_23 "]")); (let decl := __k_lv_24; ((__kayo_req_lower_items rest base (datas ++ [decl]) c_decls f_decls)))))) | (KTopItem.Const n ty val) => (do let __k_lv_26 ← (do let __k_tr_25 ← (KayoBody.lift (__kayo_fn_lower_expr val (__kayo_fn_expecting_ty base ty))); KayoBody.err __k_tr_25); (let lv := __k_lv_26; (do let __k_arg_31 ← (do let __k_e_30 ← (do let __k_a_29 ← (do let __k_a_28 ← (do let __k_b_27 ← (KayoBody.lift (__kayo_fn_sig_ty ty (KayoMap.empty : KayoMap String Int))); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "const " n) " ") __k_b_27)); pure (KayoConcat.kConcat __k_a_28 " ")); pure (KayoConcat.kConcat __k_a_29 lv)); pure (c_decls ++ [__k_e_30])); (__kayo_req_lower_items rest base datas __k_arg_31 f_decls)))) | (KTopItem.Fn fd) => (do let __k_lv_33 ← (do let __k_tr_32 ← (KayoBody.lift (__kayo_fn_lower_fn_decl fd base)); KayoBody.err __k_tr_32); (let decl := __k_lv_33; ((__kayo_req_lower_items rest base datas c_decls (f_decls ++ [decl]))))) | (KTopItem.TapesGroup _ _) => (pure (Except.error "unsupported:tapes")) | (KTopItem.Machine _) => (pure (Except.error "unsupported:machine")) | (KTopItem.Effect _ _) => (pure (Except.error "unsupported:hook")) | (KTopItem.Law _) => (pure (Except.error "unsupported:law")) | (KTopItem.Mapping _ _ _ _) => (pure (Except.error "unsupported:mapping")) | (KTopItem.Grammar _ _ _ _) => (pure (Except.error "unsupported:grammar")) | (KTopItem.Query _ _ _ _) => (pure (Except.error "unsupported:query")) | (KTopItem.ImportPkg _ _ _) => (pure (Except.error "unsupported:import_pkg")) | (KTopItem.UseLawGroup _ _) | (KTopItem.Relation _ _ _) | (KTopItem.Refinement _ _ _ _ _ _) => ((__kayo_req_lower_items rest base datas c_decls f_decls)) | (KTopItem.LawGroup _ _ ls) => (if ((UInt64.ofNat (ls).length) == (0 : UInt64)) then ((__kayo_req_lower_items rest base datas c_decls f_decls)) else (pure (Except.error "unsupported:law"))) | (KTopItem.Abi _ _ its) => (if ((UInt64.ofNat ((__kayo_fn_lv2_abi_laws its)).length) == (0 : UInt64)) then ((__kayo_req_lower_items rest base datas c_decls f_decls)) else (pure (Except.error "unsupported:law"))) | (KTopItem.Pub inner) => ((__kayo_req_lower_items (KayoConcat.kConcat [inner] rest) base datas c_decls f_decls))))) : KayoBody kayo_lower_itemsIn kayo_lower_itemsOut String (Except String ((List String) × ((List String) × (List String))))) Except.error
def kayo_lower_items_body : kayo_lower_itemsIn → KayoBody kayo_lower_itemsIn kayo_lower_itemsOut Empty kayo_lower_itemsOut
  | .call_lower_items items base datas c_decls f_decls => do let v ← __kayo_body_lower_items items base datas c_decls f_decls; pure (.ret_lower_items v)
def kayo_lower_items_step (r : kayo_lower_itemsIn → Outcome kayo_lower_itemsOut) (s : kayo_lower_itemsIn) := (kayo_lower_items_body s).run r
theorem kayo_lower_items_fuel_mono : FuelMono (runFuel kayo_lower_items_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_items_body)
def __kayo_fn_lower_items_fuel (fuel : Nat) (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) : Outcome (Except String ((List String) × ((List String) × (List String)))) := do
  match ← runFuel kayo_lower_items_step fuel (.call_lower_items items base datas c_decls f_decls) with
  | .ret_lower_items v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_items := @__kayo_fn_lower_items_fuel
def __kayo_fn_lower_items (items : (List KTopItem)) (base : LowerCtx) (datas : (List String)) (c_decls : (List String)) (f_decls : (List String)) : Outcome (Except String ((List String) × ((List String) × (List String)))) := __kayo_fn_lower_items_fuel defaultFuel items base datas c_decls f_decls
end
def __kayo_fn_no_hook_binds (binds : (Option KOptWith)) : KayoRes (Except String Unit) :=
  (match binds with | Option.none => (pure (Except.ok ())) | (Option.some (KOptWith.With bl)) => (if ((UInt64.ofNat (bl).length) == (0 : UInt64)) then (pure (Except.ok ())) else (pure (Except.error "unsupported:test-hook-binds"))))
@[expose] section
inductive kayo_lower_testsIn where
  | call_lower_tests (ts : (List KTestDecl)) (base : LowerCtx)
inductive kayo_lower_testsOut where
  | ret_lower_tests : (Except String (List String)) → kayo_lower_testsOut
abbrev __kayo_req_lower_tests {ε : Type} (ts : (List KTestDecl)) (base : LowerCtx) : KayoBody kayo_lower_testsIn kayo_lower_testsOut ε (Except String (List String)) :=
  KayoBody.bind (KayoBody.request (.call_lower_tests ts base)) fun
    | .ret_lower_tests v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lower_tests (ts : (List KTestDecl)) (base : LowerCtx) : KayoBody kayo_lower_testsIn kayo_lower_testsOut Empty (Except String (List String)) :=
  KayoBody.finish ((match ts with | [] => (pure (Except.ok ([] : List String))) | ((KTestDecl.Test name binds body) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_no_hook_binds binds)); KayoBody.err __k_tr_0); (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_lower_block body base)); KayoBody.err __k_tr_2); (let lb := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_lower_tests rest base)); KayoBody.err __k_tr_4); (let tail := __k_lv_5; (pure (Except.ok (KayoConcat.kConcat [(KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "test " name) " ") lb)] tail))))))))) : KayoBody kayo_lower_testsIn kayo_lower_testsOut String (Except String (List String))) Except.error
def kayo_lower_tests_body : kayo_lower_testsIn → KayoBody kayo_lower_testsIn kayo_lower_testsOut Empty kayo_lower_testsOut
  | .call_lower_tests ts base => do let v ← __kayo_body_lower_tests ts base; pure (.ret_lower_tests v)
def kayo_lower_tests_step (r : kayo_lower_testsIn → Outcome kayo_lower_testsOut) (s : kayo_lower_testsIn) := (kayo_lower_tests_body s).run r
theorem kayo_lower_tests_fuel_mono : FuelMono (runFuel kayo_lower_tests_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lower_tests_body)
def __kayo_fn_lower_tests_fuel (fuel : Nat) (ts : (List KTestDecl)) (base : LowerCtx) : Outcome (Except String (List String)) := do
  match ← runFuel kayo_lower_tests_step fuel (.call_lower_tests ts base) with
  | .ret_lower_tests v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lower_tests := @__kayo_fn_lower_tests_fuel
def __kayo_fn_lower_tests (ts : (List KTestDecl)) (base : LowerCtx) : Outcome (Except String (List String)) := __kayo_fn_lower_tests_fuel defaultFuel ts base
end
@[expose] def __kayo_fn_lower_program_to_core_dump (checked : KChecked) : Outcome (Except String String) :=
  (KayoBody.finish ((do let __k_lv_0 ← (pure (checked).prog); (match __k_lv_0 with | KProgram.Program __k_cv_13 __k_cv_14 => (let items := __k_cv_13; (let tests := __k_cv_14; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_collect_consts items (KayoSet.empty : KayoSet String) (KayoMap.empty : KayoMap String KType))); (let __k_p1_11 := (__k_lv_1).1; let __k_p2_12 := (__k_lv_1).2; (let consts := __k_p1_11; (let const_types := __k_p2_12; (let base := ({ vars := (KayoMap.empty : KayoMap String Int), types := const_types, next_id := (0 : Int), consts := consts, env := ({ (checked).env with local_types := (KayoMap.empty : KayoMap String KType) } : CheckEnv), expected := Option.none } : LowerCtx); (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_lower_items items base ([] : List String) ([] : List String) ([] : List String))); KayoBody.err __k_tr_3); (let __k_p1_7 := (__k_lv_4).1; let __k_p2_8 := (__k_lv_4).2; (let datas := __k_p1_7; (let __k_p1_9 := (__k_p2_8).1; let __k_p2_10 := (__k_p2_8).2; (let c_decls := __k_p1_9; (let f_decls := __k_p2_10; (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_lower_tests tests base)); KayoBody.err __k_tr_5); (let t_decls := __k_lv_6; (pure (Except.ok (__kayo_fn_join_space (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat ["core1"] datas) c_decls) f_decls) t_decls))))))))))))))))))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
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
  (match t with | (KType.NatLit n) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "(nat " (toString (n : Int))) ")")) | (KType.NatAdd a b) => (do let __k_a_4 ← (do let __k_a_2 ← (do let __k_a_1 ← (do let __k_b_0 ← ((__kayo_req_lv2_ty a)); pure (KayoConcat.kConcat "(+ " __k_b_0)); pure (KayoConcat.kConcat __k_a_1 " ")); let __k_b_3 ← ((__kayo_req_lv2_ty b)); pure (KayoConcat.kConcat __k_a_2 __k_b_3)); pure (KayoConcat.kConcat __k_a_4 ")")) | (KType.NatSub a b) => (do let __k_a_9 ← (do let __k_a_7 ← (do let __k_a_6 ← (do let __k_b_5 ← ((__kayo_req_lv2_ty a)); pure (KayoConcat.kConcat "(- " __k_b_5)); pure (KayoConcat.kConcat __k_a_6 " ")); let __k_b_8 ← ((__kayo_req_lv2_ty b)); pure (KayoConcat.kConcat __k_a_7 __k_b_8)); pure (KayoConcat.kConcat __k_a_9 ")")) | (KType.NatMul a b) => (do let __k_a_14 ← (do let __k_a_12 ← (do let __k_a_11 ← (do let __k_b_10 ← ((__kayo_req_lv2_ty a)); pure (KayoConcat.kConcat "(* " __k_b_10)); pure (KayoConcat.kConcat __k_a_11 " ")); let __k_b_13 ← ((__kayo_req_lv2_ty b)); pure (KayoConcat.kConcat __k_a_12 __k_b_13)); pure (KayoConcat.kConcat __k_a_14 ")")) | (KType.Generic n args) => (do let __k_a_24 ← (do let __k_b_23 ← (do let __k_arg_22 ← (do let __k_a_16 ← (do let __k_el_15 ← (if (__kayo_fn_is_container n) then (pure n) else (pure (KayoConcat.kConcat "Named " n))); pure [__k_el_15]); let __k_b_21 ← (do let __k_fl_17 ← (pure (__kayo_fn_type_list_vec args)); let __k_fi_18 ← (pure ([] : List String)); __k_fl_17.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_e_20 ← ((__kayo_req_lv2_ty a)); pure (__fold_acc_0 ++ [__k_e_20])))) __k_fi_18); pure (KayoConcat.kConcat __k_a_16 __k_b_21)); pure (__kayo_fn_join_space __k_arg_22)); pure (KayoConcat.kConcat "[" __k_b_23)); pure (KayoConcat.kConcat __k_a_24 "]")) | _ => (KayoBody.lift (__kayo_fn_sig_ty t (KayoMap.empty : KayoMap String Int))))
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
  ((do let __k_a_13 ← (do let __k_b_12 ← (do let __k_arg_11 ← (do let __k_fl_0 ← (pure (__kayo_fn_v2_generic_params g)); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_10 ← (match p with | (KGenericParam.Type n) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "(type " n) ")")) | (KGenericParam.Bound n b) => (do let __k_a_4 ← (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_lv2_ty b)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(type " n) " ") __k_b_3)); pure (KayoConcat.kConcat __k_a_4 ")")) | (KGenericParam.RefBound n i sp) => (do let __k_a_9 ← (do let __k_a_7 ← (do let __k_a_6 ← (do let __k_b_5 ← (KayoBody.lift (__kayo_fn_lv2_ty i)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(refines " n) " ") __k_b_5)); pure (KayoConcat.kConcat __k_a_6 " ")); let __k_b_8 ← (KayoBody.lift (__kayo_fn_lv2_ty sp)); pure (KayoConcat.kConcat __k_a_7 __k_b_8)); pure (KayoConcat.kConcat __k_a_9 ")")) | (KGenericParam.ConstNat n) => (pure (__kayo_fn_const_param n (0 : Int))) | (KGenericParam.ConstNatGe n min) => (pure (__kayo_fn_const_param n min))); pure (__fold_acc_0 ++ [__k_e_10])))) __k_fi_1); pure (__kayo_fn_join_space __k_arg_11)); pure (KayoConcat.kConcat "[" __k_b_12)); pure (KayoConcat.kConcat __k_a_13 "]")) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_lv2_has_flag (attrs : (List KAttr)) (flag : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found a => (match a with | (KAttr.Flag f) => (if found then pure true else (pure (f == flag))) | _ => (pure found))) __k_fi_1) : Id Bool)
def __kayo_fn_lv2_names (xs : (List String)) : String :=
  Id.run ((pure (KayoConcat.kConcat (KayoConcat.kConcat "[" (__kayo_fn_join_space xs)) "]")) : Id String)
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
def __kayo_fn_lv2_refine_fields (fs : (List KRefineField)) : KayoRes (String × ((List String) × (List String))) :=
  (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ("_", (([] : List String), ([] : List String)))); __k_fl_0.foldlM (fun acc f => (do let __k_lv_2 ← (pure acc); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let map := __k_p1_3; (let __k_p1_5 := (__k_p2_4).1; let __k_p2_6 := (__k_p2_4).2; (let observes := __k_p1_5; (let undefs := __k_p2_6; (match f with | (KRefineField.Map (KExpr.Var r)) => (pure (r, (observes, undefs))) | (KRefineField.Map _) => (pure ("?", (observes, undefs))) | (KRefineField.Observes ids) => (pure (map, ((observes ++ (__kayo_fn_id_list_vec ids)), undefs))) | (KRefineField.AllowUndef ids) => (pure (map, (observes, (undefs ++ (__kayo_fn_id_list_vec ids))))))))))))) __k_fi_1)
def __kayo_fn_lower_v2_item (item : KTopItem) : Outcome (List String) :=
  ((let __k_scrut_0 := (__kayo_fn_unwrap_pub item); (match __k_scrut_0 with | (KTopItem.Abi n g its) => (do let __k_lv_11 ← (do let __k_fl_1 ← (pure its); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let it := __fold_el_1; (do let __k_scrut_10 ← (match it with | (KAbiItem.FnSig f ps rt) => (do let __k_arg_9 ← (do let __k_a_8 ← (do let __k_a_6 ← (do let __k_a_5 ← (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_lv2_params ps)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(fn " f) " ") __k_b_4)); pure (KayoConcat.kConcat __k_a_5 " ")); let __k_b_7 ← (KayoBody.lift (__kayo_fn_lv2_ty rt)); pure (KayoConcat.kConcat __k_a_6 __k_b_7)); pure (KayoConcat.kConcat __k_a_8 ")")); pure (Option.some __k_arg_9)) | _ => (pure Option.none)); (match __k_scrut_10 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_2); (let fns := __k_lv_11; (do let __k_lv_22 ← (do let __k_fl_12 ← (pure its); let __k_fi_13 ← (pure ([] : List String)); __k_fl_12.foldlM (fun __fold_acc_3 __fold_el_4 => (let it := __fold_el_4; (do let __k_scrut_21 ← (match it with | (KAbiItem.RuleSig r ps rt) => (do let __k_arg_20 ← (do let __k_a_19 ← (do let __k_a_17 ← (do let __k_a_16 ← (do let __k_b_15 ← (KayoBody.lift (__kayo_fn_lv2_params ps)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "(rule " r) " ") __k_b_15)); pure (KayoConcat.kConcat __k_a_16 " ")); let __k_b_18 ← (KayoBody.lift (__kayo_fn_lv2_opt_ty rt)); pure (KayoConcat.kConcat __k_a_17 __k_b_18)); pure (KayoConcat.kConcat __k_a_19 ")")); pure (Option.some __k_arg_20)) | _ => (pure Option.none)); (match __k_scrut_21 with | (Option.some __fm_val_5) => (pure (__fold_acc_3 ++ [__fm_val_5])) | Option.none => (pure __fold_acc_3))))) __k_fi_13); (let rules := __k_lv_22; (do let __k_el_36 ← (do let __k_a_35 ← (do let __k_a_29 ← (do let __k_a_28 ← (do let __k_a_27 ← (do let __k_a_26 ← (do let __k_a_25 ← (do let __k_a_24 ← (do let __k_b_23 ← (KayoBody.lift (__kayo_fn_lv2_generic_params g)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "abi " n) " ") __k_b_23)); pure (KayoConcat.kConcat __k_a_24 " [")); pure (KayoConcat.kConcat __k_a_25 (__kayo_fn_join_space fns))); pure (KayoConcat.kConcat __k_a_26 "] [")); pure (KayoConcat.kConcat __k_a_27 (__kayo_fn_join_space rules))); pure (KayoConcat.kConcat __k_a_28 "] [")); let __k_b_34 ← (do let __k_arg_33 ← (do let __k_fl_30 ← (pure (__kayo_fn_lv2_abi_laws its)); let __k_fi_31 ← (pure ([] : List String)); __k_fl_30.foldlM (fun __fold_acc_6 __fold_el_7 => (let l := __fold_el_7; (pure (__fold_acc_6 ++ [(__kayo_fn_lv2_law l)])))) __k_fi_31); pure (__kayo_fn_join_space __k_arg_33)); pure (KayoConcat.kConcat __k_a_29 __k_b_34)); pure (KayoConcat.kConcat __k_a_35 "]")); pure [__k_el_36]))))) | (KTopItem.LawGroup n v ls) => (do let __k_el_43 ← (do let __k_a_42 ← (do let __k_b_41 ← (do let __k_arg_40 ← (do let __k_fl_37 ← (pure ls); let __k_fi_38 ← (pure ([] : List String)); __k_fl_37.foldlM (fun __fold_acc_8 __fold_el_9 => (let l := __fold_el_9; (pure (__fold_acc_8 ++ [(__kayo_fn_lv2_law l)])))) __k_fi_38); pure (__kayo_fn_join_space __k_arg_40)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "law_group " n) " ") v) " [") __k_b_41)); pure (KayoConcat.kConcat __k_a_42 "]")); pure [__k_el_43]) | (KTopItem.UseLawGroup path v) => (do let __k_lv_44 ← (pure (__kayo_fn_lv2_module_path path)); (let __k_p1_51 := (__k_lv_44).1; let __k_p2_52 := (__k_lv_44).2; (let module := __k_p1_51; (let n := __k_p2_52; (do let __k_el_50 ← (do let __k_a_49 ← (do let __k_a_48 ← (do let __k_a_47 ← (do let __k_a_46 ← (do let __k_b_45 ← (if (module == "") then (pure "_") else (pure module)); pure (KayoConcat.kConcat "use_law_group " __k_b_45)); pure (KayoConcat.kConcat __k_a_46 " ")); pure (KayoConcat.kConcat __k_a_47 n)); pure (KayoConcat.kConcat __k_a_48 " ")); pure (KayoConcat.kConcat __k_a_49 v)); pure [__k_el_50]))))) | (KTopItem.Relation attrs n ps) => (do let __k_el_57 ← (do let __k_a_55 ← (do let __k_a_54 ← (do let __k_b_53 ← (if (__kayo_fn_lv2_has_flag attrs "proof_only") then (pure "true") else (pure "false")); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "relation " n) " ") __k_b_53)); pure (KayoConcat.kConcat __k_a_54 " ")); let __k_b_56 ← (KayoBody.lift (__kayo_fn_lv2_params ps)); pure (KayoConcat.kConcat __k_a_55 __k_b_56)); pure [__k_el_57]) | (KTopItem.Refinement n g imp spec fs u) => (do let __k_lv_58 ← (KayoLift.kLift (__kayo_fn_lv2_refine_fields fs)); (let __k_p1_75 := (__k_lv_58).1; let __k_p2_76 := (__k_lv_58).2; (let map := __k_p1_75; (let __k_p1_77 := (__k_p2_76).1; let __k_p2_78 := (__k_p2_76).2; (let observes := __k_p1_77; (let undefs := __k_p2_78; (do let __k_el_74 ← (do let __k_a_73 ← (do let __k_a_72 ← (do let __k_a_71 ← (do let __k_a_70 ← (do let __k_a_69 ← (do let __k_a_68 ← (do let __k_a_67 ← (do let __k_a_66 ← (do let __k_a_64 ← (do let __k_a_63 ← (do let __k_a_61 ← (do let __k_a_60 ← (do let __k_b_59 ← (KayoBody.lift (__kayo_fn_lv2_generic_params g)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "refinement " n) " ") __k_b_59)); pure (KayoConcat.kConcat __k_a_60 " ")); let __k_b_62 ← (KayoBody.lift (__kayo_fn_lv2_ty imp)); pure (KayoConcat.kConcat __k_a_61 __k_b_62)); pure (KayoConcat.kConcat __k_a_63 " ")); let __k_b_65 ← (KayoBody.lift (__kayo_fn_lv2_ty spec)); pure (KayoConcat.kConcat __k_a_64 __k_b_65)); pure (KayoConcat.kConcat __k_a_66 " ")); pure (KayoConcat.kConcat __k_a_67 map)); pure (KayoConcat.kConcat __k_a_68 " ")); pure (KayoConcat.kConcat __k_a_69 (__kayo_fn_lv2_names observes))); pure (KayoConcat.kConcat __k_a_70 " ")); pure (KayoConcat.kConcat __k_a_71 (__kayo_fn_lv2_names undefs))); pure (KayoConcat.kConcat __k_a_72 " ")); pure (KayoConcat.kConcat __k_a_73 (__kayo_fn_lv2_using u))); pure [__k_el_74]))))))) | (KTopItem.Fn (KFnDecl.TransparentFn _ n _ _ _ _ _)) | (KTopItem.Fn (KFnDecl.TransparentPartialFn _ n _ _ _ _ _)) => (pure [(KayoConcat.kConcat "transparent " n)]) | (KTopItem.Law (KLawDecl.LawUsing n b u)) => (pure [(__kayo_fn_lv2_law (KLawDecl.LawUsing n b u))]) | (KTopItem.Law (KLawDecl.Premise n b u)) => (pure [(__kayo_fn_lv2_law (KLawDecl.Premise n b u))]) | (KTopItem.Machine (KMachineDecl.Typed _ n sig _ _ _)) => (do let __k_lv_79 ← (match sig with | (KMachineSig.Generic ps) => (pure ((KGenericParams.Some ps), Option.none)) | (KMachineSig.GenericAbi ps a) => (pure ((KGenericParams.Some ps), (Option.some a))) | (KMachineSig.Abi a) => (pure (KGenericParams.None, (Option.some a)))); (let __k_p1_85 := (__k_lv_79).1; let __k_p2_86 := (__k_lv_79).2; (let g := __k_p1_85; (let abi := __k_p2_86; (do let __k_el_84 ← (do let __k_a_82 ← (do let __k_a_81 ← (do let __k_b_80 ← (KayoBody.lift (__kayo_fn_lv2_generic_params g)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "machine_header " n) " ") __k_b_80)); pure (KayoConcat.kConcat __k_a_81 " ")); let __k_b_83 ← (KayoBody.lift (__kayo_fn_lv2_opt_ty abi)); pure (KayoConcat.kConcat __k_a_82 __k_b_83)); pure [__k_el_84]))))) | _ => (pure ([] : List String)))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_lower_program_to_v2_dump (checked : KChecked) : Outcome (Except String String) :=
  ((do let __k_lv_0 ← (pure (checked).prog); (match __k_lv_0 with | KProgram.Program __k_cv_7 __k_cv_8 => (let items := __k_cv_7; (do let __k_arg_6 ← (do let __k_arg_5 ← (do let __k_b_4 ← (do let __k_fl_1 ← (pure items); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun acc item => (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_lower_v2_item item)); pure (acc ++ __k_b_3))) __k_fi_2); pure (KayoConcat.kConcat ["core1-v2"] __k_b_4)); pure (__kayo_fn_join_space __k_arg_5)); pure (Except.ok __k_arg_6))))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_lower_kayo_to_v2_dump (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((let __k_scrut_0 := (__kayo_fn_KayoLang_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some prog) => (do let __k_arg_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_check_program_typed prog)); KayoBody.err __k_tr_1); KayoBody.lift (__kayo_fn_lower_program_to_v2_dump __k_arg_2)))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)

end KayoSpec
