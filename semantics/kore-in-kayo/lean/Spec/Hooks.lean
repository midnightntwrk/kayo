module
public import Spec.HooksCmp
public import Spec.HooksCanon
public import Spec.BuiltinsMint
public import Spec.BuiltinsWorld

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_absorbed (th : Theory) (key : String) (args : (List KorePattern)) : Outcome (Option HVal) :=
  ((match args with | (a :: [b]) => (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_int_arg th a)); (let x := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_int_arg th b)); (let y := __k_lv_1; (do let __k_lv_2 ← (if (x == (Option.some (0 : Int))) then pure true else (pure (y == (Option.some (0 : Int))))); (let zero := __k_lv_2; (do let __k_if_4 ← (do let __k_sc_3 ← (if (key == "INT.mul") then pure true else (pure (key == "INT.and"))); if __k_sc_3 then (pure zero) else pure false); if __k_if_4 then (pure (Option.some (HVal.I (0 : Int)))) else (do let __k_if_10 ← (if (key == "INT.or") then (do let __k_sc_7 ← (do let __k_cmp_6 ← (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (Option.some __k_arg_5)); pure (x == __k_cmp_6)); if __k_sc_7 then pure true else (do let __k_cmp_9 ← (do let __k_arg_8 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (Option.some __k_arg_8)); pure (y == __k_cmp_9))) else pure false); if __k_if_10 then (do let __k_arg_12 ← (do let __k_ca_11 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (HVal.I __k_ca_11)); pure (Option.some __k_arg_12)) else (do let __k_if_16 ← (do let __k_sc_13 ← (if (key == "INT.emod") then pure true else (pure (key == "INT.tmod"))); if __k_sc_13 then (if (y == (Option.some (1 : Int))) then pure true else (do let __k_cmp_15 ← (do let __k_arg_14 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (Option.some __k_arg_14)); pure (y == __k_cmp_15))) else pure false); if __k_if_16 then (pure (Option.some (HVal.I (0 : Int)))) else (do let __k_if_17 ← (if (key == "INT.pow") then (pure (y == (Option.some (0 : Int)))) else pure false); if __k_if_17 then (pure (Option.some (HVal.I (1 : Int)))) else (do let __k_if_18 ← (if (a == b) then (if (key == "INT.sub") then pure true else (pure (key == "INT.xor"))) else pure false); if __k_if_18 then (pure (Option.some (HVal.I (0 : Int)))) else (do let __k_if_21 ← (if (a == b) then (do let __k_sc_20 ← (do let __k_sc_19 ← (if (key == "INT.eq") then pure true else (pure (key == "INT.le"))); if __k_sc_19 then pure true else (pure (key == "INT.ge"))); if __k_sc_20 then pure true else (pure (key == "KEQUAL.eq"))) else pure false); if __k_if_21 then (pure (Option.some (HVal.B true))) else (do let __k_if_24 ← (if (a == b) then (do let __k_sc_23 ← (do let __k_sc_22 ← (if (key == "INT.ne") then pure true else (pure (key == "INT.lt"))); if __k_sc_22 then pure true else (pure (key == "INT.gt"))); if __k_sc_23 then pure true else (pure (key == "KEQUAL.ne"))) else pure false); if __k_if_24 then (pure (Option.some (HVal.B false))) else (pure Option.none)))))))))))))) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option HVal)).run (fun _ => .timeout)
def __kayo_fn_asks_reading (o : HookOut) : Bool :=
  Id.run ((match o with | (HookOut.Stop (KoreEnd.Unsupported t)) => (pure (kayoStrStartsWith t "reading:")) | _ => (pure false)) : Id Bool)
def __kayo_fn_bool_arg (th : Theory) (p : KorePattern) : KayoRes (Option Bool) :=
  (match p with | (KorePattern.Dv (KoreSort.App n []) raw) => (if ((KayoMap.get (th).sort_hooks n) == (Option.some "BOOL.Bool")) then (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); pure (__kayo_fn_bool_literal __k_arg_0)) else (pure Option.none)) | _ => (pure Option.none))
def __kayo_fn_ite (th : Theory) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome HookOut :=
  ((let __k_scrut_0 := ((KayoMap.get (th).syms f), args); (match __k_scrut_0 with | ((Option.some (SymInfo.Sym ps (c :: (x :: [y])) r)), (k :: (a :: [b]))) => (do let __k_lv_10 ← (do let __k_sc_7 ← (do let __k_sc_4 ← (do let __k_cmp_3 ← (do let __k_k_2 ← (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss c)); (match __k_scrut_1 with | (KoreSort.App n []) => (pure n) | _ => (pure ""))); pure (KayoMap.get (th).sort_hooks __k_k_2)); pure (__k_cmp_3 == (Option.some "BOOL.Bool"))); if __k_sc_4 then (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss x)); let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss r)); pure (__k_cmp_5 == __k_cmp_6)) else pure false); if __k_sc_7 then (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss y)); let __k_cmp_9 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss r)); pure (__k_cmp_8 == __k_cmp_9)) else pure false); (let ok := __k_lv_10; (if (!ok) then (pure (HookOut.Stop (KoreEnd.Unsupported "hook"))) else (do let __k_scrut_11 ← (KayoLift.kLift (__kayo_fn_bool_arg th k)); (match __k_scrut_11 with | (Option.some t) => (if t then (pure (HookOut.Value a)) else (pure (HookOut.Value b))) | Option.none => (pure HookOut.Unknown)))))) | _ => (pure HookOut.Unknown))) : KayoBody Unit Unit Empty HookOut).run (fun _ => .timeout)
def __kayo_fn_no_literal_value (th : Theory) (key : String) (args : (List KorePattern)) : Outcome Bool :=
  ((do let __k_lv_0 ← (match args with | ((KorePattern.Dv _ raw) :: _) => (pure (raw == "\"\"")) | _ => (pure false)); (let first := __k_lv_0; (do let __k_lv_1 ← (match args with | (_ :: (b :: _)) => (KayoBody.lift (__kayo_fn_int_arg th b)) | _ => (pure Option.none)); (let second := __k_lv_1; (do let __k_sc_2 ← (if first then (if (key == "STRING.string2base") then pure true else (pure (key == "BYTES.get"))) else pure false); if __k_sc_2 then pure true else (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (if (key == "INT.tdiv") then pure true else (pure (key == "INT.tmod"))); if __k_sc_3 then pure true else (pure (key == "INT.ediv"))); if __k_sc_4 then pure true else (pure (key == "INT.emod"))); if __k_sc_5 then (pure (second == (Option.some (0 : Int)))) else pure false)))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_result_sort (th : Theory) (f : String) (ss : (List KoreSort)) : Outcome (Option KoreSort) :=
  ((let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym ps _ r)) => (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss r)); pure (Option.some __k_arg_1)) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
def __kayo_fn_undecided_out (o : HookOut) : Bool :=
  (match o with | (HookOut.Unknown ) => true | (HookOut.Stop (KoreEnd.Unsupported _)) => true | _ => false)
@[expose] section
inductive kayo_choice_argIn where
  | call_choice_arg (th : Theory) (x : KorePattern) (y : KorePattern)
  | call_choice_args (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool)
  | call_choices_equal (th : Theory) (a : KorePattern) (b : KorePattern)
inductive kayo_choice_argOut where
  | ret_choice_arg : (Option Bool) → kayo_choice_argOut
  | ret_choice_args : (Option Bool) → kayo_choice_argOut
  | ret_choices_equal : (Option Bool) → kayo_choice_argOut
abbrev __kayo_req_choice_arg {ε : Type} (th : Theory) (x : KorePattern) (y : KorePattern) : KayoBody kayo_choice_argIn kayo_choice_argOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_choice_arg th x y)) fun
    | .ret_choice_arg v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_choice_args {ε : Type} (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) : KayoBody kayo_choice_argIn kayo_choice_argOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_choice_args th xs ys sure)) fun
    | .ret_choice_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_choices_equal {ε : Type} (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_choice_argIn kayo_choice_argOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_choices_equal th a b)) fun
    | .ret_choices_equal v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_choice_arg (th : Theory) (x : KorePattern) (y : KorePattern) : KayoBody kayo_choice_argIn kayo_choice_argOut Empty (Option Bool) :=
  (do let __k_if_0 ← (if (x == y) then (KayoBody.lift (__kayo_fn_surely_valued th x)) else pure false); if __k_if_0 then (pure (Option.some true)) else ((__kayo_req_choices_equal th x y)))
def __kayo_body_choice_args (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) : KayoBody kayo_choice_argIn kayo_choice_argOut Empty (Option Bool) :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ((x :: xr), (y :: yr)) => (do let __k_scrut_1 ← ((__kayo_req_choice_arg th x y)); (match __k_scrut_1 with | (Option.some true) => ((__kayo_req_choice_args th xr yr sure)) | (Option.some false) => (pure (Option.some false)) | Option.none => ((__kayo_req_choice_args th xr yr false)))) | _ => (if sure then (pure (Option.some true)) else (pure Option.none))))
def __kayo_body_choices_equal (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_choice_argIn kayo_choice_argOut Empty (Option Bool) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_choice_equal th a b)); (match __k_scrut_0 with | (Option.some same) => (pure (Option.some same)) | Option.none => (let __k_scrut_1 := (a, b); (match __k_scrut_1 with | ((KorePattern.App (KoreApp.App f fs xs)), (KorePattern.App (KoreApp.App g gs ys))) => (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_2 then (pure ((UInt64.ofNat (xs).length) == (UInt64.ofNat (ys).length))) else pure false); if __k_sc_3 then (KayoBody.lift (__kayo_fn_one_way_head th f fs)) else pure false); if __k_if_4 then ((__kayo_req_choice_args th xs ys true)) else (pure Option.none)) | _ => (pure Option.none)))))
def kayo_choice_arg_body : kayo_choice_argIn → KayoBody kayo_choice_argIn kayo_choice_argOut Empty kayo_choice_argOut
  | .call_choice_arg th x y => do let v ← __kayo_body_choice_arg th x y; pure (.ret_choice_arg v)
  | .call_choice_args th xs ys sure => do let v ← __kayo_body_choice_args th xs ys sure; pure (.ret_choice_args v)
  | .call_choices_equal th a b => do let v ← __kayo_body_choices_equal th a b; pure (.ret_choices_equal v)
def kayo_choice_arg_step (r : kayo_choice_argIn → Outcome kayo_choice_argOut) (s : kayo_choice_argIn) := (kayo_choice_arg_body s).run r
theorem kayo_choice_arg_fuel_mono : FuelMono (runFuel kayo_choice_arg_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_choice_arg_body)
theorem kayo_choice_arg_step_eq (__r : kayo_choice_argIn → Outcome kayo_choice_argOut) (th : Theory) (x : KorePattern) (y : KorePattern) :
    kayo_choice_arg_step __r (.call_choice_arg th x y) =
      KayoProg.run (do let v ← __kayo_body_choice_arg th x y; pure (.ret_choice_arg v)) __r := rfl
abbrev kayo_choice_argsIn := kayo_choice_argIn
abbrev kayo_choice_argsOut := kayo_choice_argOut
abbrev kayo_choice_args_step := kayo_choice_arg_step
theorem kayo_choice_args_fuel_mono : FuelMono (runFuel kayo_choice_args_step) := kayo_choice_arg_fuel_mono
theorem kayo_choice_args_step_eq (__r : kayo_choice_argIn → Outcome kayo_choice_argOut) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    kayo_choice_args_step __r (.call_choice_args th xs ys sure) =
      KayoProg.run (do let v ← __kayo_body_choice_args th xs ys sure; pure (.ret_choice_args v)) __r := rfl
abbrev kayo_choices_equalIn := kayo_choice_argIn
abbrev kayo_choices_equalOut := kayo_choice_argOut
abbrev kayo_choices_equal_step := kayo_choice_arg_step
theorem kayo_choices_equal_fuel_mono : FuelMono (runFuel kayo_choices_equal_step) := kayo_choice_arg_fuel_mono
theorem kayo_choices_equal_step_eq (__r : kayo_choice_argIn → Outcome kayo_choice_argOut) (th : Theory) (a : KorePattern) (b : KorePattern) :
    kayo_choices_equal_step __r (.call_choices_equal th a b) =
      KayoProg.run (do let v ← __kayo_body_choices_equal th a b; pure (.ret_choices_equal v)) __r := rfl
def __kayo_fn_choice_arg_fuel (fuel : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) : Outcome (Option Bool) := do
  match ← runFuel kayo_choice_arg_step fuel (.call_choice_arg th x y) with
  | .ret_choice_arg v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_choice_arg := @__kayo_fn_choice_arg_fuel
def __kayo_fn_choice_arg (th : Theory) (x : KorePattern) (y : KorePattern) : Outcome (Option Bool) := __kayo_fn_choice_arg_fuel defaultFuel th x y
def __kayo_fn_choice_args_fuel (fuel : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) : Outcome (Option Bool) := do
  match ← runFuel kayo_choice_arg_step fuel (.call_choice_args th xs ys sure) with
  | .ret_choice_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_choice_args := @__kayo_fn_choice_args_fuel
def __kayo_fn_choice_args (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) : Outcome (Option Bool) := __kayo_fn_choice_args_fuel defaultFuel th xs ys sure
def __kayo_fn_choices_equal_fuel (fuel : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome (Option Bool) := do
  match ← runFuel kayo_choice_arg_step fuel (.call_choices_equal th a b) with
  | .ret_choices_equal v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_choices_equal := @__kayo_fn_choices_equal_fuel
def __kayo_fn_choices_equal (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome (Option Bool) := __kayo_fn_choices_equal_fuel defaultFuel th a b
end
def __kayo_fn_at_least (th : Theory) (p : KorePattern) (low : Int) : Outcome Bool :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_int_arg th p)); (match __k_scrut_0 with | (Option.some n) => (pure (decide (n >= low))) | Option.none => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_dv_sort (p : KorePattern) : (Option KoreSort) :=
  (match p with | (KorePattern.Dv s _) => (Option.some s) | _ => Option.none)
def __kayo_fn_float_answer (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome HookOut :=
  ((do let __k_lv_7 ← (let __k_scrut_0 := (key, args); (match __k_scrut_0 with | ("FLOAT.rat2float", ((KorePattern.App (KoreApp.App g _ (m :: [n]))) :: (b :: (p :: [e])))) => (do let __k_if_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (args == [b, b, p, e]) then (pure ((KayoMap.get (th).hooks g) == (Option.some "INT.shl"))) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_at_least th m (1 : Int))) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_at_least th n (0 : Int))) else pure false); if __k_if_3 then (let __k_scrut_4 := (__kayo_fn_dv_sort m); (match __k_scrut_4 with | (Option.some s) => (do let __k_el_5 ← (KayoLift.kLift (__kayo_fn_encode s (HVal.I (1 : Int)))); let __k_el_6 ← (KayoLift.kLift (__kayo_fn_encode s (HVal.I (1 : Int)))); pure [__k_el_5, __k_el_6, p, e]) | Option.none => (pure args))) else (pure args)) | _ => (pure args))); (let plain := __k_lv_7; (let __k_scrut_8 := (key, args); (match __k_scrut_8 with | ("STRING.string2float", [(KorePattern.App (KoreApp.App g _ [(KorePattern.Dv s raw)]))]) => (do let __k_if_12 ← (do let __k_sc_10 ← (if ((KayoMap.get (th).hooks g) == (Option.some "STRING.float2string")) then (do let __k_cmp_9 ← (KayoBody.lift (__kayo_fn_result_sort th f ss)); pure (__k_cmp_9 == (Option.some s))) else pure false); if __k_sc_10 then (do let __k_nb_11 ← (KayoBody.lift (__kayo_fn_held th (KorePattern.Dv s raw))); pure (!__k_nb_11)) else pure false); if __k_if_12 then (do let __k_ca_13 ← (KayoBody.lift (__kayo_fn_respell_floats th (KorePattern.Dv s raw))); pure (HookOut.Value __k_ca_13)) else (pure HookOut.Unknown)) | _ => (do let __k_scrut_14 ← (KayoBody.lift (__kayo_fn_float_hook th key f ss plain)); (match __k_scrut_14 with | (FloatOut.Val v) => (pure (HookOut.Value v)) | (FloatOut.NoVal ) => (pure HookOut.Undefined) | (FloatOut.Unknown ) => (pure HookOut.Unknown) | (FloatOut.Halt e) => (pure (HookOut.Stop e)))))))) : KayoBody Unit Unit Empty HookOut).run (fun _ => .timeout)
def __kayo_fn_float_dvs_equal (th : Theory) (x : String) (y : String) : Outcome (Option Bool) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_literals_agree th x y)); (match __k_scrut_0 with | (Option.some b) => (pure (Option.some b)) | Option.none => (KayoBody.lift (__kayo_fn_nan_items_same x y)))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
@[expose] section
inductive kayo_holds_formatIn where
  | call_holds_format (th : Theory) (p : KorePattern)
inductive kayo_holds_formatOut where
  | ret_holds_format : Bool → kayo_holds_formatOut
abbrev __kayo_req_holds_format {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_holds_formatIn kayo_holds_formatOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_holds_format th p)) fun
    | .ret_holds_format v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_holds_format (th : Theory) (p : KorePattern) : KayoBody kayo_holds_formatIn kayo_holds_formatOut Empty Bool :=
  (match p with | (KorePattern.Dv s _) => (pure (__kayo_fn_float_sort th s)) | (KorePattern.App (KoreApp.App f _ ps)) => (if (!(KayoMap.contains (th).hooks f)) then (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_holds_format th x)))) __k_fi_1) else pure false) | _ => (pure false))
def kayo_holds_format_body : kayo_holds_formatIn → KayoBody kayo_holds_formatIn kayo_holds_formatOut Empty kayo_holds_formatOut
  | .call_holds_format th p => do let v ← __kayo_body_holds_format th p; pure (.ret_holds_format v)
def kayo_holds_format_step (r : kayo_holds_formatIn → Outcome kayo_holds_formatOut) (s : kayo_holds_formatIn) := (kayo_holds_format_body s).run r
theorem kayo_holds_format_fuel_mono : FuelMono (runFuel kayo_holds_format_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_holds_format_body)
def __kayo_fn_holds_format_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_holds_format_step fuel (.call_holds_format th p) with
  | .ret_holds_format v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_format := @__kayo_fn_holds_format_fuel
def __kayo_fn_holds_format (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_holds_format_fuel defaultFuel th p
end
@[expose] section
inductive kayo_float_argsIn where
  | call_float_args (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool)
  | call_floats_equal (th : Theory) (a : KorePattern) (b : KorePattern)
inductive kayo_float_argsOut where
  | ret_float_args : (Option Bool) → kayo_float_argsOut
  | ret_floats_equal : (Option Bool) → kayo_float_argsOut
abbrev __kayo_req_float_args {ε : Type} (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) : KayoBody kayo_float_argsIn kayo_float_argsOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_float_args th xs ys sure)) fun
    | .ret_float_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_floats_equal {ε : Type} (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_float_argsIn kayo_float_argsOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_floats_equal th a b)) fun
    | .ret_floats_equal v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_float_args (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) : KayoBody kayo_float_argsIn kayo_float_argsOut Empty (Option Bool) :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ((x :: xr), (y :: yr)) => (do let __k_scrut_1 ← ((__kayo_req_floats_equal th x y)); (match __k_scrut_1 with | (Option.some true) => ((__kayo_req_float_args th xr yr sure)) | (Option.some false) => (pure (Option.some false)) | Option.none => ((__kayo_req_float_args th xr yr false)))) | _ => (if sure then (pure (Option.some true)) else (pure Option.none))))
def __kayo_body_floats_equal (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_float_argsIn kayo_float_argsOut Empty (Option Bool) :=
  (if (a == b) then (do let __k_if_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_holds_format th a)); if __k_sc_0 then pure true else (KayoBody.lift (__kayo_fn_is_value th a))); if __k_if_1 then (pure (Option.some true)) else (pure Option.none)) else (let __k_scrut_2 := (a, b); (match __k_scrut_2 with | ((KorePattern.Dv s x), (KorePattern.Dv t y)) => (do let __k_if_3 ← (if (s == t) then (pure (__kayo_fn_float_sort th s)) else pure false); if __k_if_3 then (KayoBody.lift (__kayo_fn_float_dvs_equal th x y)) else (KayoBody.lift (__kayo_fn_same_value th a b))) | ((KorePattern.App (KoreApp.App f _ [(KorePattern.Dv s x)])), (KorePattern.Dv t y)) => (do let __k_if_8 ← (do let __k_sc_6 ← (do let __k_sc_4 ← (if ((KayoMap.get (th).hooks f) == (Option.some "FLOAT.neg")) then (pure (s == t)) else pure false); if __k_sc_4 then (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_nan_literal th x)); pure (__k_cmp_5 == (Option.some true))) else pure false); if __k_sc_6 then (do let __k_cmp_7 ← (KayoBody.lift (__kayo_fn_nan_literal th y)); pure (__k_cmp_7 == (Option.some false))) else pure false); if __k_if_8 then (pure (Option.some false)) else (pure Option.none)) | ((KorePattern.App (KoreApp.App f fs xs)), (KorePattern.App (KoreApp.App g gs ys))) => (do let __k_if_11 ← (do let __k_sc_10 ← (do let __k_sc_9 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_9 then (pure ((UInt64.ofNat (xs).length) == (UInt64.ofNat (ys).length))) else pure false); if __k_sc_10 then (KayoBody.lift (__kayo_fn_one_way_head th f fs)) else pure false); if __k_if_11 then ((__kayo_req_float_args th xs ys true)) else (pure Option.none)) | _ => (pure Option.none))))
def kayo_float_args_body : kayo_float_argsIn → KayoBody kayo_float_argsIn kayo_float_argsOut Empty kayo_float_argsOut
  | .call_float_args th xs ys sure => do let v ← __kayo_body_float_args th xs ys sure; pure (.ret_float_args v)
  | .call_floats_equal th a b => do let v ← __kayo_body_floats_equal th a b; pure (.ret_floats_equal v)
def kayo_float_args_step (r : kayo_float_argsIn → Outcome kayo_float_argsOut) (s : kayo_float_argsIn) := (kayo_float_args_body s).run r
theorem kayo_float_args_fuel_mono : FuelMono (runFuel kayo_float_args_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_float_args_body)
theorem kayo_float_args_step_eq (__r : kayo_float_argsIn → Outcome kayo_float_argsOut) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    kayo_float_args_step __r (.call_float_args th xs ys sure) =
      KayoProg.run (do let v ← __kayo_body_float_args th xs ys sure; pure (.ret_float_args v)) __r := rfl
abbrev kayo_floats_equalIn := kayo_float_argsIn
abbrev kayo_floats_equalOut := kayo_float_argsOut
abbrev kayo_floats_equal_step := kayo_float_args_step
theorem kayo_floats_equal_fuel_mono : FuelMono (runFuel kayo_floats_equal_step) := kayo_float_args_fuel_mono
theorem kayo_floats_equal_step_eq (__r : kayo_float_argsIn → Outcome kayo_float_argsOut) (th : Theory) (a : KorePattern) (b : KorePattern) :
    kayo_floats_equal_step __r (.call_floats_equal th a b) =
      KayoProg.run (do let v ← __kayo_body_floats_equal th a b; pure (.ret_floats_equal v)) __r := rfl
def __kayo_fn_float_args_fuel (fuel : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) : Outcome (Option Bool) := do
  match ← runFuel kayo_float_args_step fuel (.call_float_args th xs ys sure) with
  | .ret_float_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_float_args := @__kayo_fn_float_args_fuel
def __kayo_fn_float_args (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) : Outcome (Option Bool) := __kayo_fn_float_args_fuel defaultFuel th xs ys sure
def __kayo_fn_floats_equal_fuel (fuel : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome (Option Bool) := do
  match ← runFuel kayo_float_args_step fuel (.call_floats_equal th a b) with
  | .ret_floats_equal v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_floats_equal := @__kayo_fn_floats_equal_fuel
def __kayo_fn_floats_equal (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome (Option Bool) := __kayo_fn_floats_equal_fuel defaultFuel th a b
end
def __kayo_fn_from_scalar (r : HookResult) : HookOut :=
  Id.run ((match r with | (HookResult.Value p) => (pure (HookOut.Value p)) | (HookResult.Undefined ) => (pure HookOut.Undefined) | (HookResult.Held ) => (pure HookOut.Itself) | (HookResult.Past ) => (pure HookOut.Itself) | (HookResult.Unimplemented ) => (pure HookOut.Unknown) | (HookResult.Unsupported t) => (do let __k_if_0 ← (if (t == "add-arg") then pure true else (pure (t == "hook-arg"))); if __k_if_0 then (pure HookOut.Unknown) else (pure (HookOut.Stop (KoreEnd.Unsupported t))))) : Id HookOut)
def __kayo_fn_kequal (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : Outcome HookOut :=
  ((let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | Option.none => (pure HookOut.Unknown) | (Option.some info) => (do let __k_if_2 ← (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_signature_passes (th).sort_hooks info key)); pure (!__k_nb_1)); if __k_if_2 then (pure (HookOut.Stop (KoreEnd.Unsupported "hook"))) else (let __k_scrut_3 := (info, args); (match __k_scrut_3 with | ((SymInfo.Sym _ _ r), (a :: [b])) => (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_same_value th a b)); (match __k_scrut_4 with | (Option.some same) => (do let __k_ca_5 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.B (same == (key == "KEQUAL.eq"))))); pure (HookOut.Value __k_ca_5)) | Option.none => (do let __k_if_7 ← (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_holds_array th a)); if __k_sc_6 then (KayoBody.lift (__kayo_fn_holds_array th b)) else pure false); if __k_if_7 then (let __k_scrut_8 := (KayoMap.get (th).readings "array-value-identity"); (match __k_scrut_8 with | Option.none => (pure (HookOut.Stop (KoreEnd.Open [T764]))) | (Option.some r) => (if (r == "rest") then (pure HookOut.Raw) else (pure HookOut.Unknown)))) else (do let __k_scrut_9 ← (KayoBody.lift (__kayo_fn_choices_equal th a b)); (match __k_scrut_9 with | (Option.some same) => (do let __k_ca_10 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.B (same == (key == "KEQUAL.eq"))))); pure (HookOut.Value __k_ca_10)) | Option.none => (pure HookOut.Unknown)))))) | _ => (pure HookOut.Unknown)))))) : KayoBody Unit Unit Empty HookOut).run (fun _ => .timeout)
@[expose] def __kayo_fn_leaves_unnamed (v : String) : Bool :=
  Id.run ((do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (v == "rest") then pure true else (pure (v == HELD))); if __k_sc_0 then pure true else (pure (v == "unnamed"))); if __k_sc_1 then pure true else (pure (v == "unnamed-or-none"))); if __k_sc_2 then pure true else (pure (v == "some-value"))); if __k_sc_3 then pure true else (pure (v == "integer-power"))); if __k_sc_4 then pure true else (pure (v == "any-member"))); if __k_sc_5 then pure true else (pure (v == "at-least"))) : Id Bool)
def __kayo_fn_carried_here (th : Theory) (f : String) (key : String) : Outcome Bool :=
  ((let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym _ args _)) => (do let __k_sc_2 ← (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_off_enum_sorts key args)); pure (!__k_nb_1)); if __k_sc_2 then pure true else (pure (!(__kayo_fn_leaves_unnamed (KayoMap.getOr (th).readings "hook-at-declared-sort" "rest"))))) | Option.none => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_byte_countIn where
  | call_byte_count (th : Theory) (p : KorePattern)
inductive kayo_byte_countOut where
  | ret_byte_count : (Option Int) → kayo_byte_countOut
abbrev __kayo_req_byte_count {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_byte_countIn kayo_byte_countOut ε (Option Int) :=
  KayoBody.bind (KayoBody.request (.call_byte_count th p)) fun
    | .ret_byte_count v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_byte_count (th : Theory) (p : KorePattern) : KayoBody kayo_byte_countIn kayo_byte_countOut Empty (Option Int) :=
  (match p with | (KorePattern.Dv s raw) => (if ((__kayo_fn_dv_domain th s) == (Option.some "BYTES.Bytes")) then (do let __k_arg_2 ← (do let __k_w0_1 ← (do let __k_l_0 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); pure (UInt64.ofNat (__k_l_0).length)); pure (Int.ofNat __k_w0_1.toNat)); pure (Option.some __k_arg_2)) else (pure Option.none)) | (KorePattern.App (KoreApp.App f _ (a :: [b]))) => (if ((KayoMap.get (th).hooks f) == (Option.some "BYTES.concat")) then (do let __k_scrut_5 ← (do let __k_t1_3 ← ((__kayo_req_byte_count th a)); let __k_t2_4 ← ((__kayo_req_byte_count th b)); pure (__k_t1_3, __k_t2_4)); (match __k_scrut_5 with | ((Option.some m), (Option.some n)) => (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kAdd m n)); pure (Option.some __k_arg_6)) | _ => (pure Option.none))) else (pure Option.none)) | (KorePattern.App (KoreApp.App f _ (a :: (b :: [c])))) => (let key := (KayoMap.getOr (th).hooks f ""); (do let __k_if_11 ← (do let __k_sc_10 ← (do let __k_sc_8 ← (if (key == "BYTES.int2bytes") then (KayoBody.lift (__kayo_fn_carried_here th f key)) else pure false); if __k_sc_8 then (do let __k_cmp_9 ← (KayoBody.lift (__kayo_fn_int_arg th b)); pure (__k_cmp_9 != Option.none)) else pure false); if __k_sc_10 then (KayoBody.lift (__kayo_fn_one_value th c)) else pure false); if __k_if_11 then (do let __k_scrut_12 ← (KayoBody.lift (__kayo_fn_int_arg th a)); (match __k_scrut_12 with | (Option.some n) => (if (decide (n >= (0 : Int))) then (pure (Option.some n)) else (pure Option.none)) | Option.none => (pure Option.none))) else (do let __k_if_18 ← (do let __k_sc_13 ← (if (key == "BYTES.padLeft") then pure true else (pure (key == "BYTES.padRight"))); if __k_sc_13 then (do let __k_nb_17 ← (do let __k_fl_14 ← (pure [c]); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun acc v => (if acc then pure true else (do let __k_scrut_16 ← (KayoBody.lift (__kayo_fn_int_arg th v)); (match __k_scrut_16 with | (Option.some n) => (if (decide (n < (0 : Int))) then pure true else (pure (decide (n > (255 : Int))))) | Option.none => (pure true))))) __k_fi_15); pure (!__k_nb_17)) else pure false); if __k_if_18 then (do let __k_scrut_21 ← (do let __k_t1_19 ← ((__kayo_req_byte_count th a)); let __k_t2_20 ← (KayoBody.lift (__kayo_fn_int_arg th b)); pure (__k_t1_19, __k_t2_20)); (match __k_scrut_21 with | ((Option.some m), (Option.some n)) => (do let __k_arg_22 ← (if (decide (m >= n)) then (pure m) else (pure n)); pure (Option.some __k_arg_22)) | _ => (pure Option.none))) else (pure Option.none)))) | _ => (pure Option.none))
def kayo_byte_count_body : kayo_byte_countIn → KayoBody kayo_byte_countIn kayo_byte_countOut Empty kayo_byte_countOut
  | .call_byte_count th p => do let v ← __kayo_body_byte_count th p; pure (.ret_byte_count v)
def kayo_byte_count_step (r : kayo_byte_countIn → Outcome kayo_byte_countOut) (s : kayo_byte_countIn) := (kayo_byte_count_body s).run r
theorem kayo_byte_count_fuel_mono : FuelMono (runFuel kayo_byte_count_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_byte_count_body)
def __kayo_fn_byte_count_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (Option Int) := do
  match ← runFuel kayo_byte_count_step fuel (.call_byte_count th p) with
  | .ret_byte_count v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_byte_count := @__kayo_fn_byte_count_fuel
def __kayo_fn_byte_count (th : Theory) (p : KorePattern) : Outcome (Option Int) := __kayo_fn_byte_count_fuel defaultFuel th p
end
def __kayo_fn_dv_outside_sort (th : Theory) (p : KorePattern) : Bool :=
  Id.run ((match p with | (KorePattern.Dv (KoreSort.App n ss) _) => (do let __k_sc_0 ← (if (ss != ([] : List KoreSort)) then pure true else (pure (!(KayoMap.contains (th).sort_hooks n)))); if __k_sc_0 then (do let __k_nb_3 ← (do let __k_fl_1 ← (pure (th).sentences); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SortDecl m _ attrs) => (if (m == n) then (pure (__kayo_fn_has_attr attrs "hasDomainValues")) else pure false) | _ => (pure false)))) __k_fi_2); pure (!__k_nb_3)) else pure false) | _ => (pure false)) : Id Bool)
@[expose] section
inductive kayo_left_outIn where
  | call_left_out (th : Theory) (p : KorePattern) (q : KorePattern)
inductive kayo_left_outOut where
  | ret_left_out : Bool → kayo_left_outOut
abbrev __kayo_req_left_out {ε : Type} (th : Theory) (p : KorePattern) (q : KorePattern) : KayoBody kayo_left_outIn kayo_left_outOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_left_out th p q)) fun
    | .ret_left_out v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_left_out (th : Theory) (p : KorePattern) (q : KorePattern) : KayoBody kayo_left_outIn kayo_left_outOut Empty Bool :=
  (match q with | (KorePattern.Bottom _) => (pure true) | (KorePattern.Exists _ _ x) => ((__kayo_req_left_out th p x)) | (KorePattern.App (KoreApp.App g _ _)) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_apart th p q)); if __k_sc_0 then pure true else (if (KayoSet.contains (th).ctors g) then (let f := (__kayo_fn_app_head p); (do let __k_sc_2 ← (if (f != "") then (pure (f != g)) else pure false); if __k_sc_2 then (pure (KayoSet.contains (th).ctors f)) else pure false)) else pure false)) | _ => (pure false))
def kayo_left_out_body : kayo_left_outIn → KayoBody kayo_left_outIn kayo_left_outOut Empty kayo_left_outOut
  | .call_left_out th p q => do let v ← __kayo_body_left_out th p q; pure (.ret_left_out v)
def kayo_left_out_step (r : kayo_left_outIn → Outcome kayo_left_outOut) (s : kayo_left_outIn) := (kayo_left_out_body s).run r
theorem kayo_left_out_fuel_mono : FuelMono (runFuel kayo_left_out_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_left_out_body)
def __kayo_fn_left_out_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (q : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_left_out_step fuel (.call_left_out th p q) with
  | .ret_left_out v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_left_out := @__kayo_fn_left_out_fuel
def __kayo_fn_left_out (th : Theory) (p : KorePattern) (q : KorePattern) : Outcome Bool := __kayo_fn_left_out_fuel defaultFuel th p q
end
@[expose] def __kayo_fn_number_named (th : Theory) (p : KorePattern) : Outcome KorePattern :=
  ((match p with | (KorePattern.App (KoreApp.App g [] [])) => (if (KayoMap.contains (th).hooks g) then (pure p) else (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure p); __k_fl_0.foldlM (fun acc x => (match x with | (KoreSentence.Axiom _ (KorePattern.Equals _ _ a b) _) => (do let __k_if_3 ← (if (a == p) then (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_int_arg th b)); pure (__k_cmp_2 != Option.none)) else pure false); if __k_if_3 then (pure b) else (do let __k_if_5 ← (if (b == p) then (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_int_arg th a)); pure (__k_cmp_4 != Option.none)) else pure false); if __k_if_5 then (pure a) else (pure acc))) | (KoreSentence.HookedSymbolDecl _ _ r attrs) => (do let __k_if_11 ← (do let __k_sc_8 ← (do let __k_fl_6 ← (pure attrs); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun b a => (if b then pure true else (pure (a == (KoreApp.App "unit" ([] : List KoreSort) [p]))))) __k_fi_7); if __k_sc_8 then (do let __k_fl_9 ← (pure attrs); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun b a => (if b then pure true else (pure (a == (KoreApp.App "hook" ([] : List KoreSort) [(KorePattern.StrLit "\"INT.add\"")]))))) __k_fi_10) else pure false); if __k_if_11 then (KayoLift.kLift (__kayo_fn_encode r (HVal.I (0 : Int)))) else (pure acc)) | (KoreSentence.Axiom _ (KorePattern.Or _ alts) _) => (do let __k_scrut_17 ← (do let __k_fl_12 ← (pure alts); kayoFilterMapGather (β := KorePattern) __k_fl_12 (fun __fold_el_1 => (let q := __fold_el_1; (do let __k_keep_16 ← (do let __k_nb_15 ← (KayoBody.lift (__kayo_fn_left_out th p q)); pure (!__k_nb_15)); pure (if __k_keep_16 then Option.some __fold_el_1 else Option.none))))); (match __k_scrut_17 with | [q] => (do let __k_if_19 ← (do let __k_cmp_18 ← (KayoBody.lift (__kayo_fn_int_arg th q)); pure (__k_cmp_18 != Option.none)); if __k_if_19 then (pure q) else (pure acc)) | _ => (pure acc))) | _ => (pure acc))) __k_fi_1)) | _ => (pure p)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_same_args (args : (List KorePattern)) : Bool :=
  (match args with | (a :: [b]) => (a == b) | _ => false)
def __kayo_fn_scalar_answer (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome HookOut :=
  ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_call_hook (th).syms (th).funcs (th).hooks (th).sort_hooks (th).readings key f ss args)); pure (__kayo_fn_from_scalar __k_arg_0)); (let out := __k_lv_1; (do let __k_if_3 ← (do let __k_sc_2 ← (if (out == (HookOut.Stop (KoreEnd.Unsupported "silent"))) then pure true else (pure (out == (HookOut.Stop (KoreEnd.Unsupported "unnamed"))))); if __k_sc_2 then (pure (KayoSet.contains (th).total f)) else pure false); if __k_if_3 then (pure (HookOut.Value (KorePattern.App (KoreApp.App f ss args)))) else (do let __k_if_7 ← (do let __k_sc_4 ← (if (out == (HookOut.Stop (KoreEnd.Unsupported "hook"))) then (pure (th).explicit) else pure false); if __k_sc_4 then (do let __k_fl_5 ← (pure args); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc a => (if acc then pure true else (pure (__kayo_fn_dv_outside_sort th a)))) __k_fi_6) else pure false); if __k_if_7 then (pure HookOut.Unknown) else (do let __k_if_8 ← (if (out == HookOut.Unknown) then (KayoBody.lift (__kayo_fn_no_literal_value th key args)) else pure false); if __k_if_8 then (pure HookOut.Undefined) else (do let __k_if_9 ← (if (out == HookOut.Unknown) then (pure (key == "BYTES.concat")) else pure false); if __k_if_9 then (match args with | (a :: [b]) => (do let __k_if_13 ← (do let __k_sc_11 ← (do let __k_cmp_10 ← (KayoBody.lift (__kayo_fn_byte_count th a)); pure (__k_cmp_10 != Option.none)); if __k_sc_11 then (do let __k_cmp_12 ← (KayoBody.lift (__kayo_fn_byte_count th b)); pure (__k_cmp_12 != Option.none)) else pure false); if __k_if_13 then (pure HookOut.Itself) else (pure out)) | _ => (pure out)) else (do let __k_if_14 ← (if (out == HookOut.Unknown) then (pure (key == "BYTES.length")) else pure false); if __k_if_14 then (do let __k_scrut_21 ← (do let __k_t1_19 ← (do let __k_fl_15 ← (pure args); let __k_fi_16 ← (pure Option.none); __k_fl_15.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_17 ← (pure __fold_acc); (let a := __fold_elem; (KayoBody.lift (__kayo_fn_byte_count th a))))) __k_fi_16); let __k_t2_20 ← (KayoBody.lift (__kayo_fn_result_sort th f ss)); pure (__k_t1_19, __k_t2_20)); (match __k_scrut_21 with | ((Option.some n), (Option.some r)) => (do let __k_ca_22 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.I n))); pure (HookOut.Value __k_ca_22)) | _ => (pure out))) else (if (out == HookOut.Unknown) then (do let __k_lv_27 ← (if (kayoStrStartsWith key "INT.") then (do let __k_fl_23 ← (pure args); kayoFilterMapGather (β := KorePattern) __k_fl_23 (fun __fold_el_1 => (let a := __fold_el_1; (do let __k_item_26 ← (KayoBody.lift (__kayo_fn_number_named th a)); pure (Option.some __k_item_26))))) else (pure args)); (let named := __k_lv_27; (if (named != args) then (do let __k_arg_28 ← (KayoBody.lift (__kayo_fn_call_hook (th).syms (th).funcs (th).hooks (th).sort_hooks (th).readings key f ss named)); pure (__kayo_fn_from_scalar __k_arg_28)) else (do let __k_scrut_31 ← (do let __k_t1_29 ← (if (__kayo_fn_same_args args) then (KayoBody.lift (__kayo_fn_absorbed th key args)) else (pure Option.none)); let __k_t2_30 ← (KayoBody.lift (__kayo_fn_result_sort th f ss)); pure (__k_t1_29, __k_t2_30)); (match __k_scrut_31 with | ((Option.some v), (Option.some r)) => (do let __k_if_34 ← (do let __k_fl_32 ← (pure args); let __k_fi_33 ← (pure true); __k_fl_32.foldlM (fun acc a => (if acc then (KayoBody.lift (__kayo_fn_one_value th a)) else pure false)) __k_fi_33); if __k_if_34 then (do let __k_ca_35 ← (KayoLift.kLift (__kayo_fn_encode r v)); pure (HookOut.Value __k_ca_35)) else (pure out)) | _ => (pure out)))))) else (pure out))))))))) : KayoBody Unit Unit Empty HookOut).run (fun _ => .timeout)
def __kayo_fn_valued_answer (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome HookOut :=
  ((do let __k_if_1 ← (do let __k_sc_0 ← (if (key == "KEQUAL.eq") then pure true else (pure (key == "KEQUAL.ne"))); if __k_sc_0 then pure true else (pure (key == "KEQUAL.ite"))); if __k_if_1 then (if (key == "KEQUAL.ite") then (KayoBody.lift (__kayo_fn_ite th f ss args)) else (do let __k_scrut_4 ← (do let __k_t1_2 ← (KayoBody.lift (__kayo_fn_absorbed th key args)); let __k_t2_3 ← (KayoBody.lift (__kayo_fn_result_sort th f ss)); pure (__k_t1_2, __k_t2_3)); (match __k_scrut_4 with | ((Option.some v), (Option.some r)) => (do let __k_ca_5 ← (KayoLift.kLift (__kayo_fn_encode r v)); pure (HookOut.Value __k_ca_5)) | (_, (Option.some r)) => (do let __k_if_8 ← (do let __k_fl_6 ← (pure args); let __k_fi_7 ← (pure true); __k_fl_6.foldlM (fun acc a => (if acc then (KayoBody.lift (__kayo_fn_surely_valued th a)) else pure false)) __k_fi_7); if __k_if_8 then (KayoBody.lift (__kayo_fn_kequal th key f args)) else (if (th).range_on then (match args with | (a :: [b]) => (do let __k_scrut_9 ← (KayoBody.lift (__kayo_fn_choices_equal th a b)); (match __k_scrut_9 with | (Option.some same) => (do let __k_ca_10 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.B (same == (key == "KEQUAL.eq"))))); pure (HookOut.Value __k_ca_10)) | Option.none => (pure HookOut.Unknown))) | _ => (pure HookOut.Unknown)) else (let __k_scrut_11 := ((th).float_on, args); (match __k_scrut_11 with | (true, (a :: [b])) => (do let __k_scrut_15 ← (do let __k_t1_12 ← (KayoBody.lift (__kayo_fn_floats_equal th a b)); let __k_t2_14 ← (do let __k_sc_13 ← (KayoBody.lift (__kayo_fn_holds_format th a)); if __k_sc_13 then (KayoBody.lift (__kayo_fn_holds_format th b)) else pure false); pure (__k_t1_12, __k_t2_14)); (match __k_scrut_15 with | ((Option.some same), _) => (do let __k_ca_16 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.B (same == (key == "KEQUAL.eq"))))); pure (HookOut.Value __k_ca_16)) | (Option.none, true) => (pure (HookOut.Stop (KoreEnd.Unsupported (KayoConcat.kConcat "hook:" key)))) | _ => (pure HookOut.Unknown))) | _ => (pure HookOut.Unknown))))) | _ => (pure HookOut.Unknown)))) else (if (__kayo_fn_is_token_key key) then (do let __k_arg_17 ← (KayoBody.lift (__kayo_fn_token_hook th key f ss args)); pure (__kayo_fn_from_scalar __k_arg_17)) else (do let __k_if_18 ← (if (__kayo_fn_is_word_key key) then pure true else (pure (__kayo_fn_is_coll_key key))); if __k_if_18 then (do let __k_lv_19 ← (if (__kayo_fn_is_word_key key) then (KayoBody.lift (__kayo_fn_word_hook th key f ss args)) else (KayoBody.lift (__kayo_fn_coll_hook th key f args))); (let out := __k_lv_19; (match out with | (CollOut.Val v) => (pure (HookOut.Value v)) | (CollOut.NoVal ) => (pure HookOut.Undefined) | (CollOut.Stuck ) => (pure HookOut.Unknown) | (CollOut.Halt e) => (pure (HookOut.Stop e))))) else (if (__kayo_fn_jw_key key) then (do let __k_scrut_20 ← (KayoBody.lift (__kayo_fn_jw_hook th key f ss args)); (match __k_scrut_20 with | (JwOut.Val v) => (pure (HookOut.Value v)) | (JwOut.Itself _) => (pure (HookOut.Value (KorePattern.App (KoreApp.App f ss args)))) | (JwOut.NoVal ) => (pure HookOut.Undefined) | (JwOut.Unknown ) => (pure HookOut.Unknown) | (JwOut.Halt e) => (pure (HookOut.Stop e)))) else (if (__kayo_fn_is_float_key key) then (KayoBody.lift (__kayo_fn_float_answer th key f ss args)) else (if (kayoStrStartsWith key "RANGEMAP.") then (do let __k_scrut_21 ← (KayoBody.lift (__kayo_fn_range_hook th key f args)); (match __k_scrut_21 with | (RangeOut.Val v) => (pure (HookOut.Value v)) | (RangeOut.NoVal ) => (pure HookOut.Undefined) | (RangeOut.Stuck ) => (pure HookOut.Unknown) | (RangeOut.Halt e) => (pure (HookOut.Stop e)))) else (KayoBody.lift (__kayo_fn_scalar_answer th key f ss args)))))))) : KayoBody Unit Unit Empty HookOut).run (fun _ => .timeout)
def __kayo_fn_held_answer (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome HookOut :=
  ((do let __k_if_0 ← (KayoBody.lift (__kayo_fn_no_literal_value th key args)); if __k_if_0 then (pure HookOut.Undefined) else (do let __k_scrut_3 ← (do let __k_t1_1 ← (KayoBody.lift (__kayo_fn_absorbed th key args)); let __k_t2_2 ← (KayoBody.lift (__kayo_fn_result_sort th f ss)); pure (__k_t1_1, __k_t2_2)); (match __k_scrut_3 with | ((Option.some v), (Option.some r)) => (do let __k_ca_4 ← (KayoLift.kLift (__kayo_fn_encode r v)); pure (HookOut.Value __k_ca_4)) | _ => (do let __k_lv_7 ← (if (key == "KEQUAL.ite") then (KayoBody.lift (__kayo_fn_ite th f ss args)) else (do let __k_if_6 ← (do let __k_sc_5 ← (if (__kayo_fn_is_coll_key key) then pure true else (pure (kayoStrStartsWith key "RANGEMAP."))); if __k_sc_5 then pure true else (pure (kayoStrStartsWith key "SUBSTITUTION."))); if __k_if_6 then (KayoBody.lift (__kayo_fn_valued_answer th key f ss args)) else (pure HookOut.Unknown))); (let out := __k_lv_7; (do let __k_if_8 ← (if (__kayo_fn_undecided_out out) then (pure (!(__kayo_fn_asks_reading out))) else pure false); if __k_if_8 then (pure HookOut.Itself) else (pure out))))))) : KayoBody Unit Unit Empty HookOut).run (fun _ => .timeout)
def __kayo_fn_answer (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome HookOut :=
  ((do let __k_if_2 ← (do let __k_fl_0 ← (pure args); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc a => (if acc then pure true else (KayoBody.lift (__kayo_fn_held th a)))) __k_fi_1); if __k_if_2 then (KayoBody.lift (__kayo_fn_held_answer th key f ss args)) else (KayoBody.lift (__kayo_fn_valued_answer th key f ss args))) : KayoBody Unit Unit Empty HookOut).run (fun _ => .timeout)
def __kayo_fn_decl_has_attr (th : Theory) (f : String) (attr : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head g _) _ _ attrs) => (if (g == f) then (pure (__kayo_fn_bare attrs attr)) else pure false) | (KoreSentence.SymbolDecl (KoreHead.Head g _) _ _ attrs) => (if (g == f) then (pure (__kayo_fn_bare attrs attr)) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_written_one_value (th : Theory) (f : String) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Exists _ (KoreElemVar.ElemVar x _) (KorePattern.Equals _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar y _)) (KorePattern.App (KoreApp.App g _ _)))) attrs) => (do let __k_sc_2 ← (if (x == y) then (pure (g == f)) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_3)) else pure false) | (KoreSentence.Axiom _ (KorePattern.Exists _ (KoreElemVar.ElemVar x _) (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App g _ _)) (KorePattern.ElemVar (KoreElemVar.ElemVar y _)))) attrs) => (do let __k_sc_4 ← (if (x == y) then (pure (g == f)) else pure false); if __k_sc_4 then (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_5)) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_claimed_ids (th : Theory) (f : String) : Outcome (List String) :=
  ((do let __k_if_0 ← (if (__kayo_fn_decl_has_attr th f "function") then (pure (__kayo_fn_decl_has_attr th f "total")) else pure false); if __k_if_0 then (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_written_one_value th f)); if __k_if_1 then (pure ["kk:t465-total-with-function", "kk:t836-written-facts-no-denotation"]) else (pure ["kk:t465-total-with-function"])) else (pure ["kk:t836-written-facts-no-denotation"])) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_claimed_now (th : Theory) (f : String) : Outcome Bool :=
  ((if (KayoSet.contains (th).claimed f) then (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_written_one_value th f)); if __k_sc_0 then pure true else (if (__kayo_fn_decl_has_attr th f "functional") then (pure ((__kayo_fn_reading th "functional-attribute-meaning") == (Option.some "functional-axiom"))) else pure false)); if __k_sc_1 then pure true else (if (__kayo_fn_decl_has_attr th f "total") then (pure ((__kayo_fn_reading th "total-attribute-meaning") == (Option.some "at-least-one"))) else pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_plain_undefined (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome Bool :=
  ((do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_answer ({ th with readings := (KayoMap.empty : KayoMap String String) } : Theory) key f ss args)); pure (__k_cmp_0 == HookOut.Undefined)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_default_of (key : String) : KayoRes (Option String) :=
  (let __k_scrut_0 := (__kayo_fn_find_param key); (match __k_scrut_0 with | (Option.some p) => (KayoLift.kLift (__kayo_fn_param_default p)) | Option.none => (pure Option.none)))
def __kayo_fn_naming (rs : (KayoMap String String)) : KayoRes (KayoMap String String) :=
  (do let __k_fl_0 ← (pure (rs).entries); let __k_fi_1 ← (pure rs); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let m := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_3).1; let __k_p2_6 := (__k_lv_3).2; (let k := __k_p1_5; (let v := __k_p2_6; (if (__kayo_fn_leaves_unnamed v) then (do let __k_scrut_4 ← (KayoLift.kLift (__kayo_fn_default_of k)); (match __k_scrut_4 with | (Option.some d) => (pure (KayoMap.insert m k d)) | Option.none => (pure m))) else (pure m)))))))) __k_fi_1)
def __kayo_fn_unnamed_fallback (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) : Outcome HookOut :=
  ((do let __k_scrut_2 ← (do let __k_arg_1 ← (do let __k_sf_0 ← (KayoLift.kLift (__kayo_fn_naming (th).readings)); pure ({ th with readings := __k_sf_0 } : Theory)); KayoBody.lift (__kayo_fn_answer __k_arg_1 key f ss args)); (match __k_scrut_2 with | (HookOut.Value _) => (pure HookOut.Raw) | (HookOut.Undefined ) => (pure HookOut.Raw) | _ => (pure out))) : KayoBody Unit Unit Empty HookOut).run (fun _ => .timeout)
@[expose] section
inductive kayo_dispatchIn where
  | call_dispatch (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern))
  | call_held_arg (th : Theory) (p : KorePattern)
  | call_unnamed_here (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut)
inductive kayo_dispatchOut where
  | ret_dispatch : HookOut → kayo_dispatchOut
  | ret_held_arg : Bool → kayo_dispatchOut
  | ret_unnamed_here : HookOut → kayo_dispatchOut
abbrev __kayo_req_dispatch {ε : Type} (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : KayoBody kayo_dispatchIn kayo_dispatchOut ε HookOut :=
  KayoBody.bind (KayoBody.request (.call_dispatch th key f ss args)) fun
    | .ret_dispatch v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_held_arg {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_dispatchIn kayo_dispatchOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_held_arg th p)) fun
    | .ret_held_arg v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_unnamed_here {ε : Type} (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) : KayoBody kayo_dispatchIn kayo_dispatchOut ε HookOut :=
  KayoBody.bind (KayoBody.request (.call_unnamed_here th key f ss args out)) fun
    | .ret_unnamed_here v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_dispatch (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : KayoBody kayo_dispatchIn kayo_dispatchOut Empty HookOut :=
  (do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_answer th key f ss args)); (__kayo_req_unnamed_here th key f ss args __k_arg_0)); (match __k_scrut_1 with | (HookOut.Undefined ) => (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_claimed_now th f)); if __k_if_2 then (if (th).explicit then (do let __k_ca_4 ← (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_claimed_ids th f)); pure (KoreEnd.NoModel __k_ca_3)); pure (HookOut.Stop __k_ca_4)) else (pure (HookOut.Stop (KoreEnd.Unsupported "hook-claimed-value")))) else (do let __k_if_7 ← (do let __k_sc_5 ← (if (KayoSet.contains (th).claimed f) then (pure (th).explicit) else pure false); if __k_sc_5 then (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_plain_undefined th key f ss args)); pure (!__k_nb_6)) else pure false); if __k_if_7 then (pure (HookOut.Stop (KoreEnd.Unsupported "hook-claimed-value"))) else (pure HookOut.Undefined))) | out => (pure out)))
def __kayo_body_held_arg (th : Theory) (p : KorePattern) : KayoBody kayo_dispatchIn kayo_dispatchOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (if (f == "inj") then (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_held_arg th x)))) __k_fi_1) else (let __k_scrut_2 := (KayoMap.get (th).hooks f); (match __k_scrut_2 with | (Option.some key) => (if (key != "") then (do let __k_cmp_3 ← ((__kayo_req_dispatch th key f ss ps)); pure (__k_cmp_3 == HookOut.Raw)) else pure false) | Option.none => (pure false)))) | _ => (pure false))
def __kayo_body_unnamed_here (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) : KayoBody kayo_dispatchIn kayo_dispatchOut Empty HookOut :=
  (if (!(KayoMap.contains (th).readings UNNAMED)) then (pure out) else (do let __k_if_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_carried_here th f key)); pure (!__k_nb_0)); if __k_if_1 then (pure HookOut.Raw) else (match out with | (HookOut.Itself ) => (do let __k_if_4 ← (do let __k_fl_2 ← (pure args); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_held_arg th x)))) __k_fi_3); if __k_if_4 then (pure HookOut.Raw) else (pure out)) | (HookOut.Unknown ) => (do let __k_if_7 ← (do let __k_fl_5 ← (pure args); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_held_arg th x)))) __k_fi_6); if __k_if_7 then (pure HookOut.Raw) else (KayoBody.lift (__kayo_fn_unnamed_fallback th key f ss args out))) | (HookOut.Stop (KoreEnd.Unsupported _)) => (do let __k_if_10 ← (do let __k_fl_8 ← (pure args); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_held_arg th x)))) __k_fi_9); if __k_if_10 then (pure HookOut.Raw) else (KayoBody.lift (__kayo_fn_unnamed_fallback th key f ss args out))) | _ => (pure out))))
def kayo_dispatch_body : kayo_dispatchIn → KayoBody kayo_dispatchIn kayo_dispatchOut Empty kayo_dispatchOut
  | .call_dispatch th key f ss args => do let v ← __kayo_body_dispatch th key f ss args; pure (.ret_dispatch v)
  | .call_held_arg th p => do let v ← __kayo_body_held_arg th p; pure (.ret_held_arg v)
  | .call_unnamed_here th key f ss args out => do let v ← __kayo_body_unnamed_here th key f ss args out; pure (.ret_unnamed_here v)
def kayo_dispatch_step (r : kayo_dispatchIn → Outcome kayo_dispatchOut) (s : kayo_dispatchIn) := (kayo_dispatch_body s).run r
theorem kayo_dispatch_fuel_mono : FuelMono (runFuel kayo_dispatch_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_dispatch_body)
theorem kayo_dispatch_step_eq (__r : kayo_dispatchIn → Outcome kayo_dispatchOut) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    kayo_dispatch_step __r (.call_dispatch th key f ss args) =
      KayoProg.run (do let v ← __kayo_body_dispatch th key f ss args; pure (.ret_dispatch v)) __r := rfl
abbrev kayo_held_argIn := kayo_dispatchIn
abbrev kayo_held_argOut := kayo_dispatchOut
abbrev kayo_held_arg_step := kayo_dispatch_step
theorem kayo_held_arg_fuel_mono : FuelMono (runFuel kayo_held_arg_step) := kayo_dispatch_fuel_mono
theorem kayo_held_arg_step_eq (__r : kayo_dispatchIn → Outcome kayo_dispatchOut) (th : Theory) (p : KorePattern) :
    kayo_held_arg_step __r (.call_held_arg th p) =
      KayoProg.run (do let v ← __kayo_body_held_arg th p; pure (.ret_held_arg v)) __r := rfl
abbrev kayo_unnamed_hereIn := kayo_dispatchIn
abbrev kayo_unnamed_hereOut := kayo_dispatchOut
abbrev kayo_unnamed_here_step := kayo_dispatch_step
theorem kayo_unnamed_here_fuel_mono : FuelMono (runFuel kayo_unnamed_here_step) := kayo_dispatch_fuel_mono
theorem kayo_unnamed_here_step_eq (__r : kayo_dispatchIn → Outcome kayo_dispatchOut) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) :
    kayo_unnamed_here_step __r (.call_unnamed_here th key f ss args out) =
      KayoProg.run (do let v ← __kayo_body_unnamed_here th key f ss args out; pure (.ret_unnamed_here v)) __r := rfl
def __kayo_fn_dispatch_fuel (fuel : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome HookOut := do
  match ← runFuel kayo_dispatch_step fuel (.call_dispatch th key f ss args) with
  | .ret_dispatch v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_dispatch := @__kayo_fn_dispatch_fuel
def __kayo_fn_dispatch (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome HookOut := __kayo_fn_dispatch_fuel defaultFuel th key f ss args
def __kayo_fn_held_arg_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_dispatch_step fuel (.call_held_arg th p) with
  | .ret_held_arg v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_held_arg := @__kayo_fn_held_arg_fuel
def __kayo_fn_held_arg (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_held_arg_fuel defaultFuel th p
def __kayo_fn_unnamed_here_fuel (fuel : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) : Outcome HookOut := do
  match ← runFuel kayo_dispatch_step fuel (.call_unnamed_here th key f ss args out) with
  | .ret_unnamed_here v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unnamed_here := @__kayo_fn_unnamed_here_fuel
def __kayo_fn_unnamed_here (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) : Outcome HookOut := __kayo_fn_unnamed_here_fuel defaultFuel th key f ss args out
end
@[expose] def __kayo_fn_marked_unnamed (rs : (KayoMap String String)) : KayoRes (KayoMap String String) :=
  (do let __k_if_7 ← (do let __k_fl_0 ← (pure (rs).entries); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_3).1; let __k_p2_6 := (__k_lv_3).2; (let k := __k_p1_5; (let v := __k_p2_6; (if acc then pure true else (if (__kayo_fn_leaves_unnamed v) then (do let __k_cmp_4 ← (KayoLift.kLift (__kayo_fn_default_of k)); pure (__k_cmp_4 != (Option.some v))) else pure false)))))))) __k_fi_1); if __k_if_7 then (let on := (KayoMap.insert rs UNNAMED "on"); (do let __k_if_15 ← (do let __k_fl_9 ← (pure (rs).entries); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_12 ← (pure __fold_elem); (let __k_p1_13 := (__k_lv_12).1; let __k_p2_14 := (__k_lv_12).2; (let v := __k_p2_14; (if acc then pure true else (pure (v == HELD)))))))) __k_fi_10); if __k_if_15 then (pure (KayoMap.insert on HELD "on")) else (pure on))) else (pure rs))

end KayoSpec
