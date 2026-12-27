module
public import Spec.BuiltinsScalarCmp
public import Spec.BuiltinsScalarCanon
public import Spec.BuiltinsBytes
public import Spec.Values

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_sort_domain (sort_hooks : (KayoMap String String)) (s : KoreSort) : (Option String) :=
  Id.run ((match s with | (KoreSort.App n []) => (pure (KayoMap.get sort_hooks n)) | _ => (pure Option.none)) : Id (Option String))
@[expose] def __kayo_fn_domain_is (sort_hooks : (KayoMap String String)) (s : KoreSort) (d : String) : Bool :=
  ((__kayo_fn_sort_domain sort_hooks s) == (Option.some d))
@[expose] def __kayo_fn_int_dv (sort_hooks : (KayoMap String String)) (p : KorePattern) : Outcome (Option Int) :=
  ((match p with | (KorePattern.Dv s raw) => (if (__kayo_fn_domain_is sort_hooks s INT) then (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_int_literal __k_arg_0)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_encode (r : KoreSort) (v : HVal) : KayoRes KorePattern :=
  (match v with | (HVal.I n) => (pure (KorePattern.Dv r (__kayo_fn_dv_quoted (toString (n : Int))))) | (HVal.B b) => (pure (KorePattern.Dv r (__kayo_fn_dv_quoted (__kayo_fn_bool_text b)))) | (HVal.S codes) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_codes_lit codes)); pure (KorePattern.Dv r __k_ca_0)) | (HVal.Y codes) => (do let __k_ca_1 ← (KayoLift.kLift (__kayo_fn_codes_lit codes)); pure (KorePattern.Dv r __k_ca_1)) | (HVal.E t) => (pure (KorePattern.Dv r (__kayo_fn_dv_quoted t))))
@[expose] def __kayo_fn_bool_dv (sort_hooks : (KayoMap String String)) (p : KorePattern) : KayoRes (Option Bool) :=
  (match p with | (KorePattern.Dv s raw) => (if (__kayo_fn_domain_is sort_hooks s BOOL) then (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); pure (__kayo_fn_bool_literal __k_arg_0)) else (pure Option.none)) | _ => (pure Option.none))
@[expose] def __kayo_fn_sym_nullary_sig (syms : (KayoMap String SymInfo)) (f : String) : (Option ((List KoreSort) × KoreSort)) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym [] args r)) => (pure (Option.some (args, r))) | _ => (pure Option.none))) : Id (Option ((List KoreSort) × KoreSort)))
@[expose] def __kayo_fn_literal_of (domain : String) (raw : String) : Outcome (Option HVal) :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); (let text := __k_lv_0; (if (domain == INT) then (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_int_literal text)); (match __k_scrut_1 with | (Option.some n) => (pure (Option.some (HVal.I n))) | Option.none => (pure Option.none))) else (if (domain == BOOL) then (let __k_scrut_2 := (__kayo_fn_bool_literal text); (match __k_scrut_2 with | (Option.some b) => (pure (Option.some (HVal.B b))) | Option.none => (pure Option.none))) else (KayoBody.lift (__kayo_fn_decode_text domain raw)))))) : KayoBody Unit Unit Empty (Option HVal)).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_signature (key : String) : (Option ((List String) × String)) :=
  Id.run ((do let __k_if_1 ← (do let __k_sc_0 ← (if (key == "INT.not") then pure true else (pure (key == "INT.abs"))); if __k_sc_0 then pure true else (pure (key == "INT.log2"))); if __k_if_1 then (pure (Option.some ([INT], INT))) else (do let __k_if_15 ← (do let __k_sc_14 ← (do let __k_sc_13 ← (do let __k_sc_12 ← (do let __k_sc_11 ← (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (key == "INT.add") then pure true else (pure (key == "INT.sub"))); if __k_sc_2 then pure true else (pure (key == "INT.mul"))); if __k_sc_3 then pure true else (pure (key == "INT.and"))); if __k_sc_4 then pure true else (pure (key == "INT.or"))); if __k_sc_5 then pure true else (pure (key == "INT.xor"))); if __k_sc_6 then pure true else (pure (key == "INT.min"))); if __k_sc_7 then pure true else (pure (key == "INT.max"))); if __k_sc_8 then pure true else (pure (key == "INT.tdiv"))); if __k_sc_9 then pure true else (pure (key == "INT.tmod"))); if __k_sc_10 then pure true else (pure (key == "INT.ediv"))); if __k_sc_11 then pure true else (pure (key == "INT.emod"))); if __k_sc_12 then pure true else (pure (key == "INT.shl"))); if __k_sc_13 then pure true else (pure (key == "INT.shr"))); if __k_sc_14 then pure true else (pure (key == "INT.pow"))); if __k_if_15 then (pure (Option.some ([INT, INT], INT))) else (do let __k_if_17 ← (do let __k_sc_16 ← (if (key == "INT.powmod") then pure true else (pure (key == "INT.bitRange"))); if __k_sc_16 then pure true else (pure (key == "INT.signExtendBitRange"))); if __k_if_17 then (pure (Option.some ([INT, INT, INT], INT))) else (do let __k_if_22 ← (do let __k_sc_21 ← (do let __k_sc_20 ← (do let __k_sc_19 ← (do let __k_sc_18 ← (if (key == "INT.eq") then pure true else (pure (key == "INT.ne"))); if __k_sc_18 then pure true else (pure (key == "INT.lt"))); if __k_sc_19 then pure true else (pure (key == "INT.le"))); if __k_sc_20 then pure true else (pure (key == "INT.gt"))); if __k_sc_21 then pure true else (pure (key == "INT.ge"))); if __k_if_22 then (pure (Option.some ([INT, INT], BOOL))) else (if (key == "BOOL.not") then (pure (Option.some ([BOOL], BOOL))) else (do let __k_if_29 ← (do let __k_sc_28 ← (do let __k_sc_27 ← (do let __k_sc_26 ← (do let __k_sc_25 ← (do let __k_sc_24 ← (do let __k_sc_23 ← (if (key == "BOOL.and") then pure true else (pure (key == "BOOL.andThen"))); if __k_sc_23 then pure true else (pure (key == "BOOL.or"))); if __k_sc_24 then pure true else (pure (key == "BOOL.orElse"))); if __k_sc_25 then pure true else (pure (key == "BOOL.xor"))); if __k_sc_26 then pure true else (pure (key == "BOOL.implies"))); if __k_sc_27 then pure true else (pure (key == "BOOL.eq"))); if __k_sc_28 then pure true else (pure (key == "BOOL.ne"))); if __k_if_29 then (pure (Option.some ([BOOL, BOOL], BOOL))) else (do let __k_if_30 ← (if (key == "KEQUAL.eq") then pure true else (pure (key == "KEQUAL.ne"))); if __k_if_30 then (pure (Option.some ([SORT_K, SORT_K], BOOL))) else (pure Option.none)))))))) : Id (Option ((List String) × String)))
@[expose] def __kayo_fn_hook_signature (key : String) : (Option ((List String) × String)) :=
  (match (__kayo_fn_int_signature key) with | (Option.some s) => (Option.some s) | Option.none => (match (__kayo_fn_text_signature key) with | (Option.some s) => (Option.some s) | Option.none => (__kayo_fn_bytes_signature key)))
def __kayo_fn_sort_is (sort_hooks : (KayoMap String String)) (s : KoreSort) (want : String) : Bool :=
  Id.run ((if (want == SORT_K) then (pure (s == (KoreSort.App SORT_K ([] : List KoreSort)))) else (do let __k_if_0 ← (if (want == ENDIANNESS) then pure true else (pure (want == SIGNEDNESS))); if __k_if_0 then (match s with | (KoreSort.App n []) => (pure (!(KayoMap.contains sort_hooks n))) | _ => (pure false)) else (pure (__kayo_fn_domain_is sort_hooks s want)))) : Id Bool)
@[expose] section
inductive kayo_sorts_areIn where
  | call_sorts_are (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String))
inductive kayo_sorts_areOut where
  | ret_sorts_are : Bool → kayo_sorts_areOut
abbrev __kayo_req_sorts_are {ε : Type} (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String)) : KayoBody kayo_sorts_areIn kayo_sorts_areOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_sorts_are sort_hooks ss ws)) fun
    | .ret_sorts_are v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_sorts_are (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String)) : KayoBody kayo_sorts_areIn kayo_sorts_areOut Empty Bool :=
  (let __k_scrut_0 := (ss, ws); (match __k_scrut_0 with | ([], []) => (pure true) | ((s :: sr), (w :: wr)) => (if (__kayo_fn_sort_is sort_hooks s w) then ((__kayo_req_sorts_are sort_hooks sr wr)) else pure false) | _ => (pure false)))
def kayo_sorts_are_body : kayo_sorts_areIn → KayoBody kayo_sorts_areIn kayo_sorts_areOut Empty kayo_sorts_areOut
  | .call_sorts_are sort_hooks ss ws => do let v ← __kayo_body_sorts_are sort_hooks ss ws; pure (.ret_sorts_are v)
def kayo_sorts_are_step (r : kayo_sorts_areIn → Outcome kayo_sorts_areOut) (s : kayo_sorts_areIn) := (kayo_sorts_are_body s).run r
theorem kayo_sorts_are_fuel_mono : FuelMono (runFuel kayo_sorts_are_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_sorts_are_body)
def __kayo_fn_sorts_are_fuel (fuel : Nat) (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String)) : Outcome Bool := do
  match ← runFuel kayo_sorts_are_step fuel (.call_sorts_are sort_hooks ss ws) with
  | .ret_sorts_are v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sorts_are := @__kayo_fn_sorts_are_fuel
def __kayo_fn_sorts_are (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String)) : Outcome Bool := __kayo_fn_sorts_are_fuel defaultFuel sort_hooks ss ws
end
@[expose] def __kayo_fn_signature_passes (sort_hooks : (KayoMap String String)) (info : SymInfo) (key : String) : Outcome Bool :=
  ((let __k_scrut_0 := (info, (__kayo_fn_hook_signature key)); (match __k_scrut_0 with | ((SymInfo.Sym [] args r), (Option.some (ws, w))) => (if (__kayo_fn_sort_is sort_hooks r w) then (KayoBody.lift (__kayo_fn_sorts_are sort_hooks args ws)) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_enum_sorts_namedIn where
  | call_enum_sorts_named (ws : (List String)) (args : (List KoreSort))
inductive kayo_enum_sorts_namedOut where
  | ret_enum_sorts_named : Bool → kayo_enum_sorts_namedOut
abbrev __kayo_req_enum_sorts_named {ε : Type} (ws : (List String)) (args : (List KoreSort)) : KayoBody kayo_enum_sorts_namedIn kayo_enum_sorts_namedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_enum_sorts_named ws args)) fun
    | .ret_enum_sorts_named v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_enum_sorts_named (ws : (List String)) (args : (List KoreSort)) : KayoBody kayo_enum_sorts_namedIn kayo_enum_sorts_namedOut Empty Bool :=
  (let __k_scrut_0 := (ws, args); (match __k_scrut_0 with | ((w :: wr), (s :: sr)) => (do let __k_sc_1 ← (if (w == ENDIANNESS) then (pure (s == (KoreSort.App "SortEndianness" ([] : List KoreSort)))) else (if (w == SIGNEDNESS) then (pure (s == (KoreSort.App "SortSignedness" ([] : List KoreSort)))) else (pure true))); if __k_sc_1 then ((__kayo_req_enum_sorts_named wr sr)) else pure false) | _ => (pure true)))
def kayo_enum_sorts_named_body : kayo_enum_sorts_namedIn → KayoBody kayo_enum_sorts_namedIn kayo_enum_sorts_namedOut Empty kayo_enum_sorts_namedOut
  | .call_enum_sorts_named ws args => do let v ← __kayo_body_enum_sorts_named ws args; pure (.ret_enum_sorts_named v)
def kayo_enum_sorts_named_step (r : kayo_enum_sorts_namedIn → Outcome kayo_enum_sorts_namedOut) (s : kayo_enum_sorts_namedIn) := (kayo_enum_sorts_named_body s).run r
theorem kayo_enum_sorts_named_fuel_mono : FuelMono (runFuel kayo_enum_sorts_named_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_enum_sorts_named_body)
def __kayo_fn_enum_sorts_named_fuel (fuel : Nat) (ws : (List String)) (args : (List KoreSort)) : Outcome Bool := do
  match ← runFuel kayo_enum_sorts_named_step fuel (.call_enum_sorts_named ws args) with
  | .ret_enum_sorts_named v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_enum_sorts_named := @__kayo_fn_enum_sorts_named_fuel
def __kayo_fn_enum_sorts_named (ws : (List String)) (args : (List KoreSort)) : Outcome Bool := __kayo_fn_enum_sorts_named_fuel defaultFuel ws args
end
@[expose] def __kayo_fn_off_enum_sorts (key : String) (args : (List KoreSort)) : Outcome Bool :=
  ((let __k_scrut_0 := (__kayo_fn_hook_signature key); (match __k_scrut_0 with | (Option.some (ws, _)) => (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_enum_sorts_named ws args)); pure (!__k_nb_1)) | Option.none => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_answer_result (r : KoreSort) (a : Answer) : KayoRes HookResult :=
  (match a with | (Answer.Val v) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_encode r v)); pure (HookResult.Value __k_ca_0)) | (Answer.NoValue ) => (pure HookResult.Undefined) | (Answer.Past ) => (pure HookResult.Past) | (Answer.Ticket t) => (pure (HookResult.Unsupported t)) | (Answer.Choice p _) => (pure (HookResult.Unsupported (KayoConcat.kConcat "reading:" p))))
def __kayo_fn_family (key : String) (vs : (List HVal)) : Outcome (Option Answer) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_int_family key vs)); (match __k_scrut_0 with | (Option.some a) => (pure (Option.some a)) | Option.none => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_text_family key vs)); (match __k_scrut_1 with | (Option.some a) => (pure (Option.some a)) | Option.none => (KayoBody.lift (__kayo_fn_bytes_family key vs)))))) : KayoBody Unit Unit Empty (Option Answer)).run (fun _ => .timeout)
@[expose] def __kayo_fn_read_arg (sort_hooks : (KayoMap String String)) (p : KorePattern) : Outcome Arg :=
  ((match p with | (KorePattern.Dv s raw) => (let __k_scrut_0 := (__kayo_fn_sort_domain sort_hooks s); (match __k_scrut_0 with | (Option.some d) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_literal_of d raw)); (match __k_scrut_1 with | (Option.some v) => (pure (Arg.Read v)) | Option.none => (pure Arg.Held))) | Option.none => (pure Arg.Held))) | _ => (pure Arg.NoDv)) : KayoBody Unit Unit Empty Arg).run (fun _ => .timeout)
@[expose] def __kayo_fn_enum_keyword (f : String) : String :=
  (match f with | "LbllittleEndianBytes" => "littleEndianBytes" | "LblbigEndianBytes" => "bigEndianBytes" | "LblsignedBytes" => "signedBytes" | "LblunsignedBytes" => "unsignedBytes" | _ => "")
@[expose] def __kayo_fn_read_enum (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (p : KorePattern) : Arg :=
  Id.run ((match p with | (KorePattern.App (KoreApp.App f [] [])) => (do let __k_if_0 ← (if (KayoSet.contains funcs f) then pure true else (pure (KayoMap.contains hooks f))); if __k_if_0 then (pure Arg.NoDv) else (pure (Arg.Read (HVal.E (__kayo_fn_enum_keyword f))))) | _ => (pure Arg.NoDv)) : Id Arg)
@[expose] section
inductive kayo_read_typedIn where
  | call_read_typed (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern))
inductive kayo_read_typedOut where
  | ret_read_typed : (List Arg) → kayo_read_typedOut
abbrev __kayo_req_read_typed {ε : Type} (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) : KayoBody kayo_read_typedIn kayo_read_typedOut ε (List Arg) :=
  KayoBody.bind (KayoBody.request (.call_read_typed funcs hooks sort_hooks ws ps)) fun
    | .ret_read_typed v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_read_typed (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) : KayoBody kayo_read_typedIn kayo_read_typedOut Empty (List Arg) :=
  (let __k_scrut_0 := (ws, ps); (match __k_scrut_0 with | ((w :: wr), (p :: pr)) => (do let __k_a_3 ← (do let __k_el_2 ← (do let __k_if_1 ← (if (w == ENDIANNESS) then pure true else (pure (w == SIGNEDNESS))); if __k_if_1 then (pure (__kayo_fn_read_enum funcs hooks p)) else (KayoBody.lift (__kayo_fn_read_arg sort_hooks p))); pure [__k_el_2]); let __k_b_4 ← ((__kayo_req_read_typed funcs hooks sort_hooks wr pr)); pure (__k_a_3 ++ __k_b_4)) | _ => (pure ([] : List Arg))))
def kayo_read_typed_body : kayo_read_typedIn → KayoBody kayo_read_typedIn kayo_read_typedOut Empty kayo_read_typedOut
  | .call_read_typed funcs hooks sort_hooks ws ps => do let v ← __kayo_body_read_typed funcs hooks sort_hooks ws ps; pure (.ret_read_typed v)
def kayo_read_typed_step (r : kayo_read_typedIn → Outcome kayo_read_typedOut) (s : kayo_read_typedIn) := (kayo_read_typed_body s).run r
theorem kayo_read_typed_fuel_mono : FuelMono (runFuel kayo_read_typed_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_read_typed_body)
def __kayo_fn_read_typed_fuel (fuel : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) : Outcome (List Arg) := do
  match ← runFuel kayo_read_typed_step fuel (.call_read_typed funcs hooks sort_hooks ws ps) with
  | .ret_read_typed v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_read_typed := @__kayo_fn_read_typed_fuel
def __kayo_fn_read_typed (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) : Outcome (List Arg) := __kayo_fn_read_typed_fuel defaultFuel funcs hooks sort_hooks ws ps
end
@[expose] section
inductive kayo_settleIn where
  | call_settle (readings : (KayoMap String String)) (a : Answer)
inductive kayo_settleOut where
  | ret_settle : Answer → kayo_settleOut
abbrev __kayo_req_settle {ε : Type} (readings : (KayoMap String String)) (a : Answer) : KayoBody kayo_settleIn kayo_settleOut ε Answer :=
  KayoBody.bind (KayoBody.request (.call_settle readings a)) fun
    | .ret_settle v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settle (readings : (KayoMap String String)) (a : Answer) : KayoBody kayo_settleIn kayo_settleOut Empty Answer :=
  (match a with | (Answer.Choice param alts) => (let __k_scrut_0 := (KayoMap.get readings param); (match __k_scrut_0 with | (Option.some r) => (do let __k_scrut_7 ← (do let __k_fl_1 ← (pure alts); let __k_fi_2 ← (pure Option.none); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let name := __k_p1_5; (let v := __k_p2_6; (match acc with | (Option.some _) => (pure acc) | Option.none => (if (name == r) then (pure (Option.some v)) else (pure Option.none))))))))) __k_fi_2); (match __k_scrut_7 with | (Option.some v) => ((__kayo_req_settle readings v)) | Option.none => (do let __k_if_8 ← (if (r == "no-value") then pure true else (pure (r == "letter"))); if __k_if_8 then (pure Answer.NoValue) else (pure (Answer.Ticket (KayoConcat.kConcat "reading:" param)))))) | Option.none => (pure (Answer.Ticket (KayoConcat.kConcat "reading:" param))))) | _ => (pure a))
def kayo_settle_body : kayo_settleIn → KayoBody kayo_settleIn kayo_settleOut Empty kayo_settleOut
  | .call_settle readings a => do let v ← __kayo_body_settle readings a; pure (.ret_settle v)
def kayo_settle_step (r : kayo_settleIn → Outcome kayo_settleOut) (s : kayo_settleIn) := (kayo_settle_body s).run r
theorem kayo_settle_fuel_mono : FuelMono (runFuel kayo_settle_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settle_body)
def __kayo_fn_settle_fuel (fuel : Nat) (readings : (KayoMap String String)) (a : Answer) : Outcome Answer := do
  match ← runFuel kayo_settle_step fuel (.call_settle readings a) with
  | .ret_settle v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle := @__kayo_fn_settle_fuel
def __kayo_fn_settle (readings : (KayoMap String String)) (a : Answer) : Outcome Answer := __kayo_fn_settle_fuel defaultFuel readings a
end
@[expose] section
inductive kayo_silent_enumIn where
  | call_silent_enum (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern))
inductive kayo_silent_enumOut where
  | ret_silent_enum : Bool → kayo_silent_enumOut
abbrev __kayo_req_silent_enum {ε : Type} (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) : KayoBody kayo_silent_enumIn kayo_silent_enumOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_silent_enum funcs hooks ws ps)) fun
    | .ret_silent_enum v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_silent_enum (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) : KayoBody kayo_silent_enumIn kayo_silent_enumOut Empty Bool :=
  (let __k_scrut_0 := (ws, ps); (match __k_scrut_0 with | ((w :: wr), (p :: pr)) => (do let __k_sc_2 ← (do let __k_sc_1 ← (if (w == ENDIANNESS) then pure true else (pure (w == SIGNEDNESS))); if __k_sc_1 then (match p with | (KorePattern.App (KoreApp.App f [] [])) => (if (KayoSet.contains funcs f) then (pure (!(KayoMap.contains hooks f))) else pure false) | _ => (pure false)) else pure false); if __k_sc_2 then pure true else ((__kayo_req_silent_enum funcs hooks wr pr))) | _ => (pure false)))
def kayo_silent_enum_body : kayo_silent_enumIn → KayoBody kayo_silent_enumIn kayo_silent_enumOut Empty kayo_silent_enumOut
  | .call_silent_enum funcs hooks ws ps => do let v ← __kayo_body_silent_enum funcs hooks ws ps; pure (.ret_silent_enum v)
def kayo_silent_enum_step (r : kayo_silent_enumIn → Outcome kayo_silent_enumOut) (s : kayo_silent_enumIn) := (kayo_silent_enum_body s).run r
theorem kayo_silent_enum_fuel_mono : FuelMono (runFuel kayo_silent_enum_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_silent_enum_body)
def __kayo_fn_silent_enum_fuel (fuel : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_silent_enum_step fuel (.call_silent_enum funcs hooks ws ps) with
  | .ret_silent_enum v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_silent_enum := @__kayo_fn_silent_enum_fuel
def __kayo_fn_silent_enum (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) : Outcome Bool := __kayo_fn_silent_enum_fuel defaultFuel funcs hooks ws ps
end
@[expose] def __kayo_fn_call_hook (syms : (KayoMap String SymInfo)) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (readings : (KayoMap String String)) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome HookResult :=
  ((let __k_scrut_0 := ((KayoMap.get syms f), (__kayo_fn_hook_signature key)); (match __k_scrut_0 with | ((Option.some info), (Option.some (ws, _))) => (do let __k_if_2 ← (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_signature_passes sort_hooks info key)); pure (!__k_nb_1)); if __k_if_2 then (pure (HookResult.Unsupported "hook")) else (do let __k_lv_3 ← (pure info); (match __k_lv_3 with | SymInfo.Sym __k_cv_20 __k_cv_21 __k_cv_22 => (let ps := __k_cv_20; (let res := __k_cv_22; (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss res)); (let r := __k_lv_4; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_read_typed funcs hooks sort_hooks ws args)); (let reads := __k_lv_5; (do let __k_if_8 ← (do let __k_fl_6 ← (pure reads); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc a => (if acc then pure true else (pure (a == Arg.NoDv)))) __k_fi_7); if __k_if_8 then (do let __k_ca_10 ← (do let __k_if_9 ← (KayoBody.lift (__kayo_fn_silent_enum funcs hooks ws args)); if __k_if_9 then (pure "bytes-enum") else (if (key == "INT.add") then (pure "add-arg") else (pure "hook-arg"))); pure (HookResult.Unsupported __k_ca_10)) else (do let __k_if_13 ← (do let __k_fl_11 ← (pure reads); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun acc a => (if acc then pure true else (pure (a == Arg.Held)))) __k_fi_12); if __k_if_13 then (pure HookResult.Held) else (do let __k_lv_17 ← (do let __k_fl_14 ← (pure reads); kayoFilterMapGather (β := HVal) __k_fl_14 (fun __fold_el_1 => (let a := __fold_el_1; (match a with | (Arg.Read v) => (pure (Option.some v)) | _ => (pure Option.none))))); (let vs := __k_lv_17; (do let __k_scrut_18 ← (KayoBody.lift (__kayo_fn_family key vs)); (match __k_scrut_18 with | (Option.some a) => (do let __k_arg_19 ← (KayoBody.lift (__kayo_fn_settle readings a)); KayoLift.kLift (__kayo_fn_answer_result r __k_arg_19)) | Option.none => (pure (HookResult.Unsupported "hook"))))))))))))))))) | _ => (pure HookResult.Unimplemented))) : KayoBody Unit Unit Empty HookResult).run (fun _ => .timeout)
@[expose] def __kayo_fn_codes_dv (sort_hooks : (KayoMap String String)) (p : KorePattern) (domain : String) : Outcome (Option (List Int)) :=
  ((match p with | (KorePattern.Dv s raw) => (if (__kayo_fn_domain_is sort_hooks s domain) then (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); pure (Option.some __k_arg_0)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option (List Int))).run (fun _ => .timeout)

end KayoSpec
