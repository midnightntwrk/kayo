module
public import Spec.UsefulnessDecls
public import Spec.UsefulnessCmp
public import Spec.UsefulnessCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Helpers
public import Spec.Verify

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_add_binder (alts : (List (MPat × ((List String) × Bool)))) (x : String) : KayoRes (List (MPat × ((List String) × Bool))) :=
  (match alts with | [] => (pure ([] : List (MPat × ((List String) × Bool)))) | ((p, (bs, op)) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_add_binder rest x)); pure ([(p, (([x] ++ bs), op))] ++ __k_b_0)))
def __kayo_fn_add_field_names (fs : (List (String × MPat))) (acc : (KayoMap String Bool)) : KayoRes (KayoMap String Bool) :=
  (match fs with | [] => (pure acc) | ((f, _) :: rest) => (KayoLift.kLift (__kayo_fn_add_field_names rest (KayoMap.insert acc f true))))
def __kayo_fn_all_rec_heads (hs : (List String)) : KayoRes Bool :=
  (match hs with | [] => (pure true) | (h :: rest) => (if (kayoStrStartsWith h "%") then (KayoLift.kLift (__kayo_fn_all_rec_heads rest)) else pure false))
def __kayo_fn_bool_map_keys (es : (List (String × Bool))) : KayoRes (List String) :=
  (match es with | [] => (pure ([] : List String)) | ((k, _) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_bool_map_keys rest)); pure ([k] ++ __k_b_0)))
def __kayo_fn_ctor_arity (c : String) (rows : (List ((List MPat) × Bool))) (best : UInt64) : KayoRes UInt64 :=
  (match rows with | [] => (pure best) | ((((MPat.Ctor c2 args) :: _), _) :: rest) => (let n := (UInt64.ofNat (args).length); (do let __k_arg_2 ← (do let __k_if_1 ← (if (c2 == c) then (pure (decide (n > best))) else pure false); if __k_if_1 then (pure n) else (pure best)); KayoLift.kLift (__kayo_fn_ctor_arity c rest __k_arg_2))) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_ctor_arity c rest best)))
def __kayo_fn_rec_compatible (row_key : String) (head : String) : Bool :=
  Id.run ((if (head == (KayoConcat.kConcat "%" row_key)) then pure true else (if (row_key == "{}") then (pure (head != "%{}")) else pure false)) : Id Bool)
def __kayo_fn_rec_field_names (head : String) (rows : (List ((List MPat) × Bool))) (acc : (KayoMap String Bool)) : KayoRes (KayoMap String Bool) :=
  (match rows with | [] => (pure acc) | ((((MPat.Rec k fs) :: _), _) :: rest) => (do let __k_arg_0 ← (if (__kayo_fn_rec_compatible k head) then (KayoLift.kLift (__kayo_fn_add_field_names fs acc)) else (pure acc)); KayoLift.kLift (__kayo_fn_rec_field_names head rest __k_arg_0)) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_rec_field_names head rest acc)))
def __kayo_fn_head_arity_names (h : String) (rows : (List ((List MPat) × Bool))) : KayoRes (UInt64 × (List String)) :=
  (if (kayoStrStartsWith h "%") then (do let __k_lv_2 ← (do let __k_arg_1 ← (do let __k_m_0 ← (KayoLift.kLift (__kayo_fn_rec_field_names h rows (KayoMap.empty : KayoMap String Bool))); pure (__k_m_0).entries); KayoLift.kLift (__kayo_fn_bool_map_keys __k_arg_1)); (let names := __k_lv_2; (pure ((UInt64.ofNat (names).length), names)))) else (do let __k_t1_3 ← (KayoLift.kLift (__kayo_fn_ctor_arity h rows (0 : UInt64))); pure (__k_t1_3, ([] : List String))))
def __kayo_fn_any_unguarded (rows : (List ((List MPat) × Bool))) : KayoRes Bool :=
  (match rows with | [] => (pure false) | ((_, g) :: rest) => (if (!g) then pure true else (KayoLift.kLift (__kayo_fn_any_unguarded rest))))
def __kayo_fn_column_heads (rows : (List ((List MPat) × Bool))) (acc : (List String)) : KayoRes (List String) :=
  (match rows with | [] => (match acc with | ("%{}" :: [h]) | (h :: ["%{}"]) => (if (kayoStrStartsWith h "%") then (pure [h]) else (pure [h, "%{}"])) | other => (pure other)) | ((ps, _) :: rest) => (do let __k_lv_0 ← (match ps with | ((MPat.Ctor c _) :: _) => (pure c) | ((MPat.Rec k _) :: _) => (pure (KayoConcat.kConcat "%" k)) | _ => (pure "")); (let h := __k_lv_0; (do let __k_arg_2 ← (do let __k_if_1 ← (if (h == "") then pure true else (KayoLift.kLift (__kayo_fn_list_contains_str acc h))); if __k_if_1 then (pure acc) else (pure (acc ++ [h]))); KayoLift.kLift (__kayo_fn_column_heads rest __k_arg_2)))))
def __kayo_fn_default_rows (rows : (List ((List MPat) × Bool))) : KayoRes (List ((List MPat) × Bool)) :=
  (match rows with | [] => (pure ([] : List ((List MPat) × Bool))) | ((((MPat.Wild ) :: ps), g) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_default_rows rest)); pure ([(ps, g)] ++ __k_b_0)) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_default_rows rest)))
def __kayo_fn_field_pat_or_wild (fs : (List (String × MPat))) (name : String) : KayoRes MPat :=
  (match fs with | [] => (pure MPat.Wild) | ((f, p) :: rest) => (if (f == name) then (pure p) else (KayoLift.kLift (__kayo_fn_field_pat_or_wild rest name))))
def __kayo_fn_fields_in (fs : (List (String × MPat))) (names : (List String)) : KayoRes (List MPat) :=
  (match names with | [] => (pure ([] : List MPat)) | (n :: rest) => (do let __k_a_1 ← (do let __k_el_0 ← (KayoLift.kLift (__kayo_fn_field_pat_or_wild fs n)); pure [__k_el_0]); let __k_b_2 ← (KayoLift.kLift (__kayo_fn_fields_in fs rest)); pure (__k_a_1 ++ __k_b_2)))
@[expose] section
inductive kayo_wildsIn where
  | call_wilds (n : UInt64)
inductive kayo_wildsOut where
  | ret_wilds : (List MPat) → kayo_wildsOut
abbrev __kayo_req_wilds {ε : Type} (n : UInt64) : KayoBody kayo_wildsIn kayo_wildsOut ε (List MPat) :=
  KayoBody.bind (KayoBody.request (.call_wilds n)) fun
    | .ret_wilds v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_wilds (n : UInt64) : KayoBody kayo_wildsIn kayo_wildsOut Empty (List MPat) :=
  (if (n == (0 : UInt64)) then (pure ([] : List MPat)) else (do let __k_b_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); (__kayo_req_wilds __k_arg_0)); pure ([MPat.Wild] ++ __k_b_1)))
def kayo_wilds_body : kayo_wildsIn → KayoBody kayo_wildsIn kayo_wildsOut Empty kayo_wildsOut
  | .call_wilds n => do let v ← __kayo_body_wilds n; pure (.ret_wilds v)
def kayo_wilds_step (r : kayo_wildsIn → Outcome kayo_wildsOut) (s : kayo_wildsIn) := (kayo_wilds_body s).run r
theorem kayo_wilds_fuel_mono : FuelMono (runFuel kayo_wilds_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_wilds_body)
def __kayo_fn_wilds_fuel (fuel : Nat) (n : UInt64) : Outcome (List MPat) := do
  match ← runFuel kayo_wilds_step fuel (.call_wilds n) with
  | .ret_wilds v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_wilds := @__kayo_fn_wilds_fuel
def __kayo_fn_wilds (n : UInt64) : Outcome (List MPat) := __kayo_fn_wilds_fuel defaultFuel n
end
def __kayo_fn_pad_wilds (args : (List MPat)) (n : UInt64) : Outcome (List MPat) :=
  ((let taken := (kayoListTake args n); (do let __k_b_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub n (UInt64.ofNat (taken).length))); KayoBody.lift (__kayo_fn_wilds __k_arg_1)); pure (taken ++ __k_b_2))) : KayoBody Unit Unit Empty (List MPat)).run (fun _ => .timeout)
@[expose] section
inductive kayo_ctor_enum_nameIn where
  | call_ctor_enum_name (c : String) (i : UInt64) (n : UInt64)
inductive kayo_ctor_enum_nameOut where
  | ret_ctor_enum_name : String → kayo_ctor_enum_nameOut
abbrev __kayo_req_ctor_enum_name {ε : Type} (c : String) (i : UInt64) (n : UInt64) : KayoBody kayo_ctor_enum_nameIn kayo_ctor_enum_nameOut ε String :=
  KayoBody.bind (KayoBody.request (.call_ctor_enum_name c i n)) fun
    | .ret_ctor_enum_name v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ctor_enum_name (c : String) (i : UInt64) (n : UInt64) : KayoBody kayo_ctor_enum_nameIn kayo_ctor_enum_nameOut Empty String :=
  (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (decide (__k_cmp_0 >= n))); if __k_if_1 then (pure "") else (do let __k_if_4 ← (if ((kayoStrByteAt c i) == (Option.some (58 : UInt8))) then (do let __k_cmp_3 ← (do let __k_i_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (kayoStrByteAt c __k_i_2)); pure (__k_cmp_3 == (Option.some (58 : UInt8)))) else pure false); if __k_if_4 then (pure (kayoStrSlice c (0 : UInt64) i)) else (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_ctor_enum_name c __k_arg_5 n))))
def kayo_ctor_enum_name_body : kayo_ctor_enum_nameIn → KayoBody kayo_ctor_enum_nameIn kayo_ctor_enum_nameOut Empty kayo_ctor_enum_nameOut
  | .call_ctor_enum_name c i n => do let v ← __kayo_body_ctor_enum_name c i n; pure (.ret_ctor_enum_name v)
def kayo_ctor_enum_name_step (r : kayo_ctor_enum_nameIn → Outcome kayo_ctor_enum_nameOut) (s : kayo_ctor_enum_nameIn) := (kayo_ctor_enum_name_body s).run r
theorem kayo_ctor_enum_name_fuel_mono : FuelMono (runFuel kayo_ctor_enum_name_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ctor_enum_name_body)
def __kayo_fn_ctor_enum_name_fuel (fuel : Nat) (c : String) (i : UInt64) (n : UInt64) : Outcome String := do
  match ← runFuel kayo_ctor_enum_name_step fuel (.call_ctor_enum_name c i n) with
  | .ret_ctor_enum_name v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ctor_enum_name := @__kayo_fn_ctor_enum_name_fuel
def __kayo_fn_ctor_enum_name (c : String) (i : UInt64) (n : UInt64) : Outcome String := __kayo_fn_ctor_enum_name_fuel defaultFuel c i n
end
def __kayo_fn_state_tags (env : VerifyEnv) (n : String) : KayoRes (List String) :=
  (do let __k_fl_0 ← (pure (KayoMap.getOr (env).variants n ([] : List KVariantDecl))); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_4 ← (do let __k_fb_3 ← (KayoLift.kLift (__kayo_fn_variant_tag x)); pure (__k_fb_3).fst); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1)
def __kayo_fn_ctor_family (c : String) (env : VerifyEnv) : Outcome String :=
  ((do let __k_if_0 ← (if (c == "true") then pure true else (pure (c == "false"))); if __k_if_0 then (pure "bool") else (do let __k_if_1 ← (if (c == "Option::Some") then pure true else (pure (c == "Option::None"))); if __k_if_1 then (pure "option") else (do let __k_if_2 ← (if (c == "Result::Ok") then pure true else (pure (c == "Result::Err"))); if __k_if_2 then (pure "result") else (do let __k_if_3 ← (if (c == "[]") then pure true else (pure (c == "::"))); if __k_if_3 then (pure "list") else (do let __k_if_4 ← (if (c == "()") then pure true else (pure (c == "(,)"))); if __k_if_4 then (pure "single") else (if (kayoStrStartsWith c "#lit:") then (pure "lit") else (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_ctor_enum_name c (0 : UInt64) (UInt64.ofNat (c).utf8ByteSize))); (let en := __k_lv_5; (do let __k_if_8 ← (do let __k_cmp_7 ← (do let __k_l_6 ← (KayoLift.kLift (__kayo_fn_state_tags env en)); pure (UInt64.ofNat (__k_l_6).length)); pure (decide (__k_cmp_7 > (0 : UInt64)))); if __k_if_8 then (pure (KayoConcat.kConcat "enum:" en)) else (pure "unknown")))))))))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_prefix_ctors (en : String) (vs : (List String)) : KayoRes (List String) :=
  (match vs with | [] => (pure ([] : List String)) | (v :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_prefix_ctors en rest)); pure ([(KayoConcat.kConcat (KayoConcat.kConcat en "::") v)] ++ __k_b_0)))
def __kayo_fn_family_ctors (fam : String) (env : VerifyEnv) : KayoRes (List String) :=
  (if (fam == "bool") then (pure ["true", "false"]) else (if (fam == "option") then (pure ["Option::Some", "Option::None"]) else (if (fam == "result") then (pure ["Result::Ok", "Result::Err"]) else (if (fam == "list") then (pure ["[]", "::"]) else (let __k_scrut_0 := (kayoStrStripPrefix fam "enum:"); (match __k_scrut_0 with | (Option.some en) => (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_state_tags env en)); KayoLift.kLift (__kayo_fn_prefix_ctors en __k_arg_1)) | Option.none => (pure ([] : List String))))))))
def __kayo_fn_heads_in_family (hs : (List String)) (fam : String) (env : VerifyEnv) : Outcome Bool :=
  ((match hs with | [] => (pure true) | (h :: rest) => (do let __k_sc_1 ← (if (!(kayoStrStartsWith h "%")) then (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_ctor_family h env)); pure (__k_cmp_0 == fam)) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_heads_in_family rest fam env)) else pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_sig_complete (heads : (List String)) (env : VerifyEnv) : Outcome Bool :=
  ((match heads with | [] => (pure false) | (h :: _) => (if (kayoStrStartsWith h "%") then (KayoLift.kLift (__kayo_fn_all_rec_heads heads)) else (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_ctor_family h env)); (let fam := __k_lv_0; (do let __k_if_2 ← (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_heads_in_family heads fam env)); pure (!__k_nb_1)); if __k_if_2 then (pure false) else (if (fam == "single") then (pure true) else (do let __k_if_3 ← (if (fam == "lit") then pure true else (pure (fam == "unknown"))); if __k_if_3 then (pure false) else (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_family_ctors fam env)); KayoLift.kLift (__kayo_fn_all_listed __k_arg_4 heads))))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_head_args (first : MPat) (head : String) (names : (List String)) : KayoRes (Option (List MPat)) :=
  (match first with | (MPat.Ctor c args) => (if (c == head) then (pure (Option.some args)) else (pure Option.none)) | (MPat.Rec k fs) => (if (__kayo_fn_rec_compatible k head) then (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_fields_in fs names)); pure (Option.some __k_arg_0)) else (pure Option.none)) | (MPat.Wild ) => (pure Option.none))
def __kayo_fn_specialize_pats (ps : (List MPat)) (head : String) (ar : UInt64) (names : (List String)) : Outcome (Option (List MPat)) :=
  ((match ps with | [] => (pure Option.none) | ((MPat.Wild ) :: rest) => (do let __k_arg_1 ← (do let __k_a_0 ← (KayoBody.lift (__kayo_fn_wilds ar)); pure (__k_a_0 ++ rest)); pure (Option.some __k_arg_1)) | (first :: rest) => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_head_args first head names)); (match __k_scrut_2 with | (Option.some args) => (do let __k_arg_4 ← (do let __k_a_3 ← (KayoBody.lift (__kayo_fn_pad_wilds args ar)); pure (__k_a_3 ++ rest)); pure (Option.some __k_arg_4)) | Option.none => (pure Option.none)))) : KayoBody Unit Unit Empty (Option (List MPat))).run (fun _ => .timeout)
def __kayo_fn_specialize_rows (rows : (List ((List MPat) × Bool))) (head : String) (ar : UInt64) (names : (List String)) : Outcome (List ((List MPat) × Bool)) :=
  ((match rows with | [] => (pure ([] : List ((List MPat) × Bool))) | ((ps, g) :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_specialize_pats ps head ar names)); (match __k_scrut_0 with | (Option.some ps2) => (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_specialize_rows rest head ar names)); pure ([(ps2, g)] ++ __k_b_1)) | Option.none => (KayoBody.lift (__kayo_fn_specialize_rows rest head ar names))))) : KayoBody Unit Unit Empty (List ((List MPat) × Bool))).run (fun _ => .timeout)
@[expose] section
inductive kayo_any_head_usefulIn where
  | call_any_head_useful (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : VerifyEnv)
  | call_match_useful (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : VerifyEnv)
inductive kayo_any_head_usefulOut where
  | ret_any_head_useful : Bool → kayo_any_head_usefulOut
  | ret_match_useful : Bool → kayo_any_head_usefulOut
abbrev __kayo_req_any_head_useful {ε : Type} (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : VerifyEnv) : KayoBody kayo_any_head_usefulIn kayo_any_head_usefulOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_any_head_useful hs rows qs env)) fun
    | .ret_any_head_useful v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_useful {ε : Type} (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : VerifyEnv) : KayoBody kayo_any_head_usefulIn kayo_any_head_usefulOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_match_useful rows q env)) fun
    | .ret_match_useful v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_any_head_useful (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : VerifyEnv) : KayoBody kayo_any_head_usefulIn kayo_any_head_usefulOut Empty Bool :=
  (match hs with | [] => (pure false) | (h :: rest) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_head_arity_names h rows)); (let __k_p1_5 := (__k_lv_0).1; let __k_p2_6 := (__k_lv_0).2; (let ar := __k_p1_5; (let names := __k_p2_6; (do let __k_sc_4 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_specialize_rows rows h ar names)); let __k_arg_3 ← (do let __k_a_2 ← (KayoBody.lift (__kayo_fn_wilds ar)); pure (__k_a_2 ++ qs)); (__kayo_req_match_useful __k_arg_1 __k_arg_3 env)); if __k_sc_4 then pure true else ((__kayo_req_any_head_useful rest rows qs env))))))))
def __kayo_body_match_useful (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : VerifyEnv) : KayoBody kayo_any_head_usefulIn kayo_any_head_usefulOut Empty Bool :=
  (match q with | [] => (do let __k_nb_0 ← (KayoLift.kLift (__kayo_fn_any_unguarded rows)); pure (!__k_nb_0)) | ((MPat.Ctor c args) :: qs) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_ctor_arity c rows (0 : UInt64))); (let base := __k_lv_1; (do let __k_lv_2 ← (if (decide ((UInt64.ofNat (args).length) > base)) then (pure (UInt64.ofNat (args).length)) else (pure base)); (let ar := __k_lv_2; (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_specialize_rows rows c ar ([] : List String))); let __k_arg_5 ← (do let __k_a_4 ← (KayoBody.lift (__kayo_fn_pad_wilds args ar)); pure (__k_a_4 ++ qs)); (__kayo_req_match_useful __k_arg_3 __k_arg_5 env)))))) | ((MPat.Rec k fs) :: qs) => (let h := (KayoConcat.kConcat "%" k); (do let __k_lv_10 ← (do let __k_arg_9 ← (do let __k_m_8 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_rec_field_names h rows (KayoMap.empty : KayoMap String Bool))); KayoLift.kLift (__kayo_fn_add_field_names fs __k_arg_7)); pure (__k_m_8).entries); KayoLift.kLift (__kayo_fn_bool_map_keys __k_arg_9)); (let names := __k_lv_10; (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_specialize_rows rows h (UInt64.ofNat (names).length) names)); let __k_arg_13 ← (do let __k_a_12 ← (KayoLift.kLift (__kayo_fn_fields_in fs names)); pure (__k_a_12 ++ qs)); (__kayo_req_match_useful __k_arg_11 __k_arg_13 env))))) | ((MPat.Wild ) :: qs) => (do let __k_lv_14 ← (KayoLift.kLift (__kayo_fn_column_heads rows ([] : List String))); (let hs := __k_lv_14; (do let __k_if_15 ← (KayoBody.lift (__kayo_fn_sig_complete hs env)); if __k_if_15 then ((__kayo_req_any_head_useful hs rows qs env)) else (do let __k_arg_16 ← (KayoLift.kLift (__kayo_fn_default_rows rows)); (__kayo_req_match_useful __k_arg_16 qs env))))))
def kayo_any_head_useful_body : kayo_any_head_usefulIn → KayoBody kayo_any_head_usefulIn kayo_any_head_usefulOut Empty kayo_any_head_usefulOut
  | .call_any_head_useful hs rows qs env => do let v ← __kayo_body_any_head_useful hs rows qs env; pure (.ret_any_head_useful v)
  | .call_match_useful rows q env => do let v ← __kayo_body_match_useful rows q env; pure (.ret_match_useful v)
def kayo_any_head_useful_step (r : kayo_any_head_usefulIn → Outcome kayo_any_head_usefulOut) (s : kayo_any_head_usefulIn) := (kayo_any_head_useful_body s).run r
theorem kayo_any_head_useful_fuel_mono : FuelMono (runFuel kayo_any_head_useful_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_any_head_useful_body)
theorem kayo_any_head_useful_step_eq (__r : kayo_any_head_usefulIn → Outcome kayo_any_head_usefulOut) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : VerifyEnv) :
    kayo_any_head_useful_step __r (.call_any_head_useful hs rows qs env) =
      KayoProg.run (do let v ← __kayo_body_any_head_useful hs rows qs env; pure (.ret_any_head_useful v)) __r := rfl
abbrev kayo_match_usefulIn := kayo_any_head_usefulIn
abbrev kayo_match_usefulOut := kayo_any_head_usefulOut
abbrev kayo_match_useful_step := kayo_any_head_useful_step
theorem kayo_match_useful_fuel_mono : FuelMono (runFuel kayo_match_useful_step) := kayo_any_head_useful_fuel_mono
theorem kayo_match_useful_step_eq (__r : kayo_any_head_usefulIn → Outcome kayo_any_head_usefulOut) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : VerifyEnv) :
    kayo_match_useful_step __r (.call_match_useful rows q env) =
      KayoProg.run (do let v ← __kayo_body_match_useful rows q env; pure (.ret_match_useful v)) __r := rfl
def __kayo_fn_any_head_useful_fuel (fuel : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : VerifyEnv) : Outcome Bool := do
  match ← runFuel kayo_any_head_useful_step fuel (.call_any_head_useful hs rows qs env) with
  | .ret_any_head_useful v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_any_head_useful := @__kayo_fn_any_head_useful_fuel
def __kayo_fn_any_head_useful (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : VerifyEnv) : Outcome Bool := __kayo_fn_any_head_useful_fuel defaultFuel hs rows qs env
def __kayo_fn_match_useful_fuel (fuel : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : VerifyEnv) : Outcome Bool := do
  match ← runFuel kayo_any_head_useful_step fuel (.call_match_useful rows q env) with
  | .ret_match_useful v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_useful := @__kayo_fn_match_useful_fuel
def __kayo_fn_match_useful (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : VerifyEnv) : Outcome Bool := __kayo_fn_match_useful_fuel defaultFuel rows q env
end
def __kayo_fn_repeated (xs : (List String)) : KayoRes Bool :=
  (match xs with | [] => (pure false) | (x :: rest) => (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_list_contains_str rest x)); if __k_sc_0 then pure true else (KayoLift.kLift (__kayo_fn_repeated rest))))
def __kayo_fn_arm_rows (alts : (List (MPat × ((List String) × Bool)))) (guarded : Bool) : KayoRes (List ((List MPat) × Bool)) :=
  (match alts with | [] => (pure ([] : List ((List MPat) × Bool))) | ((p, (bs, op)) :: rest) => (do let __k_a_3 ← (do let __k_el_2 ← (do let __k_t2_1 ← (do let __k_sc_0 ← (if guarded then pure true else (pure op)); if __k_sc_0 then pure true else (KayoLift.kLift (__kayo_fn_repeated bs))); pure ([p], __k_t2_1)); pure [__k_el_2]); let __k_b_4 ← (KayoLift.kLift (__kayo_fn_arm_rows rest guarded)); pure (__k_a_3 ++ __k_b_4)))
@[expose] def __kayo_fn_bit_binders (bs : (List KBitField)) : KayoRes (List String) :=
  (match bs with | [] => (pure ([] : List String)) | ((KBitField.Var x _) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_bit_binders rest)); pure ([x] ++ __k_b_0)) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_bit_binders rest)))
def __kayo_fn_ctor_malts_wrap (name : String) (combos : (List ((List MPat) × ((List String) × Bool)))) : KayoRes (List (MPat × ((List String) × Bool))) :=
  (match combos with | [] => (pure ([] : List (MPat × ((List String) × Bool)))) | ((ps, «meta») :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_ctor_malts_wrap name rest)); pure ([((MPat.Ctor name ps), «meta»)] ++ __k_b_0)))
def __kayo_fn_malts_prefix_one (h : (MPat × ((List String) × Bool))) (tails : (List ((List MPat) × ((List String) × Bool)))) : KayoRes (List ((List MPat) × ((List String) × Bool))) :=
  (match tails with | [] => (pure ([] : List ((List MPat) × ((List String) × Bool)))) | ((ps, (bs, op)) :: rest) => (match h with | (hp, (hbs, hop)) => (do let __k_a_3 ← (do let __k_el_2 ← (do let __k_t2_1 ← (do let __k_t2_0 ← (if hop then pure true else (pure op)); pure ((hbs ++ bs), __k_t2_0)); pure (([hp] ++ ps), __k_t2_1)); pure [__k_el_2]); let __k_b_4 ← (KayoLift.kLift (__kayo_fn_malts_prefix_one h rest)); pure (__k_a_3 ++ __k_b_4))))
def __kayo_fn_malts_prefix_each (heads : (List (MPat × ((List String) × Bool)))) (tails : (List ((List MPat) × ((List String) × Bool)))) : KayoRes (List ((List MPat) × ((List String) × Bool))) :=
  (match heads with | [] => (pure ([] : List ((List MPat) × ((List String) × Bool)))) | (h :: hs) => (do let __k_a_0 ← (KayoLift.kLift (__kayo_fn_malts_prefix_one h tails)); let __k_b_1 ← (KayoLift.kLift (__kayo_fn_malts_prefix_each hs tails)); pure (__k_a_0 ++ __k_b_1)))
def __kayo_fn_malts_product (parts : (List (List (MPat × ((List String) × Bool))))) : KayoRes (List ((List MPat) × ((List String) × Bool))) :=
  (match parts with | [] => (pure [(([] : List MPat), (([] : List String), false))]) | (first :: rest) => (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_malts_product rest)); KayoLift.kLift (__kayo_fn_malts_prefix_each first __k_arg_0)))
def __kayo_fn_ctor_malts (name : String) (parts : (List (List (MPat × ((List String) × Bool))))) : KayoRes (List (MPat × ((List String) × Bool))) :=
  (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_malts_product parts)); KayoLift.kLift (__kayo_fn_ctor_malts_wrap name __k_arg_0))
@[expose] def __kayo_fn_malt (p : MPat) (binders : (List String)) («opaque» : Bool) : (MPat × ((List String) × Bool)) :=
  (p, (binders, «opaque»))
def __kayo_fn_entry_keys (es : (List (String × KPat))) : KayoRes (List String) :=
  (match es with | [] => (pure ([] : List String)) | ((k, _) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_entry_keys rest)); pure ([k] ++ __k_b_0)))
def __kayo_fn_field_pats_by_name (fps : (List KFieldPat)) (acc : (KayoMap String KPat)) : KayoRes (KayoMap String KPat) :=
  (match fps with | [] => (pure acc) | ((KFieldPat.Shorthand f) :: rest) => (do let __k_arg_0 ← (if (KayoMap.contains acc f) then (pure acc) else (pure (KayoMap.insert acc f (KPat.Var f)))); KayoLift.kLift (__kayo_fn_field_pats_by_name rest __k_arg_0)) | ((KFieldPat.Field f p) :: rest) => (do let __k_arg_1 ← (if (KayoMap.contains acc f) then (pure acc) else (pure (KayoMap.insert acc f p))); KayoLift.kLift (__kayo_fn_field_pats_by_name rest __k_arg_1)))
@[expose] section
inductive kayo_zip_fieldsIn where
  | call_zip_fields (names : (List String)) (ps : (List MPat))
inductive kayo_zip_fieldsOut where
  | ret_zip_fields : (List (String × MPat)) → kayo_zip_fieldsOut
abbrev __kayo_req_zip_fields {ε : Type} (names : (List String)) (ps : (List MPat)) : KayoBody kayo_zip_fieldsIn kayo_zip_fieldsOut ε (List (String × MPat)) :=
  KayoBody.bind (KayoBody.request (.call_zip_fields names ps)) fun
    | .ret_zip_fields v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_zip_fields (names : (List String)) (ps : (List MPat)) : KayoBody kayo_zip_fieldsIn kayo_zip_fieldsOut Empty (List (String × MPat)) :=
  (let __k_scrut_0 := (names, ps); (match __k_scrut_0 with | ((n :: ns), (p :: rest)) => (do let __k_b_1 ← ((__kayo_req_zip_fields ns rest)); pure ([(n, p)] ++ __k_b_1)) | _ => (pure ([] : List (String × MPat)))))
def kayo_zip_fields_body : kayo_zip_fieldsIn → KayoBody kayo_zip_fieldsIn kayo_zip_fieldsOut Empty kayo_zip_fieldsOut
  | .call_zip_fields names ps => do let v ← __kayo_body_zip_fields names ps; pure (.ret_zip_fields v)
def kayo_zip_fields_step (r : kayo_zip_fieldsIn → Outcome kayo_zip_fieldsOut) (s : kayo_zip_fieldsIn) := (kayo_zip_fields_body s).run r
theorem kayo_zip_fields_fuel_mono : FuelMono (runFuel kayo_zip_fields_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_zip_fields_body)
def __kayo_fn_zip_fields_fuel (fuel : Nat) (names : (List String)) (ps : (List MPat)) : Outcome (List (String × MPat)) := do
  match ← runFuel kayo_zip_fields_step fuel (.call_zip_fields names ps) with
  | .ret_zip_fields v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_zip_fields := @__kayo_fn_zip_fields_fuel
def __kayo_fn_zip_fields (names : (List String)) (ps : (List MPat)) : Outcome (List (String × MPat)) := __kayo_fn_zip_fields_fuel defaultFuel names ps
end
def __kayo_fn_rec_malts_wrap (key : String) (names : (List String)) (combos : (List ((List MPat) × ((List String) × Bool)))) : Outcome (List (MPat × ((List String) × Bool))) :=
  ((match combos with | [] => (pure ([] : List (MPat × ((List String) × Bool)))) | ((ps, «meta») :: rest) => (do let __k_a_3 ← (do let __k_el_2 ← (do let __k_t1_1 ← (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_zip_fields names ps)); pure (MPat.Rec key __k_ca_0)); pure (__k_t1_1, «meta»)); pure [__k_el_2]); let __k_b_4 ← (KayoBody.lift (__kayo_fn_rec_malts_wrap key names rest)); pure (__k_a_3 ++ __k_b_4))) : KayoBody Unit Unit Empty (List (MPat × ((List String) × Bool)))).run (fun _ => .timeout)
@[expose] section
inductive kayo_entry_pat_maltsIn where
  | call_entry_pat_malts (es : (List (String × KPat)))
  | call_list_malts (es : (List KListPatElem))
  | call_normalize_pat (p : KPat)
  | call_pats_malts (ps : (List KPat))
  | call_rec_malts (key : String) (fps : KFieldPatList)
  | call_tuple_malts (ps : (List KPat))
inductive kayo_entry_pat_maltsOut where
  | ret_entry_pat_malts : (List (List (MPat × ((List String) × Bool)))) → kayo_entry_pat_maltsOut
  | ret_list_malts : (List (MPat × ((List String) × Bool))) → kayo_entry_pat_maltsOut
  | ret_normalize_pat : (List (MPat × ((List String) × Bool))) → kayo_entry_pat_maltsOut
  | ret_pats_malts : (List (List (MPat × ((List String) × Bool)))) → kayo_entry_pat_maltsOut
  | ret_rec_malts : (List (MPat × ((List String) × Bool))) → kayo_entry_pat_maltsOut
  | ret_tuple_malts : (List (MPat × ((List String) × Bool))) → kayo_entry_pat_maltsOut
abbrev __kayo_req_entry_pat_malts {ε : Type} (es : (List (String × KPat))) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut ε (List (List (MPat × ((List String) × Bool)))) :=
  KayoBody.bind (KayoBody.request (.call_entry_pat_malts es)) fun
    | .ret_entry_pat_malts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_list_malts {ε : Type} (es : (List KListPatElem)) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut ε (List (MPat × ((List String) × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_list_malts es)) fun
    | .ret_list_malts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_normalize_pat {ε : Type} (p : KPat) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut ε (List (MPat × ((List String) × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_normalize_pat p)) fun
    | .ret_normalize_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_pats_malts {ε : Type} (ps : (List KPat)) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut ε (List (List (MPat × ((List String) × Bool)))) :=
  KayoBody.bind (KayoBody.request (.call_pats_malts ps)) fun
    | .ret_pats_malts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_rec_malts {ε : Type} (key : String) (fps : KFieldPatList) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut ε (List (MPat × ((List String) × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_rec_malts key fps)) fun
    | .ret_rec_malts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_tuple_malts {ε : Type} (ps : (List KPat)) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut ε (List (MPat × ((List String) × Bool))) :=
  KayoBody.bind (KayoBody.request (.call_tuple_malts ps)) fun
    | .ret_tuple_malts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_entry_pat_malts (es : (List (String × KPat))) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut Empty (List (List (MPat × ((List String) × Bool)))) :=
  (match es with | [] => (pure ([] : List (List (MPat × ((List String) × Bool))))) | ((_, p) :: rest) => (do let __k_a_1 ← (do let __k_el_0 ← ((__kayo_req_normalize_pat p)); pure [__k_el_0]); let __k_b_2 ← ((__kayo_req_entry_pat_malts rest)); pure (__k_a_1 ++ __k_b_2)))
def __kayo_body_list_malts (es : (List KListPatElem)) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut Empty (List (MPat × ((List String) × Bool))) :=
  (match es with | [] => (pure [(__kayo_fn_malt (MPat.Ctor "[]" ([] : List MPat)) ([] : List String) false)]) | [(KListPatElem.RestWild )] => (pure [(__kayo_fn_malt MPat.Wild ([] : List String) false)]) | [(KListPatElem.RestBind x)] => (pure [(__kayo_fn_malt MPat.Wild [x] false)]) | ((KListPatElem.RestWild ) :: (_ :: _)) | ((KListPatElem.RestBind _) :: (_ :: _)) => (pure [(__kayo_fn_malt MPat.Wild ([] : List String) true)]) | ((KListPatElem.Elem p) :: rest) => (do let __k_arg_2 ← (do let __k_el_0 ← ((__kayo_req_normalize_pat p)); let __k_el_1 ← ((__kayo_req_list_malts rest)); pure [__k_el_0, __k_el_1]); KayoLift.kLift (__kayo_fn_ctor_malts "::" __k_arg_2)))
def __kayo_body_normalize_pat (p : KPat) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut Empty (List (MPat × ((List String) × Bool))) :=
  (match p with | (KPat.Wild ) => (pure [(__kayo_fn_malt MPat.Wild ([] : List String) false)]) | (KPat.Var x) => (pure [(__kayo_fn_malt MPat.Wild [x] false)]) | (KPat.At x inner) => (do let __k_arg_0 ← ((__kayo_req_normalize_pat inner)); KayoLift.kLift (__kayo_fn_add_binder __k_arg_0 x)) | (KPat.Or l r) => (do let __k_a_1 ← ((__kayo_req_normalize_pat l)); let __k_b_2 ← ((__kayo_req_normalize_pat r)); pure (__k_a_1 ++ __k_b_2)) | (KPat.IntLit n) => (pure [(__kayo_fn_malt (MPat.Ctor (KayoConcat.kConcat "#lit:i:" (toString (n : Int))) ([] : List MPat)) ([] : List String) false)]) | (KPat.DecLit n) => (pure [(__kayo_fn_malt (MPat.Ctor (KayoConcat.kConcat "#lit:i:" (toString (n : Int))) ([] : List MPat)) ([] : List String) false)]) | (KPat.HexLit h) => (do let __k_el_7 ← (do let __k_arg_6 ← (do let __k_ca_5 ← (do let __k_b_4 ← (do let __k_iv_3 ← (KayoBody.lift (__kayo_fn_hex_integer h)); pure (toString (__k_iv_3 : Int))); pure (KayoConcat.kConcat "#lit:i:" __k_b_4)); pure (MPat.Ctor __k_ca_5 ([] : List MPat))); pure (__kayo_fn_malt __k_arg_6 ([] : List String) false)); pure [__k_el_7]) | (KPat.NegDecLit _) | (KPat.NegHexLit _) | (KPat.NegFloatLit _) => (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_signed_pat p)); (__kayo_req_normalize_pat __k_arg_8)) | (KPat.FloatLit s) => (pure [(__kayo_fn_malt (MPat.Ctor (KayoConcat.kConcat "#lit:f:" s) ([] : List MPat)) ([] : List String) false)]) | (KPat.StrLit s) => (pure [(__kayo_fn_malt (MPat.Ctor (KayoConcat.kConcat "#lit:s:" s) ([] : List MPat)) ([] : List String) false)]) | (KPat.BoolTrue ) => (pure [(__kayo_fn_malt (MPat.Ctor "true" ([] : List MPat)) ([] : List String) false)]) | (KPat.BoolFalse ) => (pure [(__kayo_fn_malt (MPat.Ctor "false" ([] : List MPat)) ([] : List String) false)]) | (KPat.Unit ) => (pure [(__kayo_fn_malt (MPat.Ctor "()" ([] : List MPat)) ([] : List String) false)]) | (KPat.Tuple p1 rest) => ((__kayo_req_tuple_malts ([p1] ++ (__kayo_fn_pat_list_vec rest)))) | (KPat.List es) => ((__kayo_req_list_malts (__kayo_fn_list_pat_elem_list_vec es))) | (KPat.CtorUnit en vn) => (pure [(__kayo_fn_malt (MPat.Ctor (KayoConcat.kConcat (KayoConcat.kConcat en "::") vn) ([] : List MPat)) ([] : List String) false)]) | (KPat.CtorTuple en vn ps) => (do let __k_arg_9 ← ((__kayo_req_pats_malts (__kayo_fn_pat_list_vec ps))); KayoLift.kLift (__kayo_fn_ctor_malts (KayoConcat.kConcat (KayoConcat.kConcat en "::") vn) __k_arg_9)) | (KPat.CtorStruct en vn fps) => (do let __k_arg_11 ← (do let __k_el_10 ← ((__kayo_req_rec_malts (KayoConcat.kConcat (KayoConcat.kConcat en "::") vn) fps)); pure [__k_el_10]); KayoLift.kLift (__kayo_fn_ctor_malts (KayoConcat.kConcat (KayoConcat.kConcat en "::") vn) __k_arg_11)) | (KPat.Struct sn fps) => ((__kayo_req_rec_malts sn fps)) | (KPat.AnonStruct fps) => ((__kayo_req_rec_malts "{}" fps)) | (KPat.Bits bs) => (do let __k_el_13 ← (do let __k_arg_12 ← (KayoLift.kLift (__kayo_fn_bit_binders bs)); pure (__kayo_fn_malt MPat.Wild __k_arg_12 true)); pure [__k_el_13]))
def __kayo_body_pats_malts (ps : (List KPat)) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut Empty (List (List (MPat × ((List String) × Bool)))) :=
  (match ps with | [] => (pure ([] : List (List (MPat × ((List String) × Bool))))) | (p :: rest) => (do let __k_a_1 ← (do let __k_el_0 ← ((__kayo_req_normalize_pat p)); pure [__k_el_0]); let __k_b_2 ← ((__kayo_req_pats_malts rest)); pure (__k_a_1 ++ __k_b_2)))
def __kayo_body_rec_malts (key : String) (fps : KFieldPatList) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut Empty (List (MPat × ((List String) × Bool))) :=
  (do let __k_lv_0 ← (pure (__kayo_fn_field_pat_list_unpack fps)); (let __k_p1_6 := (__k_lv_0).1; let __k_p2_7 := (__k_lv_0).2; (let fp_vec := __k_p1_6; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_field_pats_by_name fp_vec (KayoMap.empty : KayoMap String KPat))); (let by_name := __k_lv_1; (let entries := (by_name).entries; (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_entry_keys entries)); let __k_arg_5 ← (do let __k_arg_4 ← ((__kayo_req_entry_pat_malts entries)); KayoLift.kLift (__kayo_fn_malts_product __k_arg_4)); KayoBody.lift (__kayo_fn_rec_malts_wrap key __k_arg_3 __k_arg_5))))))))
def __kayo_body_tuple_malts (ps : (List KPat)) : KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut Empty (List (MPat × ((List String) × Bool))) :=
  (match ps with | [] => (pure [(__kayo_fn_malt (MPat.Ctor "()" ([] : List MPat)) ([] : List String) false)]) | [p] => ((__kayo_req_normalize_pat p)) | (p :: rest) => (do let __k_arg_2 ← (do let __k_el_0 ← ((__kayo_req_normalize_pat p)); let __k_el_1 ← ((__kayo_req_tuple_malts rest)); pure [__k_el_0, __k_el_1]); KayoLift.kLift (__kayo_fn_ctor_malts "(,)" __k_arg_2)))
def kayo_entry_pat_malts_body : kayo_entry_pat_maltsIn → KayoBody kayo_entry_pat_maltsIn kayo_entry_pat_maltsOut Empty kayo_entry_pat_maltsOut
  | .call_entry_pat_malts es => do let v ← __kayo_body_entry_pat_malts es; pure (.ret_entry_pat_malts v)
  | .call_list_malts es => do let v ← __kayo_body_list_malts es; pure (.ret_list_malts v)
  | .call_normalize_pat p => do let v ← __kayo_body_normalize_pat p; pure (.ret_normalize_pat v)
  | .call_pats_malts ps => do let v ← __kayo_body_pats_malts ps; pure (.ret_pats_malts v)
  | .call_rec_malts key fps => do let v ← __kayo_body_rec_malts key fps; pure (.ret_rec_malts v)
  | .call_tuple_malts ps => do let v ← __kayo_body_tuple_malts ps; pure (.ret_tuple_malts v)
def kayo_entry_pat_malts_step (r : kayo_entry_pat_maltsIn → Outcome kayo_entry_pat_maltsOut) (s : kayo_entry_pat_maltsIn) := (kayo_entry_pat_malts_body s).run r
theorem kayo_entry_pat_malts_fuel_mono : FuelMono (runFuel kayo_entry_pat_malts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_entry_pat_malts_body)
theorem kayo_entry_pat_malts_step_eq (__r : kayo_entry_pat_maltsIn → Outcome kayo_entry_pat_maltsOut) (es : (List (String × KPat))) :
    kayo_entry_pat_malts_step __r (.call_entry_pat_malts es) =
      KayoProg.run (do let v ← __kayo_body_entry_pat_malts es; pure (.ret_entry_pat_malts v)) __r := rfl
abbrev kayo_list_maltsIn := kayo_entry_pat_maltsIn
abbrev kayo_list_maltsOut := kayo_entry_pat_maltsOut
abbrev kayo_list_malts_step := kayo_entry_pat_malts_step
theorem kayo_list_malts_fuel_mono : FuelMono (runFuel kayo_list_malts_step) := kayo_entry_pat_malts_fuel_mono
theorem kayo_list_malts_step_eq (__r : kayo_entry_pat_maltsIn → Outcome kayo_entry_pat_maltsOut) (es : (List KListPatElem)) :
    kayo_list_malts_step __r (.call_list_malts es) =
      KayoProg.run (do let v ← __kayo_body_list_malts es; pure (.ret_list_malts v)) __r := rfl
abbrev kayo_normalize_patIn := kayo_entry_pat_maltsIn
abbrev kayo_normalize_patOut := kayo_entry_pat_maltsOut
abbrev kayo_normalize_pat_step := kayo_entry_pat_malts_step
theorem kayo_normalize_pat_fuel_mono : FuelMono (runFuel kayo_normalize_pat_step) := kayo_entry_pat_malts_fuel_mono
theorem kayo_normalize_pat_step_eq (__r : kayo_entry_pat_maltsIn → Outcome kayo_entry_pat_maltsOut) (p : KPat) :
    kayo_normalize_pat_step __r (.call_normalize_pat p) =
      KayoProg.run (do let v ← __kayo_body_normalize_pat p; pure (.ret_normalize_pat v)) __r := rfl
abbrev kayo_pats_maltsIn := kayo_entry_pat_maltsIn
abbrev kayo_pats_maltsOut := kayo_entry_pat_maltsOut
abbrev kayo_pats_malts_step := kayo_entry_pat_malts_step
theorem kayo_pats_malts_fuel_mono : FuelMono (runFuel kayo_pats_malts_step) := kayo_entry_pat_malts_fuel_mono
theorem kayo_pats_malts_step_eq (__r : kayo_entry_pat_maltsIn → Outcome kayo_entry_pat_maltsOut) (ps : (List KPat)) :
    kayo_pats_malts_step __r (.call_pats_malts ps) =
      KayoProg.run (do let v ← __kayo_body_pats_malts ps; pure (.ret_pats_malts v)) __r := rfl
abbrev kayo_rec_maltsIn := kayo_entry_pat_maltsIn
abbrev kayo_rec_maltsOut := kayo_entry_pat_maltsOut
abbrev kayo_rec_malts_step := kayo_entry_pat_malts_step
theorem kayo_rec_malts_fuel_mono : FuelMono (runFuel kayo_rec_malts_step) := kayo_entry_pat_malts_fuel_mono
theorem kayo_rec_malts_step_eq (__r : kayo_entry_pat_maltsIn → Outcome kayo_entry_pat_maltsOut) (key : String) (fps : KFieldPatList) :
    kayo_rec_malts_step __r (.call_rec_malts key fps) =
      KayoProg.run (do let v ← __kayo_body_rec_malts key fps; pure (.ret_rec_malts v)) __r := rfl
abbrev kayo_tuple_maltsIn := kayo_entry_pat_maltsIn
abbrev kayo_tuple_maltsOut := kayo_entry_pat_maltsOut
abbrev kayo_tuple_malts_step := kayo_entry_pat_malts_step
theorem kayo_tuple_malts_fuel_mono : FuelMono (runFuel kayo_tuple_malts_step) := kayo_entry_pat_malts_fuel_mono
theorem kayo_tuple_malts_step_eq (__r : kayo_entry_pat_maltsIn → Outcome kayo_entry_pat_maltsOut) (ps : (List KPat)) :
    kayo_tuple_malts_step __r (.call_tuple_malts ps) =
      KayoProg.run (do let v ← __kayo_body_tuple_malts ps; pure (.ret_tuple_malts v)) __r := rfl
def __kayo_fn_entry_pat_malts_fuel (fuel : Nat) (es : (List (String × KPat))) : Outcome (List (List (MPat × ((List String) × Bool)))) := do
  match ← runFuel kayo_entry_pat_malts_step fuel (.call_entry_pat_malts es) with
  | .ret_entry_pat_malts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_entry_pat_malts := @__kayo_fn_entry_pat_malts_fuel
def __kayo_fn_entry_pat_malts (es : (List (String × KPat))) : Outcome (List (List (MPat × ((List String) × Bool)))) := __kayo_fn_entry_pat_malts_fuel defaultFuel es
def __kayo_fn_list_malts_fuel (fuel : Nat) (es : (List KListPatElem)) : Outcome (List (MPat × ((List String) × Bool))) := do
  match ← runFuel kayo_entry_pat_malts_step fuel (.call_list_malts es) with
  | .ret_list_malts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_list_malts := @__kayo_fn_list_malts_fuel
def __kayo_fn_list_malts (es : (List KListPatElem)) : Outcome (List (MPat × ((List String) × Bool))) := __kayo_fn_list_malts_fuel defaultFuel es
def __kayo_fn_normalize_pat_fuel (fuel : Nat) (p : KPat) : Outcome (List (MPat × ((List String) × Bool))) := do
  match ← runFuel kayo_entry_pat_malts_step fuel (.call_normalize_pat p) with
  | .ret_normalize_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_normalize_pat := @__kayo_fn_normalize_pat_fuel
def __kayo_fn_normalize_pat (p : KPat) : Outcome (List (MPat × ((List String) × Bool))) := __kayo_fn_normalize_pat_fuel defaultFuel p
def __kayo_fn_pats_malts_fuel (fuel : Nat) (ps : (List KPat)) : Outcome (List (List (MPat × ((List String) × Bool)))) := do
  match ← runFuel kayo_entry_pat_malts_step fuel (.call_pats_malts ps) with
  | .ret_pats_malts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pats_malts := @__kayo_fn_pats_malts_fuel
def __kayo_fn_pats_malts (ps : (List KPat)) : Outcome (List (List (MPat × ((List String) × Bool)))) := __kayo_fn_pats_malts_fuel defaultFuel ps
def __kayo_fn_rec_malts_fuel (fuel : Nat) (key : String) (fps : KFieldPatList) : Outcome (List (MPat × ((List String) × Bool))) := do
  match ← runFuel kayo_entry_pat_malts_step fuel (.call_rec_malts key fps) with
  | .ret_rec_malts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_rec_malts := @__kayo_fn_rec_malts_fuel
def __kayo_fn_rec_malts (key : String) (fps : KFieldPatList) : Outcome (List (MPat × ((List String) × Bool))) := __kayo_fn_rec_malts_fuel defaultFuel key fps
def __kayo_fn_tuple_malts_fuel (fuel : Nat) (ps : (List KPat)) : Outcome (List (MPat × ((List String) × Bool))) := do
  match ← runFuel kayo_entry_pat_malts_step fuel (.call_tuple_malts ps) with
  | .ret_tuple_malts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_tuple_malts := @__kayo_fn_tuple_malts_fuel
def __kayo_fn_tuple_malts (ps : (List KPat)) : Outcome (List (MPat × ((List String) × Bool))) := __kayo_fn_tuple_malts_fuel defaultFuel ps
end
def __kayo_fn_arms_rows (arms : (List (KPat × Bool))) : Outcome (List ((List MPat) × Bool)) :=
  ((match arms with | [] => (pure ([] : List ((List MPat) × Bool))) | ((p, guarded) :: rest) => (do let __k_a_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_normalize_pat p)); KayoLift.kLift (__kayo_fn_arm_rows __k_arg_0 guarded)); let __k_b_2 ← (KayoBody.lift (__kayo_fn_arms_rows rest)); pure (__k_a_1 ++ __k_b_2))) : KayoBody Unit Unit Empty (List ((List MPat) × Bool))).run (fun _ => .timeout)
@[expose] def __kayo_fn_covers (env : VerifyEnv) (arms : (List (KPat × Bool))) : Outcome Bool :=
  ((do let __k_nb_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_arms_rows arms)); KayoBody.lift (__kayo_fn_match_useful __k_arg_0 [MPat.Wild] env)); pure (!__k_nb_1)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)

end KayoSpec
