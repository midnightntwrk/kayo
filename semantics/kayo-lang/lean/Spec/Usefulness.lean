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
def __kayo_fn_repeated (xs : (List String)) : KayoRes Bool :=
  (match xs with | [] => (pure false) | (x :: rest) => (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_list_contains_str rest x)); if __k_sc_0 then pure true else (KayoLift.kLift (__kayo_fn_repeated rest))))
def __kayo_fn_arm_rows (alts : (List (MPat × ((List String) × Bool)))) (guarded : Bool) : KayoRes (List ((List MPat) × Bool)) :=
  (match alts with | [] => (pure ([] : List ((List MPat) × Bool))) | ((p, (bs, op)) :: rest) => (do let __k_a_3 ← (do let __k_el_2 ← (do let __k_t2_1 ← (do let __k_sc_0 ← (if guarded then pure true else (pure op)); if __k_sc_0 then pure true else (KayoLift.kLift (__kayo_fn_repeated bs))); pure ([p], __k_t2_1)); pure [__k_el_2]); let __k_b_4 ← (KayoLift.kLift (__kayo_fn_arm_rows rest guarded)); pure (__k_a_3 ++ __k_b_4)))
def __kayo_fn_add_binder (alts : (List (MPat × ((List String) × Bool)))) (x : String) : KayoRes (List (MPat × ((List String) × Bool))) :=
  (match alts with | [] => (pure ([] : List (MPat × ((List String) × Bool)))) | ((p, (bs, op)) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_add_binder rest x)); pure ([(p, (([x] ++ bs), op))] ++ __k_b_0)))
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
def __kayo_fn_add_field_names (fs : (List (String × MPat))) (acc : (KayoMap String Bool)) : KayoRes (KayoMap String Bool) :=
  (match fs with | [] => (pure acc) | ((f, _) :: rest) => (KayoLift.kLift (__kayo_fn_add_field_names rest (KayoMap.insert acc f true))))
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
def __kayo_fn_field_pat_or_wild (fs : (List (String × MPat))) (name : String) : KayoRes MPat :=
  (match fs with | [] => (pure MPat.Wild) | ((f, p) :: rest) => (if (f == name) then (pure p) else (KayoLift.kLift (__kayo_fn_field_pat_or_wild rest name))))
def __kayo_fn_fields_in (fs : (List (String × MPat))) (names : (List String)) : KayoRes (List MPat) :=
  (match names with | [] => (pure ([] : List MPat)) | (n :: rest) => (do let __k_a_1 ← (do let __k_el_0 ← (KayoLift.kLift (__kayo_fn_field_pat_or_wild fs n)); pure [__k_el_0]); let __k_b_2 ← (KayoLift.kLift (__kayo_fn_fields_in fs rest)); pure (__k_a_1 ++ __k_b_2)))
def __kayo_fn_head_args (first : MPat) (head : String) (names : (List String)) : KayoRes (Option (List MPat)) :=
  (match first with | (MPat.Ctor c args) => (if (c == head) then (pure (Option.some args)) else (pure Option.none)) | (MPat.Rec k fs) => (if (__kayo_fn_rec_compatible k head) then (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_fields_in fs names)); pure (Option.some __k_arg_0)) else (pure Option.none)) | (MPat.Wild ) => (pure Option.none))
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
def __kayo_fn_specialize_pats (ps : (List MPat)) (head : String) (ar : UInt64) (names : (List String)) : Outcome (Option (List MPat)) :=
  ((match ps with | [] => (pure Option.none) | ((MPat.Wild ) :: rest) => (do let __k_arg_1 ← (do let __k_a_0 ← (KayoBody.lift (__kayo_fn_wilds ar)); pure (__k_a_0 ++ rest)); pure (Option.some __k_arg_1)) | (first :: rest) => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_head_args first head names)); (match __k_scrut_2 with | (Option.some args) => (do let __k_arg_4 ← (do let __k_a_3 ← (KayoBody.lift (__kayo_fn_pad_wilds args ar)); pure (__k_a_3 ++ rest)); pure (Option.some __k_arg_4)) | Option.none => (pure Option.none)))) : KayoBody Unit Unit Empty (Option (List MPat))).run (fun _ => .timeout)
def __kayo_fn_specialize_rows (rows : (List ((List MPat) × Bool))) (head : String) (ar : UInt64) (names : (List String)) : Outcome (List ((List MPat) × Bool)) :=
  ((match rows with | [] => (pure ([] : List ((List MPat) × Bool))) | ((ps, g) :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_specialize_pats ps head ar names)); (match __k_scrut_0 with | (Option.some ps2) => (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_specialize_rows rest head ar names)); pure ([(ps2, g)] ++ __k_b_1)) | Option.none => (KayoBody.lift (__kayo_fn_specialize_rows rest head ar names))))) : KayoBody Unit Unit Empty (List ((List MPat) × Bool))).run (fun _ => .timeout)
def __kayo_fn_any_unguarded (rows : (List ((List MPat) × Bool))) : KayoRes Bool :=
  (match rows with | [] => (pure false) | ((_, g) :: rest) => (if (!g) then pure true else (KayoLift.kLift (__kayo_fn_any_unguarded rest))))
def __kayo_fn_column_heads (rows : (List ((List MPat) × Bool))) (acc : (List String)) : KayoRes (List String) :=
  (match rows with | [] => (match acc with | ("%{}" :: [h]) | (h :: ["%{}"]) => (if (kayoStrStartsWith h "%") then (pure [h]) else (pure [h, "%{}"])) | other => (pure other)) | ((ps, _) :: rest) => (do let __k_lv_0 ← (match ps with | ((MPat.Ctor c _) :: _) => (pure c) | ((MPat.Rec k _) :: _) => (pure (KayoConcat.kConcat "%" k)) | _ => (pure "")); (let h := __k_lv_0; (do let __k_arg_2 ← (do let __k_if_1 ← (if (h == "") then pure true else (KayoLift.kLift (__kayo_fn_list_contains_str acc h))); if __k_if_1 then (pure acc) else (pure (acc ++ [h]))); KayoLift.kLift (__kayo_fn_column_heads rest __k_arg_2)))))
def __kayo_fn_default_rows (rows : (List ((List MPat) × Bool))) : KayoRes (List ((List MPat) × Bool)) :=
  (match rows with | [] => (pure ([] : List ((List MPat) × Bool))) | ((((MPat.Wild ) :: ps), g) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_default_rows rest)); pure ([(ps, g)] ++ __k_b_0)) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_default_rows rest)))
def __kayo_fn_all_rec_heads (hs : (List String)) : KayoRes Bool :=
  (match hs with | [] => (pure true) | (h :: rest) => (if (kayoStrStartsWith h "%") then (KayoLift.kLift (__kayo_fn_all_rec_heads rest)) else pure false))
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
@[expose] def __kayo_fn_covers (env : VerifyEnv) (arms : (List (KPat × Bool))) : Outcome Bool :=
  ((do let __k_nb_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_arms_rows arms)); KayoBody.lift (__kayo_fn_match_useful __k_arg_0 [MPat.Wild] env)); pure (!__k_nb_1)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_match_covered (env : VerifyEnv) (e : KExpr) : Outcome Bool :=
  ((match e with | (KExpr.Match _ arms) => (do let __k_arg_4 ← (do let __k_fl_0 ← (pure arms); let __k_fi_1 ← (pure ([] : List (KPat × Bool))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let arm := __fold_el_1; (do let __k_e_3 ← (match arm with | (KMatchArm.Arm p wh _) => (pure (p, (wh != Option.none)))); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); KayoBody.lift (__kayo_fn_covers env __k_arg_4)) | _ => (pure true)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_stmt_expr (st : KStmt) : KayoRes KExpr :=
  (match st with | (KStmt.Let _ _ e) | (KStmt.Requires e) | (KStmt.Emit e) | (KStmt.Discard e) | (KStmt.Expr e) => (pure e))
@[expose] section
inductive kayo_block_partsIn where
  | call_block_parts (b : KBlock)
inductive kayo_block_partsOut where
  | ret_block_parts : (List KExpr) → kayo_block_partsOut
abbrev __kayo_req_block_parts {ε : Type} (b : KBlock) : KayoBody kayo_block_partsIn kayo_block_partsOut ε (List KExpr) :=
  KayoBody.bind (KayoBody.request (.call_block_parts b)) fun
    | .ret_block_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_block_parts (b : KBlock) : KayoBody kayo_block_partsIn kayo_block_partsOut Empty (List KExpr) :=
  (match b with | (KBlock.Empty ) => (pure ([] : List KExpr)) | (KBlock.Tail e) => (pure [e]) | (KBlock.ExprSeq e rest) => (do let __k_b_0 ← ((__kayo_req_block_parts rest)); pure (KayoConcat.kConcat [e] __k_b_0)) | (KBlock.StmtSeq st rest) => (do let __k_a_2 ← (do let __k_el_1 ← (KayoLift.kLift (__kayo_fn_stmt_expr st)); pure [__k_el_1]); let __k_b_3 ← ((__kayo_req_block_parts rest)); pure (KayoConcat.kConcat __k_a_2 __k_b_3)))
def kayo_block_parts_body : kayo_block_partsIn → KayoBody kayo_block_partsIn kayo_block_partsOut Empty kayo_block_partsOut
  | .call_block_parts b => do let v ← __kayo_body_block_parts b; pure (.ret_block_parts v)
def kayo_block_parts_step (r : kayo_block_partsIn → Outcome kayo_block_partsOut) (s : kayo_block_partsIn) := (kayo_block_parts_body s).run r
theorem kayo_block_parts_fuel_mono : FuelMono (runFuel kayo_block_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_block_parts_body)
def __kayo_fn_block_parts_fuel (fuel : Nat) (b : KBlock) : Outcome (List KExpr) := do
  match ← runFuel kayo_block_parts_step fuel (.call_block_parts b) with
  | .ret_block_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_block_parts := @__kayo_fn_block_parts_fuel
def __kayo_fn_block_parts (b : KBlock) : Outcome (List KExpr) := __kayo_fn_block_parts_fuel defaultFuel b
end
def __kayo_fn_init_parts (fs : (List KFieldInit)) : KayoRes (List KExpr) :=
  (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_scrut_3 ← (match f with | (KFieldInit.Shorthand _) => (pure Option.none) | (KFieldInit.Init _ e) | (KFieldInit.Spread e) => (pure (Option.some e))); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1)
def __kayo_fn_opt_block_parts (b : (Option KBlock)) : Outcome (List KExpr) :=
  ((match b with | (Option.some c) => (KayoBody.lift (__kayo_fn_block_parts c)) | Option.none => (pure ([] : List KExpr))) : KayoBody Unit Unit Empty (List KExpr)).run (fun _ => .timeout)
@[expose] def __kayo_fn_parts (e : KExpr) : Outcome (List KExpr) :=
  ((match e with | (KExpr.Block b) => (KayoBody.lift (__kayo_fn_block_parts b)) | (KExpr.Tuple a es) => (pure (KayoConcat.kConcat [a] es)) | (KExpr.List es) => (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← (match x with | (KListElem.Expr a) | (KListElem.Spread a) => (pure a)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) | (KExpr.StructLit _ fs) | (KExpr.QualStruct _ _ fs) | (KExpr.MachineInit _ fs) | (KExpr.MachineRun _ fs) => (KayoLift.kLift (__kayo_fn_init_parts fs)) | (KExpr.Call _ es) | (KExpr.QualCall _ _ es) => (pure es) | (KExpr.Inst _ a) | (KExpr.Field a _) | (KExpr.Index a _) | (KExpr.Try a) | (KExpr.HandleEffect a _) | (KExpr.IsPat a _) | (KExpr.Neg a) | (KExpr.Not a) | (KExpr.Lambda _ a) | (KExpr.Forall _ _ a) | (KExpr.Exists _ _ a) => (pure [a]) | (KExpr.MethodCall a _ es) => (pure (KayoConcat.kConcat [a] es)) | (KExpr.Handle a arms) => (do let __k_b_8 ← (do let __k_fl_4 ← (pure arms); let __k_fi_5 ← (pure ([] : List KExpr)); __k_fl_4.foldlM (fun __fold_acc_2 __fold_el_3 => (let arm := __fold_el_3; (do let __k_e_7 ← (match arm with | (KHandleArm.Arm _ (KExpr.Call _ [x])) | (KHandleArm.Arm _ x) => (pure x)); pure (__fold_acc_2 ++ [__k_e_7])))) __k_fi_5); pure (KayoConcat.kConcat [a] __k_b_8)) | (KExpr.Mul a b) | (KExpr.Div a b) | (KExpr.Rem a b) | (KExpr.Add a b) | (KExpr.Sub a b) | (KExpr.Concat a b) | (KExpr.Shl a b) | (KExpr.Shr a b) | (KExpr.BitAnd a b) | (KExpr.BitXor a b) | (KExpr.BitOr a b) | (KExpr.Eq a b) | (KExpr.Ne a b) | (KExpr.Lt a b) | (KExpr.Le a b) | (KExpr.Gt a b) | (KExpr.Ge a b) | (KExpr.And a b) | (KExpr.Or a b) | (KExpr.Implies a b) => (pure [a, b]) | (KExpr.If (KCondExpr.Wrap c) b el) => (do let __k_a_10 ← (do let __k_b_9 ← (KayoBody.lift (__kayo_fn_block_parts b)); pure (KayoConcat.kConcat [c] __k_b_9)); let __k_b_11 ← (match el with | (Option.some x) => (pure [x]) | Option.none => (pure ([] : List KExpr))); pure (KayoConcat.kConcat __k_a_10 __k_b_11)) | (KExpr.Match (KCondExpr.Wrap a) arms) => (do let __k_fl_12 ← (pure arms); let __k_fi_13 ← (pure [a]); __k_fl_12.foldlM (fun acc arm => (match arm with | (KMatchArm.Arm _ wh x) => (do let __k_a_15 ← (do let __k_b_14 ← (KayoBody.lift (__kayo_fn_opt_block_parts wh)); pure (KayoConcat.kConcat acc __k_b_14)); pure (KayoConcat.kConcat __k_a_15 [x])))) __k_fi_13) | (KExpr.Let _ _ a b) => (pure [a, b]) | _ => (pure ([] : List KExpr))) : KayoBody Unit Unit Empty (List KExpr)).run (fun _ => .timeout)
@[expose] section
inductive kayo_exprs_coveredIn where
  | call_exprs_covered (env : VerifyEnv) (es : (List KExpr))
inductive kayo_exprs_coveredOut where
  | ret_exprs_covered : Bool → kayo_exprs_coveredOut
abbrev __kayo_req_exprs_covered {ε : Type} (env : VerifyEnv) (es : (List KExpr)) : KayoBody kayo_exprs_coveredIn kayo_exprs_coveredOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_exprs_covered env es)) fun
    | .ret_exprs_covered v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_exprs_covered (env : VerifyEnv) (es : (List KExpr)) : KayoBody kayo_exprs_coveredIn kayo_exprs_coveredOut Empty Bool :=
  (match es with | [] => (pure true) | (e :: rest) => (do let __k_sc_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_match_covered env e)); if __k_sc_0 then (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_parts e)); (__kayo_req_exprs_covered env __k_arg_1)) else pure false); if __k_sc_2 then ((__kayo_req_exprs_covered env rest)) else pure false))
def kayo_exprs_covered_body : kayo_exprs_coveredIn → KayoBody kayo_exprs_coveredIn kayo_exprs_coveredOut Empty kayo_exprs_coveredOut
  | .call_exprs_covered env es => do let v ← __kayo_body_exprs_covered env es; pure (.ret_exprs_covered v)
def kayo_exprs_covered_step (r : kayo_exprs_coveredIn → Outcome kayo_exprs_coveredOut) (s : kayo_exprs_coveredIn) := (kayo_exprs_covered_body s).run r
theorem kayo_exprs_covered_fuel_mono : FuelMono (runFuel kayo_exprs_covered_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_exprs_covered_body)
def __kayo_fn_exprs_covered_fuel (fuel : Nat) (env : VerifyEnv) (es : (List KExpr)) : Outcome Bool := do
  match ← runFuel kayo_exprs_covered_step fuel (.call_exprs_covered env es) with
  | .ret_exprs_covered v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_exprs_covered := @__kayo_fn_exprs_covered_fuel
def __kayo_fn_exprs_covered (env : VerifyEnv) (es : (List KExpr)) : Outcome Bool := __kayo_fn_exprs_covered_fuel defaultFuel env es
end
@[expose] section
inductive kayo_rhs_partsIn where
  | call_rhs_parts (r : KGrammarRhs)
inductive kayo_rhs_partsOut where
  | ret_rhs_parts : (List KExpr) → kayo_rhs_partsOut
abbrev __kayo_req_rhs_parts {ε : Type} (r : KGrammarRhs) : KayoBody kayo_rhs_partsIn kayo_rhs_partsOut ε (List KExpr) :=
  KayoBody.bind (KayoBody.request (.call_rhs_parts r)) fun
    | .ret_rhs_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_rhs_parts (r : KGrammarRhs) : KayoBody kayo_rhs_partsIn kayo_rhs_partsOut Empty (List KExpr) :=
  (match r with | (KGrammarRhs.Guarded inner ss) => (do let __k_a_4 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let st := __fold_el_1; (do let __k_e_3 ← (KayoLift.kLift (__kayo_fn_stmt_expr st)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); let __k_b_5 ← ((__kayo_req_rhs_parts inner)); pure (KayoConcat.kConcat __k_a_4 __k_b_5)) | _ => (pure ([] : List KExpr)))
def kayo_rhs_parts_body : kayo_rhs_partsIn → KayoBody kayo_rhs_partsIn kayo_rhs_partsOut Empty kayo_rhs_partsOut
  | .call_rhs_parts r => do let v ← __kayo_body_rhs_parts r; pure (.ret_rhs_parts v)
def kayo_rhs_parts_step (r : kayo_rhs_partsIn → Outcome kayo_rhs_partsOut) (s : kayo_rhs_partsIn) := (kayo_rhs_parts_body s).run r
theorem kayo_rhs_parts_fuel_mono : FuelMono (runFuel kayo_rhs_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_rhs_parts_body)
def __kayo_fn_rhs_parts_fuel (fuel : Nat) (r : KGrammarRhs) : Outcome (List KExpr) := do
  match ← runFuel kayo_rhs_parts_step fuel (.call_rhs_parts r) with
  | .ret_rhs_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_rhs_parts := @__kayo_fn_rhs_parts_fuel
def __kayo_fn_rhs_parts (r : KGrammarRhs) : Outcome (List KExpr) := __kayo_fn_rhs_parts_fuel defaultFuel r
end
def __kayo_fn_sym_parts (ss : (List KGrammarSym)) : (List KExpr) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun acc x => (match x with | (KGrammarSym.TypedCall _ _ es) | (KGrammarSym.ByteRead _ _ _ (KOptCallArgs.Some es)) => (pure (KayoConcat.kConcat acc es)) | _ => (pure acc))) __k_fi_1) : Id (List KExpr))
@[expose] section
inductive kayo_grammar_partsIn where
  | call_grammar_parts (ds : (List KGrammarItemDecl))
inductive kayo_grammar_partsOut where
  | ret_grammar_parts : (List KExpr) → kayo_grammar_partsOut
abbrev __kayo_req_grammar_parts {ε : Type} (ds : (List KGrammarItemDecl)) : KayoBody kayo_grammar_partsIn kayo_grammar_partsOut ε (List KExpr) :=
  KayoBody.bind (KayoBody.request (.call_grammar_parts ds)) fun
    | .ret_grammar_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_grammar_parts (ds : (List KGrammarItemDecl)) : KayoBody kayo_grammar_partsIn kayo_grammar_partsOut Empty (List KExpr) :=
  (do let __k_fl_0 ← (pure ds); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun acc d => (do let __k_b_5 ← (match d with | (KGrammarItemDecl.RuleEmpty r) => (KayoBody.lift (__kayo_fn_rhs_parts r)) | (KGrammarItemDecl.RuleLead x ss r) => (do let __k_b_2 ← (KayoBody.lift (__kayo_fn_rhs_parts r)); pure (KayoConcat.kConcat (__kayo_fn_sym_parts (KayoConcat.kConcat [x] ss)) __k_b_2)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlock _ es)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlockSelf es)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.ParamNonTermBlock _ _ es)) => ((__kayo_req_grammar_parts es)) | (KGrammarItemDecl.IdentRule id tail) => (do let __k_scrut_3 ← (KayoLift.kLift (__kayo_fn_ident_rule id tail)); (match __k_scrut_3 with | (Option.some (x, (ss, r))) => (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_rhs_parts r)); pure (KayoConcat.kConcat (__kayo_fn_sym_parts (KayoConcat.kConcat [x] ss)) __k_b_4)) | Option.none => (pure ([] : List KExpr)))) | _ => (pure ([] : List KExpr))); pure (KayoConcat.kConcat acc __k_b_5))) __k_fi_1)
def kayo_grammar_parts_body : kayo_grammar_partsIn → KayoBody kayo_grammar_partsIn kayo_grammar_partsOut Empty kayo_grammar_partsOut
  | .call_grammar_parts ds => do let v ← __kayo_body_grammar_parts ds; pure (.ret_grammar_parts v)
def kayo_grammar_parts_step (r : kayo_grammar_partsIn → Outcome kayo_grammar_partsOut) (s : kayo_grammar_partsIn) := (kayo_grammar_parts_body s).run r
theorem kayo_grammar_parts_fuel_mono : FuelMono (runFuel kayo_grammar_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_grammar_parts_body)
def __kayo_fn_grammar_parts_fuel (fuel : Nat) (ds : (List KGrammarItemDecl)) : Outcome (List KExpr) := do
  match ← runFuel kayo_grammar_parts_step fuel (.call_grammar_parts ds) with
  | .ret_grammar_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_grammar_parts := @__kayo_fn_grammar_parts_fuel
def __kayo_fn_grammar_parts (ds : (List KGrammarItemDecl)) : Outcome (List KExpr) := __kayo_fn_grammar_parts_fuel defaultFuel ds
end
def __kayo_fn_law_group_parts (n : String) (l : KLawDecl) : KayoRes (String × (List KExpr)) :=
  (do let __k_t1_2 ← (do let __k_b_1 ← (do let __k_fb_0 ← (KayoLift.kLift (__kayo_fn_law_parts l)); pure (__k_fb_0).fst); pure (KayoConcat.kConcat (KayoConcat.kConcat n "::") __k_b_1)); let __k_t2_6 ← (do let __k_el_5 ← (do let __k_arg_4 ← (do let __k_fb_3 ← (KayoLift.kLift (__kayo_fn_law_parts l)); pure (__k_fb_3).snd); KayoLift.kLift (__kayo_fn_law_pred __k_arg_4)); pure [__k_el_5]); pure (__k_t1_2, __k_t2_6))
def __kayo_fn_rule_result (b : KBlock) : Outcome ((List KExpr) × (List KExpr)) :=
  ((match b with | (KBlock.ExprSeq e rest) => (do let __k_t2_0 ← (KayoBody.lift (__kayo_fn_block_parts rest)); pure ([e], __k_t2_0)) | (KBlock.Tail e) => (pure ([e], ([] : List KExpr))) | (KBlock.StmtSeq st rest) => (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_rule_result rest)); (let __k_p1_5 := (__k_lv_1).1; let __k_p2_6 := (__k_lv_1).2; (let ret := __k_p1_5; (let clauses := __k_p2_6; (do let __k_t2_4 ← (do let __k_a_3 ← (do let __k_el_2 ← (KayoLift.kLift (__kayo_fn_stmt_expr st)); pure [__k_el_2]); pure (KayoConcat.kConcat __k_a_3 clauses)); pure (ret, __k_t2_4)))))) | (KBlock.Empty ) => (pure (([] : List KExpr), ([] : List KExpr)))) : KayoBody Unit Unit Empty ((List KExpr) × (List KExpr))).run (fun _ => .timeout)
termination_by structural b
@[expose] section
inductive kayo_state_partsIn where
  | call_state_parts (st : KStateExpr)
inductive kayo_state_partsOut where
  | ret_state_parts : (List KExpr) → kayo_state_partsOut
abbrev __kayo_req_state_parts {ε : Type} (st : KStateExpr) : KayoBody kayo_state_partsIn kayo_state_partsOut ε (List KExpr) :=
  KayoBody.bind (KayoBody.request (.call_state_parts st)) fun
    | .ret_state_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_state_parts (st : KStateExpr) : KayoBody kayo_state_partsIn kayo_state_partsOut Empty (List KExpr) :=
  (match st with | (KStateExpr.Unit _) => (pure ([] : List KExpr)) | (KStateExpr.Tuple _ es) => (pure es) | (KStateExpr.Struct _ fs) => (KayoLift.kLift (__kayo_fn_init_parts fs)) | (KStateExpr.If (KCondExpr.Wrap c) a b) => (do let __k_a_1 ← (do let __k_b_0 ← ((__kayo_req_state_parts a)); pure (KayoConcat.kConcat [c] __k_b_0)); let __k_b_2 ← ((__kayo_req_state_parts b)); pure (KayoConcat.kConcat __k_a_1 __k_b_2)) | (KStateExpr.Match (KCondExpr.Wrap x) arms) => (do let __k_fl_3 ← (pure arms); let __k_fi_4 ← (pure [x]); __k_fl_3.foldlM (fun acc arm => (match arm with | (KStateMatchArm.Arm _ t) => (do let __k_b_5 ← ((__kayo_req_state_parts t)); pure (KayoConcat.kConcat acc __k_b_5)))) __k_fi_4))
def kayo_state_parts_body : kayo_state_partsIn → KayoBody kayo_state_partsIn kayo_state_partsOut Empty kayo_state_partsOut
  | .call_state_parts st => do let v ← __kayo_body_state_parts st; pure (.ret_state_parts v)
def kayo_state_parts_step (r : kayo_state_partsIn → Outcome kayo_state_partsOut) (s : kayo_state_partsIn) := (kayo_state_parts_body s).run r
theorem kayo_state_parts_fuel_mono : FuelMono (runFuel kayo_state_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_state_parts_body)
def __kayo_fn_state_parts_fuel (fuel : Nat) (st : KStateExpr) : Outcome (List KExpr) := do
  match ← runFuel kayo_state_parts_step fuel (.call_state_parts st) with
  | .ret_state_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_state_parts := @__kayo_fn_state_parts_fuel
def __kayo_fn_state_parts (st : KStateExpr) : Outcome (List KExpr) := __kayo_fn_state_parts_fuel defaultFuel st
end
def __kayo_fn_rule_parts (rd : KRuleDecl) : Outcome (List KExpr) :=
  ((match rd with | (KRuleDecl.Pure _ _ _ e) => (pure [e]) | (KRuleDecl.Rule _ _ _ body wh) => (do let __k_lv_4 ← (do let __k_fl_0 ← (KayoLift.kLift (__kayo_fn_rule_body_diffs body)); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_scrut_3 ← (match d with | (KTapeDiff.Write _ _ e) => (pure (Option.some e)) | (KTapeDiff.Read _ _) => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); (let writes := __k_lv_4; (do let __k_lv_5 ← (match wh with | (Option.some b) => (KayoBody.lift (__kayo_fn_rule_result b)) | Option.none => (pure (([] : List KExpr), ([] : List KExpr)))); (let __k_p1_9 := (__k_lv_5).1; let __k_p2_10 := (__k_lv_5).2; (let ret := __k_p1_9; (let clauses := __k_p2_10; (do let __k_a_8 ← (do let __k_b_7 ← (do let __k_scrut_6 ← (KayoLift.kLift (__kayo_fn_rule_body_trans body)); (match __k_scrut_6 with | (Option.some (_, «to»)) => (KayoBody.lift (__kayo_fn_state_parts «to»)) | Option.none => (pure ([] : List KExpr)))); pure (KayoConcat.kConcat (KayoConcat.kConcat writes clauses) __k_b_7)); pure (KayoConcat.kConcat __k_a_8 ret))))))))) : KayoBody Unit Unit Empty (List KExpr)).run (fun _ => .timeout)
@[expose] def __kayo_fn_item_parts (it : KTopItem) : Outcome (List (String × (List KExpr))) :=
  ((let __k_scrut_0 := (__kayo_fn_unwrapped_pub it); (match __k_scrut_0 with | (KTopItem.Const n _ e) => (pure [(n, [e])]) | (KTopItem.Fn f) => (let p := (__kayo_fn_fn_parts f); (do let __k_lv_3 ← (let __k_scrut_2 := (p).guard; (match __k_scrut_2 with | (Option.some e) => (pure [e]) | Option.none => (pure ([] : List KExpr)))); (let guard := __k_lv_3; (do let __k_lv_8 ← (do let __k_fl_4 ← (pure (p).attrs); let __k_fi_5 ← (pure ([] : List KExpr)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_scrut_7 ← (match a with | (KAttr.Decreases e) => (pure (Option.some e)) | _ => (pure Option.none)); (match __k_scrut_7 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_5); (let measure := __k_lv_8; (do let __k_el_11 ← (do let __k_t2_10 ← (do let __k_b_9 ← (KayoBody.lift (__kayo_fn_block_parts (p).body)); pure (KayoConcat.kConcat (KayoConcat.kConcat guard measure) __k_b_9)); pure ((p).name, __k_t2_10)); pure [__k_el_11])))))) | (KTopItem.Query n _ _ b) => (do let __k_el_13 ← (do let __k_t2_12 ← (KayoBody.lift (__kayo_fn_block_parts b)); pure (n, __k_t2_12)); pure [__k_el_13]) | (KTopItem.Machine md) => (do let __k_lv_14 ← (KayoLift.kLift (__kayo_fn_machine_parts md)); (let __k_p1_21 := (__k_lv_14).1; let __k_p2_22 := (__k_lv_14).2; (let n := __k_p1_21; (let __k_p1_23 := (__k_p2_22).1; let __k_p2_24 := (__k_p2_22).2; (let items := __k_p2_24; (do let __k_fl_15 ← (pure items); let __k_fi_16 ← (pure ([] : List (String × (List KExpr)))); __k_fl_15.foldlM (fun __fold_acc_3 __fold_el_4 => (let i := __fold_el_4; (do let __k_scrut_20 ← (match i with | (KMachineItem.Rule (KRuleDecl.Rule r ps rt b wh)) => (do let __k_arg_19 ← (do let __k_t2_18 ← (KayoBody.lift (__kayo_fn_rule_parts (KRuleDecl.Rule r ps rt b wh))); pure ((KayoConcat.kConcat (KayoConcat.kConcat n "::") r), __k_t2_18)); pure (Option.some __k_arg_19)) | (KMachineItem.Rule (KRuleDecl.Pure r _ _ e)) => (pure (Option.some ((KayoConcat.kConcat (KayoConcat.kConcat n "::") r), [e]))) | _ => (pure Option.none)); (match __k_scrut_20 with | (Option.some __fm_val_5) => (pure (__fold_acc_3 ++ [__fm_val_5])) | Option.none => (pure __fold_acc_3))))) __k_fi_16)))))) | (KTopItem.Effect n _ hs) => (do let __k_fl_25 ← (pure hs); let __k_fi_26 ← (pure ([] : List (String × (List KExpr)))); __k_fl_25.foldlM (fun __fold_acc_6 __fold_el_7 => (let h := __fold_el_7; (do let __k_scrut_29 ← (match h with | (KHookItem.Law l) => (do let __k_arg_28 ← (KayoLift.kLift (__kayo_fn_law_group_parts n l)); pure (Option.some __k_arg_28)) | _ => (pure Option.none)); (match __k_scrut_29 with | (Option.some __fm_val_8) => (pure (__fold_acc_6 ++ [__fm_val_8])) | Option.none => (pure __fold_acc_6))))) __k_fi_26) | (KTopItem.Abi n _ ds) => (do let __k_fl_30 ← (pure ds); let __k_fi_31 ← (pure ([] : List (String × (List KExpr)))); __k_fl_30.foldlM (fun __fold_acc_9 __fold_el_10 => (let d := __fold_el_10; (do let __k_scrut_34 ← (match d with | (KAbiItem.Law l) => (do let __k_arg_33 ← (KayoLift.kLift (__kayo_fn_law_group_parts n l)); pure (Option.some __k_arg_33)) | _ => (pure Option.none)); (match __k_scrut_34 with | (Option.some __fm_val_11) => (pure (__fold_acc_9 ++ [__fm_val_11])) | Option.none => (pure __fold_acc_9))))) __k_fi_31) | (KTopItem.LawGroup n _ ls) => (do let __k_fl_35 ← (pure ls); let __k_fi_36 ← (pure ([] : List (String × (List KExpr)))); __k_fl_35.foldlM (fun __fold_acc_12 __fold_el_13 => (let l := __fold_el_13; (do let __k_e_38 ← (KayoLift.kLift (__kayo_fn_law_group_parts n l)); pure (__fold_acc_12 ++ [__k_e_38])))) __k_fi_36) | (KTopItem.Law l) => (do let __k_el_45 ← (do let __k_t1_40 ← (do let __k_fb_39 ← (KayoLift.kLift (__kayo_fn_law_parts l)); pure (__k_fb_39).fst); let __k_t2_44 ← (do let __k_el_43 ← (do let __k_arg_42 ← (do let __k_fb_41 ← (KayoLift.kLift (__kayo_fn_law_parts l)); pure (__k_fb_41).snd); KayoLift.kLift (__kayo_fn_law_pred __k_arg_42)); pure [__k_el_43]); pure (__k_t1_40, __k_t2_44)); pure [__k_el_45]) | (KTopItem.Grammar n _ _ ds) => (do let __k_el_47 ← (do let __k_t2_46 ← (KayoBody.lift (__kayo_fn_grammar_parts ds)); pure (n, __k_t2_46)); pure [__k_el_47]) | _ => (pure ([] : List (String × (List KExpr)))))) : KayoBody Unit Unit Empty (List (String × (List KExpr)))).run (fun _ => .timeout)
@[expose] section
inductive kayo_state_coveredIn where
  | call_state_covered (env : VerifyEnv) (st : KStateExpr)
inductive kayo_state_coveredOut where
  | ret_state_covered : Bool → kayo_state_coveredOut
abbrev __kayo_req_state_covered {ε : Type} (env : VerifyEnv) (st : KStateExpr) : KayoBody kayo_state_coveredIn kayo_state_coveredOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_state_covered env st)) fun
    | .ret_state_covered v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_state_covered (env : VerifyEnv) (st : KStateExpr) : KayoBody kayo_state_coveredIn kayo_state_coveredOut Empty Bool :=
  (match st with | (KStateExpr.If _ a b) => (do let __k_sc_0 ← ((__kayo_req_state_covered env a)); if __k_sc_0 then ((__kayo_req_state_covered env b)) else pure false) | (KStateExpr.Match _ arms) => (do let __k_sc_6 ← (do let __k_arg_5 ← (do let __k_fl_1 ← (pure arms); let __k_fi_2 ← (pure ([] : List (KPat × Bool))); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let arm := __fold_el_1; (do let __k_e_4 ← (match arm with | (KStateMatchArm.Arm p _) => (pure (p, false))); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_2); KayoBody.lift (__kayo_fn_covers env __k_arg_5)); if __k_sc_6 then (do let __k_fl_7 ← (pure arms); let __k_fi_8 ← (pure true); __k_fl_7.foldlM (fun ok arm => (match arm with | (KStateMatchArm.Arm _ t) => (if ok then ((__kayo_req_state_covered env t)) else pure false))) __k_fi_8) else pure false) | _ => (pure true))
def kayo_state_covered_body : kayo_state_coveredIn → KayoBody kayo_state_coveredIn kayo_state_coveredOut Empty kayo_state_coveredOut
  | .call_state_covered env st => do let v ← __kayo_body_state_covered env st; pure (.ret_state_covered v)
def kayo_state_covered_step (r : kayo_state_coveredIn → Outcome kayo_state_coveredOut) (s : kayo_state_coveredIn) := (kayo_state_covered_body s).run r
theorem kayo_state_covered_fuel_mono : FuelMono (runFuel kayo_state_covered_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_state_covered_body)
def __kayo_fn_state_covered_fuel (fuel : Nat) (env : VerifyEnv) (st : KStateExpr) : Outcome Bool := do
  match ← runFuel kayo_state_covered_step fuel (.call_state_covered env st) with
  | .ret_state_covered v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_state_covered := @__kayo_fn_state_covered_fuel
def __kayo_fn_state_covered (env : VerifyEnv) (st : KStateExpr) : Outcome Bool := __kayo_fn_state_covered_fuel defaultFuel env st
end
def __kayo_fn_targets_covered (env : VerifyEnv) (it : KTopItem) : Outcome Bool :=
  ((let __k_scrut_0 := (__kayo_fn_unwrapped_pub it); (match __k_scrut_0 with | (KTopItem.Machine md) => (do let __k_fl_1 ← (do let __k_fb_4 ← (do let __k_fb_3 ← (KayoLift.kLift (__kayo_fn_machine_parts md)); pure (__k_fb_3).snd); pure (__k_fb_4).snd); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun ok i => (if ok then (match i with | (KMachineItem.Rule (KRuleDecl.Rule _ _ _ body _)) => (do let __k_scrut_5 ← (KayoLift.kLift (__kayo_fn_rule_body_trans body)); (match __k_scrut_5 with | (Option.some (_, «to»)) => (KayoBody.lift (__kayo_fn_state_covered env «to»)) | Option.none => (pure true))) | _ => (pure true)) else pure false)) __k_fi_2) | _ => (pure true))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_test_parts (t : KTestDecl) : Outcome (String × (List KExpr)) :=
  ((do let __k_lv_0 ← (pure t); (match __k_lv_0 with | KTestDecl.Test __k_cv_6 __k_cv_7 __k_cv_8 => (let n := __k_cv_6; (let wh := __k_cv_7; (let b := __k_cv_8; (do let __k_lv_3 ← (do let __k_fl_1 ← (KayoLift.kLift (__kayo_fn_hook_binds wh)); let __k_fi_2 ← (pure ([] : List KExpr)); __k_fl_1.foldlM (fun acc h => (match h with | (KHookBind.Bind _ _ es r) => (pure (KayoConcat.kConcat (KayoConcat.kConcat acc es) [r])))) __k_fi_2); (let hooks := __k_lv_3; (do let __k_t2_5 ← (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_block_parts b)); pure (KayoConcat.kConcat hooks __k_b_4)); pure ((KayoConcat.kConcat "test " n), __k_t2_5))))))))) : KayoBody Unit Unit Empty (String × (List KExpr))).run (fun _ => .timeout)
@[expose] def __kayo_fn_program_covered (env : VerifyEnv) (p : KProgram) : Outcome Bool :=
  ((do let __k_lv_0 ← (pure p); (match __k_lv_0 with | KProgram.Program __k_cv_11 __k_cv_12 => (let items := __k_cv_11; (let tests := __k_cv_12; (do let __k_sc_6 ← (do let __k_fl_1 ← (pure items); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun ok it => (do let __k_sc_3 ← (if ok then (KayoBody.lift (__kayo_fn_targets_covered env it)) else pure false); if __k_sc_3 then (do let __k_fl_4 ← (KayoBody.lift (__kayo_fn_item_parts it)); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun all d => (if all then (KayoBody.lift (__kayo_fn_exprs_covered env (d).snd)) else pure false)) __k_fi_5) else pure false)) __k_fi_2); if __k_sc_6 then (do let __k_fl_7 ← (pure tests); let __k_fi_8 ← (pure true); __k_fl_7.foldlM (fun ok t => (if ok then (do let __k_arg_10 ← (do let __k_fb_9 ← (KayoBody.lift (__kayo_fn_test_parts t)); pure (__k_fb_9).snd); KayoBody.lift (__kayo_fn_exprs_covered env __k_arg_10)) else pure false)) __k_fi_8) else pure false))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)

theorem normalize_pat_raw_succ (__k : Nat) (p : KPat) :
    runFuel kayo_entry_pat_malts_step (__k + 1) (.call_normalize_pat p) =
      tagOutcome kayo_entry_pat_maltsOut.ret_normalize_pat (KayoProg.run (__kayo_body_normalize_pat p) (runFuel kayo_entry_pat_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_normalize_pat p) (runFuel kayo_entry_pat_malts_step __k) kayo_entry_pat_maltsOut.ret_normalize_pat

theorem normalize_pat_succ (__k : Nat) (p : KPat) :
    __kayo_fn_normalize_pat_fuel (__k + 1) p = KayoProg.run (__kayo_body_normalize_pat p) (runFuel kayo_entry_pat_malts_step __k) := by
  unfold __kayo_fn_normalize_pat_fuel
  rw [normalize_pat_raw_succ]
  cases KayoProg.run (__kayo_body_normalize_pat p) (runFuel kayo_entry_pat_malts_step __k) <;> rfl

theorem normalize_pat_dispatch (__k : Nat) (p : KPat) :
    runFuel kayo_entry_pat_malts_step __k (.call_normalize_pat p) = tagOutcome kayo_entry_pat_maltsOut.ret_normalize_pat (__kayo_fn_normalize_pat_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [normalize_pat_raw_succ, normalize_pat_succ]

end KayoSpec
