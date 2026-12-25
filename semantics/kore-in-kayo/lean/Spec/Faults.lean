module
public import Spec.Types
public import Spec.Ast
public import Spec.BuiltinsInt

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] section
inductive kayo_raw_fault_fromIn where
  | call_raw_fault_from (s : String) (i : UInt64) (acc : Int) (__prev : Option Int)
inductive kayo_raw_fault_fromOut where
  | ret_raw_fault_from : Int → kayo_raw_fault_fromOut
abbrev __kayo_req_raw_fault_from {ε : Type} (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) : KayoBody kayo_raw_fault_fromIn kayo_raw_fault_fromOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_raw_fault_from s i acc __prev)) fun
    | .ret_raw_fault_from v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_raw_fault_from (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) : KayoBody kayo_raw_fault_fromIn kayo_raw_fault_fromOut Empty Int :=
  (do let __raw ← (KayoLift.kLift (KayoInt.kSub (UInt64.ofNat (s).utf8ByteSize) i)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (let n := (UInt64.ofNat (s).utf8ByteSize); (do let __k_if_1 ← (if (decide (i >= n)) then pure true else (pure (acc == FAULT_NON_ASCII))); if __k_if_1 then (pure acc) else (do let __k_lv_4 ← (let __k_scrut_2 := (kayoStrByteAt s i); (match __k_scrut_2 with | (Option.some b) => (if (decide (b >= (128 : UInt8))) then (pure FAULT_NON_ASCII) else (do let __k_if_3 ← (if (decide (b < (32 : UInt8))) then pure true else (pure (b == (127 : UInt8)))); if __k_if_3 then (pure FAULT_CONTROL) else (pure FAULT_NONE))) | Option.none => (pure FAULT_NONE))); (let f0 := __k_lv_4; (do let __k_lv_8 ← (do let __k_scrut_6 ← (do let __k_i_5 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (kayoStrByteAt s __k_i_5)); (match __k_scrut_6 with | (Option.some b) => (if (decide (b >= (128 : UInt8))) then (pure FAULT_NON_ASCII) else (do let __k_if_7 ← (if (decide (b < (32 : UInt8))) then pure true else (pure (b == (127 : UInt8)))); if __k_if_7 then (pure FAULT_CONTROL) else (pure FAULT_NONE))) | Option.none => (pure FAULT_NONE))); (let f1 := __k_lv_8; (do let __k_lv_12 ← (do let __k_scrut_10 ← (do let __k_i_9 ← (KayoLift.kLift (KayoInt.kAdd i (2 : UInt64))); pure (kayoStrByteAt s __k_i_9)); (match __k_scrut_10 with | (Option.some b) => (if (decide (b >= (128 : UInt8))) then (pure FAULT_NON_ASCII) else (do let __k_if_11 ← (if (decide (b < (32 : UInt8))) then pure true else (pure (b == (127 : UInt8)))); if __k_if_11 then (pure FAULT_CONTROL) else (pure FAULT_NONE))) | Option.none => (pure FAULT_NONE))); (let f2 := __k_lv_12; (do let __k_lv_16 ← (do let __k_scrut_14 ← (do let __k_i_13 ← (KayoLift.kLift (KayoInt.kAdd i (3 : UInt64))); pure (kayoStrByteAt s __k_i_13)); (match __k_scrut_14 with | (Option.some b) => (if (decide (b >= (128 : UInt8))) then (pure FAULT_NON_ASCII) else (do let __k_if_15 ← (if (decide (b < (32 : UInt8))) then pure true else (pure (b == (127 : UInt8)))); if __k_if_15 then (pure FAULT_CONTROL) else (pure FAULT_NONE))) | Option.none => (pure FAULT_NONE))); (let f3 := __k_lv_16; (do let __k_lv_20 ← (do let __k_scrut_18 ← (do let __k_i_17 ← (KayoLift.kLift (KayoInt.kAdd i (4 : UInt64))); pure (kayoStrByteAt s __k_i_17)); (match __k_scrut_18 with | (Option.some b) => (if (decide (b >= (128 : UInt8))) then (pure FAULT_NON_ASCII) else (do let __k_if_19 ← (if (decide (b < (32 : UInt8))) then pure true else (pure (b == (127 : UInt8)))); if __k_if_19 then (pure FAULT_CONTROL) else (pure FAULT_NONE))) | Option.none => (pure FAULT_NONE))); (let f4 := __k_lv_20; (do let __k_lv_24 ← (do let __k_scrut_22 ← (do let __k_i_21 ← (KayoLift.kLift (KayoInt.kAdd i (5 : UInt64))); pure (kayoStrByteAt s __k_i_21)); (match __k_scrut_22 with | (Option.some b) => (if (decide (b >= (128 : UInt8))) then (pure FAULT_NON_ASCII) else (do let __k_if_23 ← (if (decide (b < (32 : UInt8))) then pure true else (pure (b == (127 : UInt8)))); if __k_if_23 then (pure FAULT_CONTROL) else (pure FAULT_NONE))) | Option.none => (pure FAULT_NONE))); (let f5 := __k_lv_24; (do let __k_lv_28 ← (do let __k_scrut_26 ← (do let __k_i_25 ← (KayoLift.kLift (KayoInt.kAdd i (6 : UInt64))); pure (kayoStrByteAt s __k_i_25)); (match __k_scrut_26 with | (Option.some b) => (if (decide (b >= (128 : UInt8))) then (pure FAULT_NON_ASCII) else (do let __k_if_27 ← (if (decide (b < (32 : UInt8))) then pure true else (pure (b == (127 : UInt8)))); if __k_if_27 then (pure FAULT_CONTROL) else (pure FAULT_NONE))) | Option.none => (pure FAULT_NONE))); (let f6 := __k_lv_28; (do let __k_lv_32 ← (do let __k_scrut_30 ← (do let __k_i_29 ← (KayoLift.kLift (KayoInt.kAdd i (7 : UInt64))); pure (kayoStrByteAt s __k_i_29)); (match __k_scrut_30 with | (Option.some b) => (if (decide (b >= (128 : UInt8))) then (pure FAULT_NON_ASCII) else (do let __k_if_31 ← (if (decide (b < (32 : UInt8))) then pure true else (pure (b == (127 : UInt8)))); if __k_if_31 then (pure FAULT_CONTROL) else (pure FAULT_NONE))) | Option.none => (pure FAULT_NONE))); (let f7 := __k_lv_32; (do let __k_lv_33 ← (if (decide (f0 >= f1)) then (pure f0) else (pure f1)); (let g0 := __k_lv_33; (do let __k_lv_34 ← (if (decide (f2 >= f3)) then (pure f2) else (pure f3)); (let g1 := __k_lv_34; (do let __k_lv_35 ← (if (decide (f4 >= f5)) then (pure f4) else (pure f5)); (let g2 := __k_lv_35; (do let __k_lv_36 ← (if (decide (f6 >= f7)) then (pure f6) else (pure f7)); (let g3 := __k_lv_36; (do let __k_lv_37 ← (if (decide (g0 >= g1)) then (pure g0) else (pure g1)); (let h0 := __k_lv_37; (do let __k_lv_38 ← (if (decide (g2 >= g3)) then (pure g2) else (pure g3)); (let h1 := __k_lv_38; (do let __k_lv_39 ← (if (decide (h0 >= h1)) then (pure h0) else (pure h1)); (let chunk := __k_lv_39; (do let __k_lv_42 ← (do let __k_if_41 ← (do let __k_cmp_40 ← (KayoLift.kLift (KayoInt.kSub n i)); pure (decide (__k_cmp_40 <= (8 : UInt64)))); if __k_if_41 then (pure n) else (KayoLift.kLift (KayoInt.kAdd i (8 : UInt64)))); (let next := __k_lv_42; ((__kayo_req_raw_fault_from s next (__kayo_fn_int_max acc chunk) (Option.some __dec)))))))))))))))))))))))))))))))))))))))
def kayo_raw_fault_from_body : kayo_raw_fault_fromIn → KayoBody kayo_raw_fault_fromIn kayo_raw_fault_fromOut Empty kayo_raw_fault_fromOut
  | .call_raw_fault_from s i acc __prev => do let v ← __kayo_body_raw_fault_from s i acc __prev; pure (.ret_raw_fault_from v)
def kayo_raw_fault_from_step (r : kayo_raw_fault_fromIn → Outcome kayo_raw_fault_fromOut) (s : kayo_raw_fault_fromIn) := (kayo_raw_fault_from_body s).run r
theorem kayo_raw_fault_from_fuel_mono : FuelMono (runFuel kayo_raw_fault_from_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_raw_fault_from_body)
def __kayo_worker_raw_fault_from (fuel : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) : Outcome Int := do
  match ← runFuel kayo_raw_fault_from_step fuel (.call_raw_fault_from s i acc __prev) with
  | .ret_raw_fault_from v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_fn_raw_fault_from_fuel (fuel : Nat) (s : String) (i : UInt64) (acc : Int) : Outcome Int := __kayo_worker_raw_fault_from fuel s i acc Option.none
def __kayo_fn_raw_fault_from (s : String) (i : UInt64) (acc : Int) : Outcome Int := __kayo_fn_raw_fault_from_fuel defaultFuel s i acc
end
@[expose] def __kayo_fn_raw_fault (raw : String) : Outcome Int :=
  ((KayoBody.lift (__kayo_fn_raw_fault_from raw (0 : UInt64) FAULT_NONE)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] section
inductive kayo_app_faultIn where
  | call_app_fault (a : KoreApp)
  | call_pat_fault (p : KorePattern)
  | call_pats_fault (ps : (List KorePattern))
inductive kayo_app_faultOut where
  | ret_app_fault : Int → kayo_app_faultOut
  | ret_pat_fault : Int → kayo_app_faultOut
  | ret_pats_fault : Int → kayo_app_faultOut
abbrev __kayo_req_app_fault {ε : Type} (a : KoreApp) : KayoBody kayo_app_faultIn kayo_app_faultOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_app_fault a)) fun
    | .ret_app_fault v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_pat_fault {ε : Type} (p : KorePattern) : KayoBody kayo_app_faultIn kayo_app_faultOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_pat_fault p)) fun
    | .ret_pat_fault v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_pats_fault {ε : Type} (ps : (List KorePattern)) : KayoBody kayo_app_faultIn kayo_app_faultOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_pats_fault ps)) fun
    | .ret_pats_fault v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_app_fault (a : KoreApp) : KayoBody kayo_app_faultIn kayo_app_faultOut Empty Int :=
  (match a with | (KoreApp.App _ _ ps) => ((__kayo_req_pats_fault ps)))
def __kayo_body_pat_fault (p : KorePattern) : KayoBody kayo_app_faultIn kayo_app_faultOut Empty Int :=
  (match p with | (KorePattern.ElemVar _) => (pure FAULT_NONE) | (KorePattern.SetVar _) => (pure FAULT_NONE) | (KorePattern.App a) => ((__kayo_req_app_fault a)) | (KorePattern.StrLit s) => (KayoBody.lift (__kayo_fn_raw_fault s)) | (KorePattern.Top _) => (pure FAULT_NONE) | (KorePattern.Bottom _) => (pure FAULT_NONE) | (KorePattern.Not _ x) => ((__kayo_req_pat_fault x)) | (KorePattern.And _ xs) => ((__kayo_req_pats_fault xs)) | (KorePattern.Or _ xs) => ((__kayo_req_pats_fault xs)) | (KorePattern.Implies _ x y) => (do let __k_arg_0 ← ((__kayo_req_pat_fault x)); let __k_arg_1 ← ((__kayo_req_pat_fault y)); pure (__kayo_fn_int_max __k_arg_0 __k_arg_1)) | (KorePattern.Iff _ x y) => (do let __k_arg_2 ← ((__kayo_req_pat_fault x)); let __k_arg_3 ← ((__kayo_req_pat_fault y)); pure (__kayo_fn_int_max __k_arg_2 __k_arg_3)) | (KorePattern.Exists _ _ x) => ((__kayo_req_pat_fault x)) | (KorePattern.Forall _ _ x) => ((__kayo_req_pat_fault x)) | (KorePattern.Mu _ x) => ((__kayo_req_pat_fault x)) | (KorePattern.Nu _ x) => ((__kayo_req_pat_fault x)) | (KorePattern.Ceil _ _ x) => ((__kayo_req_pat_fault x)) | (KorePattern.Floor _ _ x) => ((__kayo_req_pat_fault x)) | (KorePattern.Equals _ _ x y) => (do let __k_arg_4 ← ((__kayo_req_pat_fault x)); let __k_arg_5 ← ((__kayo_req_pat_fault y)); pure (__kayo_fn_int_max __k_arg_4 __k_arg_5)) | (KorePattern.In _ _ x y) => (do let __k_arg_6 ← ((__kayo_req_pat_fault x)); let __k_arg_7 ← ((__kayo_req_pat_fault y)); pure (__kayo_fn_int_max __k_arg_6 __k_arg_7)) | (KorePattern.Next _ x) => ((__kayo_req_pat_fault x)) | (KorePattern.Rewrites _ x y) => (do let __k_arg_8 ← ((__kayo_req_pat_fault x)); let __k_arg_9 ← ((__kayo_req_pat_fault y)); pure (__kayo_fn_int_max __k_arg_8 __k_arg_9)) | (KorePattern.Dv _ v) => (KayoBody.lift (__kayo_fn_raw_fault v)) | (KorePattern.LeftAssoc a) => ((__kayo_req_app_fault a)) | (KorePattern.RightAssoc a) => ((__kayo_req_app_fault a)))
def __kayo_body_pats_fault (ps : (List KorePattern)) : KayoBody kayo_app_faultIn kayo_app_faultOut Empty Int :=
  (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure FAULT_NONE); __k_fl_0.foldlM (fun acc p => (do let __k_arg_2 ← ((__kayo_req_pat_fault p)); pure (__kayo_fn_int_max acc __k_arg_2))) __k_fi_1)
def kayo_app_fault_body : kayo_app_faultIn → KayoBody kayo_app_faultIn kayo_app_faultOut Empty kayo_app_faultOut
  | .call_app_fault a => do let v ← __kayo_body_app_fault a; pure (.ret_app_fault v)
  | .call_pat_fault p => do let v ← __kayo_body_pat_fault p; pure (.ret_pat_fault v)
  | .call_pats_fault ps => do let v ← __kayo_body_pats_fault ps; pure (.ret_pats_fault v)
def kayo_app_fault_step (r : kayo_app_faultIn → Outcome kayo_app_faultOut) (s : kayo_app_faultIn) := (kayo_app_fault_body s).run r
theorem kayo_app_fault_fuel_mono : FuelMono (runFuel kayo_app_fault_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_app_fault_body)
theorem kayo_app_fault_step_eq (__r : kayo_app_faultIn → Outcome kayo_app_faultOut) (a : KoreApp) :
    kayo_app_fault_step __r (.call_app_fault a) =
      KayoProg.run (do let v ← __kayo_body_app_fault a; pure (.ret_app_fault v)) __r := rfl
abbrev kayo_pat_faultIn := kayo_app_faultIn
abbrev kayo_pat_faultOut := kayo_app_faultOut
abbrev kayo_pat_fault_step := kayo_app_fault_step
theorem kayo_pat_fault_fuel_mono : FuelMono (runFuel kayo_pat_fault_step) := kayo_app_fault_fuel_mono
theorem kayo_pat_fault_step_eq (__r : kayo_app_faultIn → Outcome kayo_app_faultOut) (p : KorePattern) :
    kayo_pat_fault_step __r (.call_pat_fault p) =
      KayoProg.run (do let v ← __kayo_body_pat_fault p; pure (.ret_pat_fault v)) __r := rfl
abbrev kayo_pats_faultIn := kayo_app_faultIn
abbrev kayo_pats_faultOut := kayo_app_faultOut
abbrev kayo_pats_fault_step := kayo_app_fault_step
theorem kayo_pats_fault_fuel_mono : FuelMono (runFuel kayo_pats_fault_step) := kayo_app_fault_fuel_mono
theorem kayo_pats_fault_step_eq (__r : kayo_app_faultIn → Outcome kayo_app_faultOut) (ps : (List KorePattern)) :
    kayo_pats_fault_step __r (.call_pats_fault ps) =
      KayoProg.run (do let v ← __kayo_body_pats_fault ps; pure (.ret_pats_fault v)) __r := rfl
def __kayo_fn_app_fault_fuel (fuel : Nat) (a : KoreApp) : Outcome Int := do
  match ← runFuel kayo_app_fault_step fuel (.call_app_fault a) with
  | .ret_app_fault v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_app_fault := @__kayo_fn_app_fault_fuel
def __kayo_fn_app_fault (a : KoreApp) : Outcome Int := __kayo_fn_app_fault_fuel defaultFuel a
def __kayo_fn_pat_fault_fuel (fuel : Nat) (p : KorePattern) : Outcome Int := do
  match ← runFuel kayo_app_fault_step fuel (.call_pat_fault p) with
  | .ret_pat_fault v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pat_fault := @__kayo_fn_pat_fault_fuel
def __kayo_fn_pat_fault (p : KorePattern) : Outcome Int := __kayo_fn_pat_fault_fuel defaultFuel p
def __kayo_fn_pats_fault_fuel (fuel : Nat) (ps : (List KorePattern)) : Outcome Int := do
  match ← runFuel kayo_app_fault_step fuel (.call_pats_fault ps) with
  | .ret_pats_fault v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pats_fault := @__kayo_fn_pats_fault_fuel
def __kayo_fn_pats_fault (ps : (List KorePattern)) : Outcome Int := __kayo_fn_pats_fault_fuel defaultFuel ps
end
@[expose] def __kayo_fn_attrs_fault (attrs : (List KoreApp)) : Outcome Int :=
  ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure FAULT_NONE); __k_fl_0.foldlM (fun acc a => (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_app_fault a)); pure (__kayo_fn_int_max acc __k_arg_2))) __k_fi_1) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_sentence_fault (s : KoreSentence) : Outcome Int :=
  ((match s with | (KoreSentence.Import _ attrs) => (KayoBody.lift (__kayo_fn_attrs_fault attrs)) | (KoreSentence.SortDecl _ _ attrs) => (KayoBody.lift (__kayo_fn_attrs_fault attrs)) | (KoreSentence.HookedSortDecl _ _ attrs) => (KayoBody.lift (__kayo_fn_attrs_fault attrs)) | (KoreSentence.SymbolDecl _ _ _ attrs) => (KayoBody.lift (__kayo_fn_attrs_fault attrs)) | (KoreSentence.HookedSymbolDecl _ _ _ attrs) => (KayoBody.lift (__kayo_fn_attrs_fault attrs)) | (KoreSentence.AliasDecl _ _ _ l p attrs) => (do let __k_arg_2 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_app_fault l)); let __k_arg_1 ← (KayoBody.lift (__kayo_fn_pat_fault p)); pure (__kayo_fn_int_max __k_arg_0 __k_arg_1)); let __k_arg_3 ← (KayoBody.lift (__kayo_fn_attrs_fault attrs)); pure (__kayo_fn_int_max __k_arg_2 __k_arg_3)) | (KoreSentence.Axiom _ p attrs) => (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_pat_fault p)); let __k_arg_5 ← (KayoBody.lift (__kayo_fn_attrs_fault attrs)); pure (__kayo_fn_int_max __k_arg_4 __k_arg_5)) | (KoreSentence.Claim _ p attrs) => (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_pat_fault p)); let __k_arg_7 ← (KayoBody.lift (__kayo_fn_attrs_fault attrs)); pure (__kayo_fn_int_max __k_arg_6 __k_arg_7))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_module_fault (m : KoreModule) : Outcome Int :=
  ((match m with | (KoreModule.Module _ ss attrs) => (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (KayoBody.lift (__kayo_fn_attrs_fault attrs)); __k_fl_0.foldlM (fun acc s => (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_sentence_fault s)); pure (__kayo_fn_int_max acc __k_arg_2))) __k_fi_1)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_definition_fault (attrs : (List KoreApp)) (mods : (List KoreModule)) : Outcome Int :=
  ((do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (KayoBody.lift (__kayo_fn_attrs_fault attrs)); __k_fl_0.foldlM (fun acc m => (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_module_fault m)); pure (__kayo_fn_int_max acc __k_arg_2))) __k_fi_1) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_fault_code (fault : Int) : (Option String) :=
  (if (fault == FAULT_NON_ASCII) then (Option.some T492) else (if (fault == FAULT_CONTROL) then (Option.some T807) else Option.none))
def __kayo_law_fault_worst_is_associative (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) (c : Int) : Outcome Bool :=
  (if ((__kayo_fn_int_max a (__kayo_fn_int_max b c)) == (__kayo_fn_int_max (__kayo_fn_int_max a b) c)) then (do let __k_sc_1 ← (do let __k_sc_0 ← (if ((__kayo_fn_int_max a b) == FAULT_NONE) then (pure (decide (a >= FAULT_NONE))) else pure false); if __k_sc_0 then (pure (decide (b >= FAULT_NONE))) else pure false); if __k_sc_1 then (if (a == FAULT_NONE) then (pure (b == FAULT_NONE)) else pure false) else pure true) else pure false)

def law_fault_worst_is_associative : Prop :=
  ∀ (a : Int) (b : Int) (c : Int), __kayo_law_fault_worst_is_associative __KayoHooks.empty a b c = Outcome.ok true


end KayoSpec
