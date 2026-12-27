module
public import Spec.Ast
public import Spec.BuiltinsInt

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_byte_fault (s : String) (idx : UInt64) : Int :=
  Id.run ((let __k_scrut_0 := (kayoStrByteAt s idx); (match __k_scrut_0 with | (Option.some b) => (if (decide (b >= (128 : UInt8))) then (pure FAULT_NON_ASCII) else (do let __k_if_1 ← (if (decide (b < (32 : UInt8))) then pure true else (pure (b == (127 : UInt8)))); if __k_if_1 then (pure FAULT_CONTROL) else (pure FAULT_NONE))) | Option.none => (pure FAULT_NONE))) : Id Int)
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
  (do let __raw ← (KayoLift.kLift (KayoInt.kSub (UInt64.ofNat (s).utf8ByteSize) i)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (let n := (UInt64.ofNat (s).utf8ByteSize); (do let __k_if_1 ← (if (decide (i >= n)) then pure true else (pure (acc == FAULT_NON_ASCII))); if __k_if_1 then (pure acc) else (do let __k_lv_4 ← (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (__kayo_fn_byte_fault s __k_arg_2)); pure (__kayo_fn_int_max (__kayo_fn_byte_fault s i) __k_arg_3)); (let g0 := __k_lv_4; (do let __k_lv_9 ← (do let __k_arg_6 ← (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kAdd i (2 : UInt64))); pure (__kayo_fn_byte_fault s __k_arg_5)); let __k_arg_8 ← (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kAdd i (3 : UInt64))); pure (__kayo_fn_byte_fault s __k_arg_7)); pure (__kayo_fn_int_max __k_arg_6 __k_arg_8)); (let g1 := __k_lv_9; (do let __k_lv_14 ← (do let __k_arg_11 ← (do let __k_arg_10 ← (KayoLift.kLift (KayoInt.kAdd i (4 : UInt64))); pure (__kayo_fn_byte_fault s __k_arg_10)); let __k_arg_13 ← (do let __k_arg_12 ← (KayoLift.kLift (KayoInt.kAdd i (5 : UInt64))); pure (__kayo_fn_byte_fault s __k_arg_12)); pure (__kayo_fn_int_max __k_arg_11 __k_arg_13)); (let g2 := __k_lv_14; (do let __k_lv_19 ← (do let __k_arg_16 ← (do let __k_arg_15 ← (KayoLift.kLift (KayoInt.kAdd i (6 : UInt64))); pure (__kayo_fn_byte_fault s __k_arg_15)); let __k_arg_18 ← (do let __k_arg_17 ← (KayoLift.kLift (KayoInt.kAdd i (7 : UInt64))); pure (__kayo_fn_byte_fault s __k_arg_17)); pure (__kayo_fn_int_max __k_arg_16 __k_arg_18)); (let g3 := __k_lv_19; (let chunk := (__kayo_fn_int_max (__kayo_fn_int_max g0 g1) (__kayo_fn_int_max g2 g3)); (do let __k_lv_23 ← (do let __k_if_22 ← (do let __k_cmp_21 ← (KayoLift.kLift (KayoInt.kSub n i)); pure (decide (__k_cmp_21 <= (8 : UInt64)))); if __k_if_22 then (pure n) else (KayoLift.kLift (KayoInt.kAdd i (8 : UInt64)))); (let next := __k_lv_23; ((__kayo_req_raw_fault_from s next (__kayo_fn_int_max acc chunk) (Option.some __dec))))))))))))))))))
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
inductive kayo_pat_fault_goIn where
  | call_pat_fault_go (todo : (List KorePattern)) (acc : Int)
inductive kayo_pat_fault_goOut where
  | ret_pat_fault_go : Int → kayo_pat_fault_goOut
abbrev __kayo_req_pat_fault_go {ε : Type} (todo : (List KorePattern)) (acc : Int) : KayoBody kayo_pat_fault_goIn kayo_pat_fault_goOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_pat_fault_go todo acc)) fun
    | .ret_pat_fault_go v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_pat_fault_go (todo : (List KorePattern)) (acc : Int) : KayoBody kayo_pat_fault_goIn kayo_pat_fault_goOut Empty Int :=
  (if (acc == FAULT_NON_ASCII) then (pure acc) else (match todo with | [] => (pure acc) | (p :: rest) => (match p with | (KorePattern.ElemVar _) => ((__kayo_req_pat_fault_go rest acc)) | (KorePattern.SetVar _) => ((__kayo_req_pat_fault_go rest acc)) | (KorePattern.App (KoreApp.App _ _ ps)) => ((__kayo_req_pat_fault_go (ps ++ rest) acc)) | (KorePattern.StrLit s) => (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_raw_fault s)); pure (__kayo_fn_int_max acc __k_arg_0)); (__kayo_req_pat_fault_go rest __k_arg_1)) | (KorePattern.Top _) => ((__kayo_req_pat_fault_go rest acc)) | (KorePattern.Bottom _) => ((__kayo_req_pat_fault_go rest acc)) | (KorePattern.Not _ x) => ((__kayo_req_pat_fault_go ([x] ++ rest) acc)) | (KorePattern.And _ xs) => ((__kayo_req_pat_fault_go (xs ++ rest) acc)) | (KorePattern.Or _ xs) => ((__kayo_req_pat_fault_go (xs ++ rest) acc)) | (KorePattern.Implies _ x y) => ((__kayo_req_pat_fault_go ([x, y] ++ rest) acc)) | (KorePattern.Iff _ x y) => ((__kayo_req_pat_fault_go ([x, y] ++ rest) acc)) | (KorePattern.Exists _ _ x) => ((__kayo_req_pat_fault_go ([x] ++ rest) acc)) | (KorePattern.Forall _ _ x) => ((__kayo_req_pat_fault_go ([x] ++ rest) acc)) | (KorePattern.Mu _ x) => ((__kayo_req_pat_fault_go ([x] ++ rest) acc)) | (KorePattern.Nu _ x) => ((__kayo_req_pat_fault_go ([x] ++ rest) acc)) | (KorePattern.Ceil _ _ x) => ((__kayo_req_pat_fault_go ([x] ++ rest) acc)) | (KorePattern.Floor _ _ x) => ((__kayo_req_pat_fault_go ([x] ++ rest) acc)) | (KorePattern.Equals _ _ x y) => ((__kayo_req_pat_fault_go ([x, y] ++ rest) acc)) | (KorePattern.In _ _ x y) => ((__kayo_req_pat_fault_go ([x, y] ++ rest) acc)) | (KorePattern.Next _ x) => ((__kayo_req_pat_fault_go ([x] ++ rest) acc)) | (KorePattern.Rewrites _ x y) => ((__kayo_req_pat_fault_go ([x, y] ++ rest) acc)) | (KorePattern.Dv _ v) => (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_raw_fault v)); pure (__kayo_fn_int_max acc __k_arg_2)); (__kayo_req_pat_fault_go rest __k_arg_3)) | (KorePattern.LeftAssoc (KoreApp.App _ _ ps)) => ((__kayo_req_pat_fault_go (ps ++ rest) acc)) | (KorePattern.RightAssoc (KoreApp.App _ _ ps)) => ((__kayo_req_pat_fault_go (ps ++ rest) acc)))))
def kayo_pat_fault_go_body : kayo_pat_fault_goIn → KayoBody kayo_pat_fault_goIn kayo_pat_fault_goOut Empty kayo_pat_fault_goOut
  | .call_pat_fault_go todo acc => do let v ← __kayo_body_pat_fault_go todo acc; pure (.ret_pat_fault_go v)
def kayo_pat_fault_go_step (r : kayo_pat_fault_goIn → Outcome kayo_pat_fault_goOut) (s : kayo_pat_fault_goIn) := (kayo_pat_fault_go_body s).run r
theorem kayo_pat_fault_go_fuel_mono : FuelMono (runFuel kayo_pat_fault_go_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pat_fault_go_body)
def __kayo_fn_pat_fault_go_fuel (fuel : Nat) (todo : (List KorePattern)) (acc : Int) : Outcome Int := do
  match ← runFuel kayo_pat_fault_go_step fuel (.call_pat_fault_go todo acc) with
  | .ret_pat_fault_go v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pat_fault_go := @__kayo_fn_pat_fault_go_fuel
def __kayo_fn_pat_fault_go (todo : (List KorePattern)) (acc : Int) : Outcome Int := __kayo_fn_pat_fault_go_fuel defaultFuel todo acc
end
@[expose] def __kayo_fn_app_fault (a : KoreApp) : Outcome Int :=
  ((match a with | (KoreApp.App _ _ ps) => (KayoBody.lift (__kayo_fn_pat_fault_go ps FAULT_NONE))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_attrs_fault (attrs : (List KoreApp)) : Outcome Int :=
  ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure FAULT_NONE); __k_fl_0.foldlM (fun acc a => (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_app_fault a)); pure (__kayo_fn_int_max acc __k_arg_2))) __k_fi_1) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_pat_fault (p : KorePattern) : Outcome Int :=
  ((KayoBody.lift (__kayo_fn_pat_fault_go [p] FAULT_NONE)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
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
