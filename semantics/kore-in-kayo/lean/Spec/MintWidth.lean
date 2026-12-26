module
public import Spec.MintWidthCmp
public import Spec.MintWidthCanon
public import Spec.BuiltinsInt
public import Spec.HookViews

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] section
inductive kayo_word_keyIn where
  | call_word_key (s : KoreSort)
inductive kayo_word_keyOut where
  | ret_word_key : String → kayo_word_keyOut
abbrev __kayo_req_word_key {ε : Type} (s : KoreSort) : KayoBody kayo_word_keyIn kayo_word_keyOut ε String :=
  KayoBody.bind (KayoBody.request (.call_word_key s)) fun
    | .ret_word_key v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_word_key (s : KoreSort) : KayoBody kayo_word_keyIn kayo_word_keyOut Empty String :=
  (match s with | (KoreSort.Var n) => (pure (KayoConcat.kConcat "?" n)) | (KoreSort.App n xs) => (do let __k_a_4 ← (do let __k_b_3 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ""); __k_fl_0.foldlM (fun acc x => (if (acc == "") then ((__kayo_req_word_key x)) else (do let __k_b_2 ← ((__kayo_req_word_key x)); pure (KayoConcat.kConcat (KayoConcat.kConcat acc ",") __k_b_2)))) __k_fi_1); pure (KayoConcat.kConcat (KayoConcat.kConcat n "{") __k_b_3)); pure (KayoConcat.kConcat __k_a_4 "}")))
def kayo_word_key_body : kayo_word_keyIn → KayoBody kayo_word_keyIn kayo_word_keyOut Empty kayo_word_keyOut
  | .call_word_key s => do let v ← __kayo_body_word_key s; pure (.ret_word_key v)
def kayo_word_key_step (r : kayo_word_keyIn → Outcome kayo_word_keyOut) (s : kayo_word_keyIn) := (kayo_word_key_body s).run r
theorem kayo_word_key_fuel_mono : FuelMono (runFuel kayo_word_key_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_word_key_body)
def __kayo_fn_word_key_fuel (fuel : Nat) (s : KoreSort) : Outcome String := do
  match ← runFuel kayo_word_key_step fuel (.call_word_key s) with
  | .ret_word_key v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_word_key := @__kayo_fn_word_key_fuel
def __kayo_fn_word_key (s : KoreSort) : Outcome String := __kayo_fn_word_key_fuel defaultFuel s
end
@[expose] def __kayo_fn_width_of (ws : Words) (s : KoreSort) : Outcome (Option Int) :=
  ((do let __k_k_0 ← (KayoBody.lift (__kayo_fn_word_key s)); pure (KayoMap.get (ws).widths __k_k_0)) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_print_word (x : Int) (w : Int) : String :=
  Id.run ((pure (KayoConcat.kConcat (KayoConcat.kConcat (toString (x : Int)) "p") (toString (w : Int)))) : Id String)
@[expose] def __kayo_fn_word_fits (w : Int) (i : Int) : Outcome Bool :=
  ((if (decide (i >= (0 : Int))) then (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_int_bits i)); pure (decide (__k_cmp_0 <= w))) else (if (decide (w >= (1 : Int))) then (do let __k_cmp_3 ← (do let __k_arg_2 ← (do let __k_a_1 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) i)); KayoLift.kLift (KayoInt.kSub __k_a_1 (1 : Int))); KayoBody.lift (__kayo_fn_int_bits __k_arg_2)); let __k_cmp_4 ← (KayoLift.kLift (KayoInt.kSub w (1 : Int))); pure (decide (__k_cmp_3 <= __k_cmp_4))) else pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_word_digits (t : String) : Outcome (Option Int) :=
  ((do let __k_if_0 ← (if (kayoStrStartsWith t "+") then pure true else (pure (kayoStrStartsWith t "-"))); if __k_if_0 then (pure Option.none) else (KayoBody.lift (__kayo_fn_int_literal t))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] section
inductive kayo_word_markersIn where
  | call_word_markers (s : String) (i : UInt64) («at» : UInt64) (n : Int) (__prev : Option Int)
inductive kayo_word_markersOut where
  | ret_word_markers : (UInt64 × Int) → kayo_word_markersOut
abbrev __kayo_req_word_markers {ε : Type} (s : String) (i : UInt64) («at» : UInt64) (n : Int) (__prev : Option Int) : KayoBody kayo_word_markersIn kayo_word_markersOut ε (UInt64 × Int) :=
  KayoBody.bind (KayoBody.request (.call_word_markers s i «at» n __prev)) fun
    | .ret_word_markers v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_word_markers (s : String) (i : UInt64) («at» : UInt64) (n : Int) (__prev : Option Int) : KayoBody kayo_word_markersIn kayo_word_markersOut Empty (UInt64 × Int) :=
  (do let __raw ← (KayoLift.kLift (KayoInt.kSub (UInt64.ofNat (s).utf8ByteSize) i)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (let __k_scrut_0 := (kayoStrByteAt s i); (match __k_scrut_0 with | Option.none => (pure («at», n)) | (Option.some b) => (do let __k_if_1 ← (if (b == (112 : UInt8)) then pure true else (pure (b == (80 : UInt8)))); if __k_if_1 then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd n (1 : Int))); (__kayo_req_word_markers s __k_arg_2 i __k_arg_3 (Option.some __dec))) else (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_word_markers s __k_arg_4 «at» n (Option.some __dec))))))))
def kayo_word_markers_body : kayo_word_markersIn → KayoBody kayo_word_markersIn kayo_word_markersOut Empty kayo_word_markersOut
  | .call_word_markers s i «at» n __prev => do let v ← __kayo_body_word_markers s i «at» n __prev; pure (.ret_word_markers v)
def kayo_word_markers_step (r : kayo_word_markersIn → Outcome kayo_word_markersOut) (s : kayo_word_markersIn) := (kayo_word_markers_body s).run r
theorem kayo_word_markers_fuel_mono : FuelMono (runFuel kayo_word_markers_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_word_markers_body)
def __kayo_worker_word_markers (fuel : Nat) (s : String) (i : UInt64) («at» : UInt64) (n : Int) (__prev : Option Int) : Outcome (UInt64 × Int) := do
  match ← runFuel kayo_word_markers_step fuel (.call_word_markers s i «at» n __prev) with
  | .ret_word_markers v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_fn_word_markers_fuel (fuel : Nat) (s : String) (i : UInt64) («at» : UInt64) (n : Int) : Outcome (UInt64 × Int) := __kayo_worker_word_markers fuel s i «at» n Option.none
def __kayo_fn_word_markers (s : String) (i : UInt64) («at» : UInt64) (n : Int) : Outcome (UInt64 × Int) := __kayo_fn_word_markers_fuel defaultFuel s i «at» n
end
@[expose] def __kayo_fn_word_parts (text : String) : Outcome (Option (Int × Int)) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_word_markers text (0 : UInt64) (0 : UInt64) (0 : Int))); (let __k_p1_6 := (__k_lv_0).1; let __k_p2_7 := (__k_lv_0).2; (let «at» := __k_p1_6; (let n := __k_p2_7; (if (n != (1 : Int)) then (pure Option.none) else (do let __k_scrut_5 ← (do let __k_t1_1 ← (KayoBody.lift (__kayo_fn_int_literal (kayoStrSlice text (0 : UInt64) «at»))); let __k_t2_4 ← (do let __k_arg_3 ← (do let __k_a_2 ← (KayoLift.kLift (KayoInt.kAdd «at» (1 : UInt64))); pure (kayoStrSlice text __k_a_2 (UInt64.ofNat (text).utf8ByteSize))); KayoBody.lift (__kayo_fn_word_digits __k_arg_3)); pure (__k_t1_1, __k_t2_4)); (match __k_scrut_5 with | ((Option.some i), (Option.some w)) => (pure (Option.some (i, w))) | _ => (pure Option.none)))))))) : KayoBody Unit Unit Empty (Option (Int × Int))).run (fun _ => .timeout)
@[expose] def __kayo_fn_word_residue (rs : (KayoMap String String)) : Bool :=
  Id.run ((pure ((KayoMap.get rs OUT_OF_RANGE) == (Option.some "residue"))) : Id Bool)
@[expose] def __kayo_fn_parse_word (rs : (KayoMap String String)) (w : Int) (text : String) : Outcome (Option Int) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_word_parts text)); (match __k_scrut_0 with | (Option.some (i, v)) => (do let __k_if_2 ← (if (v == w) then (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_word_fits w i)); if __k_sc_1 then pure true else (pure (__kayo_fn_word_residue rs))) else pure false); if __k_if_2 then (do let __k_arg_4 ← (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_pow2 w)); KayoLift.kLift (KayoInt.kRem i __k_b_3)); pure (Option.some __k_arg_4)) else (pure Option.none)) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_width_unruled (ws : Words) (s : KoreSort) : Outcome Bool :=
  ((do let __k_e_0 ← (KayoBody.lift (__kayo_fn_word_key s)); pure (KayoSet.contains (ws).conflicted __k_e_0)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_word_bodies (ss : (List KoreSentence)) : (List KorePattern) :=
  Id.run ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.Axiom _ p _) => (pure (Option.some p)) | (KoreSentence.Claim _ p _) => (pure (Option.some p)) | (KoreSentence.AliasDecl _ _ _ _ rhs _) => (pure (Option.some rhs)) | _ => (pure Option.none))))) : Id (List KorePattern))
@[expose] section
inductive kayo_word_dvs_ofIn where
  | call_word_dvs_of (p : KorePattern) (acc : (List (KoreSort × String)))
inductive kayo_word_dvs_ofOut where
  | ret_word_dvs_of : (List (KoreSort × String)) → kayo_word_dvs_ofOut
abbrev __kayo_req_word_dvs_of {ε : Type} (p : KorePattern) (acc : (List (KoreSort × String))) : KayoBody kayo_word_dvs_ofIn kayo_word_dvs_ofOut ε (List (KoreSort × String)) :=
  KayoBody.bind (KayoBody.request (.call_word_dvs_of p acc)) fun
    | .ret_word_dvs_of v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_word_dvs_of (p : KorePattern) (acc : (List (KoreSort × String))) : KayoBody kayo_word_dvs_ofIn kayo_word_dvs_ofOut Empty (List (KoreSort × String)) :=
  (match p with | (KorePattern.Dv s raw) => (do let __k_e_1 ← (do let __k_t2_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); pure (s, __k_t2_0)); pure (acc ++ [__k_e_1])) | _ => (do let __k_fl_2 ← (pure (__kayo_fn_children p)); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun a x => ((__kayo_req_word_dvs_of x a))) __k_fi_3))
def kayo_word_dvs_of_body : kayo_word_dvs_ofIn → KayoBody kayo_word_dvs_ofIn kayo_word_dvs_ofOut Empty kayo_word_dvs_ofOut
  | .call_word_dvs_of p acc => do let v ← __kayo_body_word_dvs_of p acc; pure (.ret_word_dvs_of v)
def kayo_word_dvs_of_step (r : kayo_word_dvs_ofIn → Outcome kayo_word_dvs_ofOut) (s : kayo_word_dvs_ofIn) := (kayo_word_dvs_of_body s).run r
theorem kayo_word_dvs_of_fuel_mono : FuelMono (runFuel kayo_word_dvs_of_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_word_dvs_of_body)
def __kayo_fn_word_dvs_of_fuel (fuel : Nat) (p : KorePattern) (acc : (List (KoreSort × String))) : Outcome (List (KoreSort × String)) := do
  match ← runFuel kayo_word_dvs_of_step fuel (.call_word_dvs_of p acc) with
  | .ret_word_dvs_of v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_word_dvs_of := @__kayo_fn_word_dvs_of_fuel
def __kayo_fn_word_dvs_of (p : KorePattern) (acc : (List (KoreSort × String))) : Outcome (List (KoreSort × String)) := __kayo_fn_word_dvs_of_fuel defaultFuel p acc
end
@[expose] def __kayo_fn_word_spelling (ws : Words) (rs : (KayoMap String String)) (s : KoreSort) (text : String) : Outcome Spelling :=
  ((do let __k_lv_0 ← (match s with | (KoreSort.App f [_]) => (pure (KayoSet.contains (ws).families f)) | _ => (pure false)); (let family := __k_lv_0; (if (!family) then (pure Spelling.Keep) else (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_word_parts text)); (match __k_scrut_1 with | Option.none => (pure Spelling.Keep) | (Option.some (i, v)) => (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_word_fits v i)); (let inside := __k_lv_2; (do let __k_if_4 ← (do let __k_sc_3 ← (if inside then (pure (decide (i >= (0 : Int)))) else pure false); if __k_sc_3 then (pure ((__kayo_fn_print_word i v) == text)) else pure false); if __k_if_4 then (pure Spelling.Keep) else (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_word_key s)); (let key := __k_lv_5; (do let __k_lv_7 ← (do let __k_sc_6 ← (if ((KayoMap.get (ws).widths key) == (Option.some v)) then (pure (!(KayoSet.contains (ws).unsettled key))) else pure false); if __k_sc_6 then (pure (decide (v <= PRINT_WIDTH))) else pure false); (let settled := __k_lv_7; (do let __k_if_8 ← (if settled then (if inside then pure true else (pure (__kayo_fn_word_residue rs))) else pure false); if __k_if_8 then (do let __k_ca_11 ← (do let __k_arg_10 ← (do let __k_b_9 ← (KayoBody.lift (__kayo_fn_pow2 v)); KayoLift.kLift (KayoInt.kRem i __k_b_9)); pure (__kayo_fn_print_word __k_arg_10 v)); pure (Spelling.Respell __k_ca_11)) else (if inside then (pure Spelling.Keep) else (do let __k_if_12 ← (if settled then (pure ((KayoMap.get rs OUT_OF_RANGE) == (Option.some "no-value"))) else pure false); if __k_if_12 then (pure Spelling.NoValue) else (do let __k_if_13 ← (if ((KayoMap.get rs OUT_OF_RANGE) == Option.none) then pure true else (pure (__kayo_fn_word_residue rs))); if __k_if_13 then (pure (Spelling.Ticket "mint-width")) else (pure (Spelling.Ticket OUT_OF_RANGE)))))))))))))))))) : KayoBody Unit Unit Empty Spelling).run (fun _ => .timeout)
@[expose] section
inductive kayo_word_first_ticketIn where
  | call_word_first_ticket (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern))
inductive kayo_word_first_ticketOut where
  | ret_word_first_ticket : (Option String) → kayo_word_first_ticketOut
abbrev __kayo_req_word_first_ticket {ε : Type} (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern)) : KayoBody kayo_word_first_ticketIn kayo_word_first_ticketOut ε (Option String) :=
  KayoBody.bind (KayoBody.request (.call_word_first_ticket ws rs ps)) fun
    | .ret_word_first_ticket v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_word_first_ticket (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern)) : KayoBody kayo_word_first_ticketIn kayo_word_first_ticketOut Empty (Option String) :=
  (let fams := (ws).families; (do let __k_lv_9 ← (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure ([] : List (KoreSort × String))); __k_fl_1.foldlM (fun acc p => (do let __k_fl_3 ← (KayoBody.lift (__kayo_fn_word_dvs_of p ([] : List (KoreSort × String)))); let __k_fi_4 ← (pure acc); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let a := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let s := __k_p1_7; (let text := __k_p2_8; (match s with | (KoreSort.App f [_]) => (if (KayoSet.contains fams f) then (pure (a ++ [(s, text)])) else (pure a)) | _ => (pure a)))))))) __k_fi_4)) __k_fi_2); (let lits := __k_lv_9; (do let __k_fl_10 ← (pure lits); let __k_fi_11 ← (pure Option.none); __k_fl_10.foldlM (fun __fold_acc __fold_elem => (let a := __fold_acc; (do let __k_lv_13 ← (pure __fold_elem); (let __k_p1_15 := (__k_lv_13).1; let __k_p2_16 := (__k_lv_13).2; (let s := __k_p1_15; (let text := __k_p2_16; (match a with | (Option.some _) => (pure a) | Option.none => (do let __k_scrut_14 ← (KayoBody.lift (__kayo_fn_word_spelling ws rs s text)); (match __k_scrut_14 with | (Spelling.Ticket t) => (pure (Option.some t)) | _ => (pure Option.none)))))))))) __k_fi_11))))
def kayo_word_first_ticket_body : kayo_word_first_ticketIn → KayoBody kayo_word_first_ticketIn kayo_word_first_ticketOut Empty kayo_word_first_ticketOut
  | .call_word_first_ticket ws rs ps => do let v ← __kayo_body_word_first_ticket ws rs ps; pure (.ret_word_first_ticket v)
def kayo_word_first_ticket_step (r : kayo_word_first_ticketIn → Outcome kayo_word_first_ticketOut) (s : kayo_word_first_ticketIn) := (kayo_word_first_ticket_body s).run r
theorem kayo_word_first_ticket_fuel_mono : FuelMono (runFuel kayo_word_first_ticket_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_word_first_ticket_body)
def __kayo_fn_word_first_ticket_fuel (fuel : Nat) (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern)) : Outcome (Option String) := do
  match ← runFuel kayo_word_first_ticket_step fuel (.call_word_first_ticket ws rs ps) with
  | .ret_word_first_ticket v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_word_first_ticket := @__kayo_fn_word_first_ticket_fuel
def __kayo_fn_word_first_ticket (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern)) : Outcome (Option String) := __kayo_fn_word_first_ticket_fuel defaultFuel ws rs ps
end
@[expose] def __kayo_fn_literal_ticket (ws : Words) (rs : (KayoMap String String)) (ss : (List KoreSentence)) (start : KorePattern) : Outcome (Option String) :=
  ((if (!(ws).present) then (pure Option.none) else (KayoBody.lift (__kayo_fn_word_first_ticket ws rs ((__kayo_fn_word_bodies ss) ++ [start])))) : KayoBody Unit Unit Empty (Option String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_word_respellIn where
  | call_word_respell (ws : Words) (rs : (KayoMap String String)) (p : KorePattern)
inductive kayo_word_respellOut where
  | ret_word_respell : KorePattern → kayo_word_respellOut
abbrev __kayo_req_word_respell {ε : Type} (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) : KayoBody kayo_word_respellIn kayo_word_respellOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_word_respell ws rs p)) fun
    | .ret_word_respell v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_word_respell (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) : KayoBody kayo_word_respellIn kayo_word_respellOut Empty KorePattern :=
  (match p with | (KorePattern.Dv s raw) => (do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_word_spelling ws rs s __k_arg_0)); (match __k_scrut_1 with | (Spelling.Respell t) => (pure (KorePattern.Dv s (KayoConcat.kConcat (KayoConcat.kConcat "\"" t) "\""))) | (Spelling.NoValue ) => (pure (KorePattern.Bottom s)) | _ => (pure (KorePattern.Dv s raw)))) | _ => (do let __k_arg_6 ← (do let __k_fl_2 ← (pure (__kayo_fn_children p)); kayoFilterMapGather (β := KorePattern) __k_fl_2 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_5 ← ((__kayo_req_word_respell ws rs x)); pure (Option.some __k_item_5))))); pure (__kayo_fn_with_children p __k_arg_6)))
def kayo_word_respell_body : kayo_word_respellIn → KayoBody kayo_word_respellIn kayo_word_respellOut Empty kayo_word_respellOut
  | .call_word_respell ws rs p => do let v ← __kayo_body_word_respell ws rs p; pure (.ret_word_respell v)
def kayo_word_respell_step (r : kayo_word_respellIn → Outcome kayo_word_respellOut) (s : kayo_word_respellIn) := (kayo_word_respell_body s).run r
theorem kayo_word_respell_fuel_mono : FuelMono (runFuel kayo_word_respell_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_word_respell_body)
def __kayo_fn_word_respell_fuel (fuel : Nat) (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_word_respell_step fuel (.call_word_respell ws rs p) with
  | .ret_word_respell v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_word_respell := @__kayo_fn_word_respell_fuel
def __kayo_fn_word_respell (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) : Outcome KorePattern := __kayo_fn_word_respell_fuel defaultFuel ws rs p
end
@[expose] def __kayo_fn_respell (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) : Outcome KorePattern :=
  ((if (!(ws).present) then (pure p) else (KayoBody.lift (__kayo_fn_word_respell ws rs p))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] def __kayo_fn_respell_sentences (ws : Words) (rs : (KayoMap String String)) (ss : (List KoreSentence)) : Outcome (List KoreSentence) :=
  ((if ((UInt64.ofNat (((ws).widths).entries).length) == (0 : UInt64)) then (pure ss) else (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := KoreSentence) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (do let __k_item_6 ← (match s with | (KoreSentence.Axiom ps p attrs) => (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_respell ws rs p)); pure (KoreSentence.Axiom ps __k_ca_3 attrs)) | (KoreSentence.Claim ps p attrs) => (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_respell ws rs p)); pure (KoreSentence.Claim ps __k_ca_4 attrs)) | (KoreSentence.AliasDecl h args r lhs rhs attrs) => (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_respell ws rs rhs)); pure (KoreSentence.AliasDecl h args r lhs __k_ca_5 attrs)) | _ => (pure s)); pure (Option.some __k_item_6)))))) : KayoBody Unit Unit Empty (List KoreSentence)).run (fun _ => .timeout)
def __kayo_fn_sort_decl_parts (s : KoreSentence) : (Option (String × ((List String) × (List KoreApp)))) :=
  (match s with | (KoreSentence.SortDecl n ps attrs) => (Option.some (n, (ps, attrs))) | (KoreSentence.HookedSortDecl n ps attrs) => (Option.some (n, (ps, attrs))) | _ => Option.none)
def __kayo_fn_word_family_list (ss : (List KoreSentence)) : KayoRes (List String) :=
  (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (let __k_scrut_3 := (__kayo_fn_sort_decl_parts s); (match __k_scrut_3 with | (Option.some (n, (_, attrs))) => (do let __k_if_5 ← (do let __k_cmp_4 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); pure (__k_cmp_4 == (Option.some MINT))); if __k_if_5 then (pure (Option.some n)) else (pure Option.none)) | Option.none => (pure Option.none))))))
def __kayo_fn_word_admitted (w : (Option Int)) : (Option Int) :=
  Id.run ((match w with | (Option.some v) => (do let __k_if_0 ← (if (decide (v > (0 : Int))) then (pure (decide (v <= MAX_WIDTH))) else pure false); if __k_if_0 then (pure (Option.some v)) else (pure Option.none)) | Option.none => (pure Option.none)) : Id (Option Int))
def __kayo_fn_word_add_suffix (m : (KayoMap String (List Int))) (key : String) (w : Int) : (KayoMap String (List Int)) :=
  Id.run ((let old := (KayoMap.getOr m key ([] : List Int)); (do let __k_if_3 ← (do let __k_fl_1 ← (pure old); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc v => (if acc then pure true else (pure (v == w)))) __k_fi_2); if __k_if_3 then (pure m) else (pure (KayoMap.insert m key (old ++ [w]))))) : Id (KayoMap String (List Int)))
def __kayo_fn_word_census (fams : (KayoSet String)) (ps : (List KorePattern)) (start : (KayoMap String (List Int))) : Outcome (KayoMap String (List Int)) :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure start); __k_fl_0.foldlM (fun acc p => (do let __k_fl_2 ← (KayoBody.lift (__kayo_fn_word_dvs_of p ([] : List (KoreSort × String)))); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let m := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_8 := (__k_lv_5).1; let __k_p2_9 := (__k_lv_5).2; (let s := __k_p1_8; (let text := __k_p2_9; (match s with | (KoreSort.App f [y]) => (if (KayoSet.contains fams f) then (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_word_parts text)); (match __k_scrut_6 with | (Option.some (_, w)) => (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_word_key y)); pure (__kayo_fn_word_add_suffix m __k_arg_7 w)) | Option.none => (pure m))) else (pure m)) | _ => (pure m)))))))) __k_fi_3)) __k_fi_1) : KayoBody Unit Unit Empty (KayoMap String (List Int))).run (fun _ => .timeout)
def __kayo_fn_word_nat_marked (attrs : (List KoreApp)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc a => (if acc then pure true else (match a with | (KoreApp.App n _ _) => (pure (n == "nat"))))) __k_fi_1) : Id Bool)
def __kayo_fn_word_silent (n : String) : Outcome Bool :=
  ((let __k_scrut_0 := (kayoStrStripPrefix n "Sort"); (match __k_scrut_0 with | Option.none => (pure true) | (Option.some d) => (if ((UInt64.ofNat (d).utf8ByteSize) == (0 : UInt64)) then pure true else (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_word_digits d)); pure (__k_cmp_1 == Option.none))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_word_conflicts (fams : (List String)) (sorts : (List (String × (List KoreApp)))) (full : (KayoMap String (List Int))) : Outcome (KayoSet String) :=
  ((do let __k_fl_0 ← (pure (full).entries); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun __fold_acc_1 __fold_elem_1 => (let acc := __fold_acc_1; (do let __k_lv_3 ← (pure __fold_elem_1); (let __k_p1_16 := (__k_lv_3).1; let __k_p2_17 := (__k_lv_3).2; (let arg := __k_p1_16; (let ws := __k_p2_17; (if (decide ((UInt64.ofNat (ws).length) < (2 : UInt64))) then (pure acc) else (do let __k_fl_4 ← (pure sorts); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun __fold_acc __fold_elem => (let a := __fold_acc; (do let __k_lv_7 ← (pure __fold_elem); (let __k_p1_14 := (__k_lv_7).1; let __k_p2_15 := (__k_lv_7).2; (let n := __k_p1_14; (let attrs := __k_p2_15; (do let __k_if_11 ← (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_word_key (KoreSort.App n ([] : List KoreSort)))); pure (__k_cmp_8 == arg)); if __k_sc_9 then (KayoBody.lift (__kayo_fn_word_silent n)) else pure false); if __k_sc_10 then (pure (!(__kayo_fn_word_nat_marked attrs))) else pure false); if __k_if_11 then (do let __k_fl_12 ← (pure fams); let __k_fi_13 ← (pure a); __k_fl_12.foldlM (fun b m => (pure (KayoSet.insert b (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat m "{") arg) "}")))) __k_fi_13) else (pure a)))))))) __k_fi_5)))))))) __k_fi_1) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_word_sole (xs : (List Int)) : (Option Int) :=
  (match xs with | [w] => (Option.some w) | _ => Option.none)
def __kayo_fn_word_literal_width (blocked : Bool) (c : (KayoMap String (List Int))) (key : String) : (Option Int) :=
  Id.run ((if blocked then (pure Option.none) else (pure (__kayo_fn_word_sole (KayoMap.getOr c key ([] : List Int))))) : Id (Option Int))
def __kayo_fn_compound (s : KoreSort) : Bool :=
  (match s with | (KoreSort.App _ xs) => (xs != []) | (KoreSort.Var _) => false)
def __kayo_fn_word_nested (fams : (KayoSet String)) (ps : (List KorePattern)) : Outcome (List KoreSort) :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun acc p => (do let __k_fl_2 ← (KayoBody.lift (__kayo_fn_word_dvs_of p ([] : List (KoreSort × String)))); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let ys := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_12 := (__k_lv_5).1; let __k_p2_13 := (__k_lv_5).2; (let s := __k_p1_12; (match s with | (KoreSort.App f [y]) => (do let __k_if_11 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (if (KayoSet.contains fams f) then (pure (__kayo_fn_compound y)) else pure false); if __k_sc_6 then (KayoBody.lift (__kayo_fn_ground y)) else pure false); if __k_sc_7 then (do let __k_nb_10 ← (do let __k_fl_8 ← (pure ys); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun b z => (if b then pure true else (pure (z == y)))) __k_fi_9); pure (!__k_nb_10)) else pure false); if __k_if_11 then (pure (ys ++ [y])) else (pure ys)) | _ => (pure ys))))))) __k_fi_3)) __k_fi_1) : KayoBody Unit Unit Empty (List KoreSort)).run (fun _ => .timeout)
def __kayo_fn_word_nullary_sorts (ss : (List KoreSentence)) : (List (String × (List KoreApp))) :=
  Id.run ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := (String × (List KoreApp))) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (let __k_scrut_3 := (__kayo_fn_sort_decl_parts s); (match __k_scrut_3 with | (Option.some (n, ([], attrs))) => (pure (Option.some (n, attrs))) | _ => (pure Option.none)))))) : Id (List (String × (List KoreApp))))
def __kayo_fn_word_parametric (applied : (KayoSet String)) (ss : (List KoreSentence)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.AliasDecl (KoreHead.Head n _) _ _ _ rhs _) => (if (KayoSet.contains applied n) then (do let __k_fl_2 ← (KayoBody.lift (__kayo_fn_word_dvs_of rhs ([] : List (KoreSort × String)))); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let a := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_9 := (__k_lv_5).1; let __k_p2_10 := (__k_lv_5).2; (let t := __k_p1_9; (let text := __k_p2_10; (if a then pure true else (do let __k_sc_7 ← (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_ground t)); pure (!__k_nb_6)); if __k_sc_7 then (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_word_parts text)); pure (__k_cmp_8 != Option.none)) else pure false)))))))) __k_fi_3) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_word_suffixes (blocked : Bool) (c : (KayoMap String (List Int))) (key : String) : Suffixes :=
  Id.run ((pure ({ known := (!blocked), all := (KayoMap.getOr c key ([] : List Int)) } : Suffixes)) : Id Suffixes)
def __kayo_fn_word_unary_families (ss : (List KoreSentence)) : KayoRes (List String) :=
  (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (let __k_scrut_3 := (__kayo_fn_sort_decl_parts s); (match __k_scrut_3 with | (Option.some (n, ([_], attrs))) => (do let __k_if_5 ← (do let __k_cmp_4 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); pure (__k_cmp_4 == (Option.some MINT))); if __k_if_5 then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none))))))
def __kayo_fn_word_positive (t : String) : Outcome (Option Int) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_word_digits t)); (match __k_scrut_0 with | (Option.some n) => (do let __k_if_1 ← (if (decide (n > (0 : Int))) then (pure ((toString (n : Int)) == t)) else pure false); if __k_if_1 then (pure (Option.some n)) else (pure Option.none)) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_word_name_width (n : String) : Outcome (Option Int) :=
  ((let __k_scrut_0 := (kayoStrStripPrefix n "Sort"); (match __k_scrut_0 with | (Option.some d) => (KayoBody.lift (__kayo_fn_word_positive d)) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_word_nat_width (attrs : (List KoreApp)) : Outcome (Option Int) :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure attrs); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let a := __fold_el_1; (match a with | (KoreApp.App n [] [(KorePattern.StrLit t)]) => (if (n == "nat") then (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_lit_body t)); pure (Option.some __k_arg_3)) else (pure Option.none)) | _ => (pure Option.none))))); (let texts := __k_lv_4; (match texts with | [t] => (KayoBody.lift (__kayo_fn_word_positive t)) | _ => (pure Option.none)))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_word_marks (mode : String) (n : String) (attrs : (List KoreApp)) : Outcome (Option Int) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_word_name_width n)); (let named := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_word_nat_width attrs)); (let counted := __k_lv_1; (if (mode == "by-name") then (pure named) else (if (mode == "by-nat") then (pure counted) else (if (named == counted) then (pure named) else (pure Option.none)))))))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_word_unmarked (mode : String) (n : String) (attrs : (List KoreApp)) : Outcome Bool :=
  ((do let __k_lv_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_word_silent n)); if __k_sc_0 then pure true else (if (mode != "by-name") then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_word_name_width n)); pure (__k_cmp_1 != Option.none)) else pure false)); (let named := __k_lv_2; (do let __k_lv_5 ← (do let __k_sc_4 ← (if (!(__kayo_fn_word_nat_marked attrs)) then pure true else (if (mode != "by-nat") then (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_word_nat_width attrs)); pure (__k_cmp_3 != Option.none)) else pure false)); if __k_sc_4 then pure true else (pure (mode == "by-name"))); (let counted := __k_lv_5; (if named then (pure counted) else pure false))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_word_width_under (mode : String) (rs : (KayoMap String String)) (lits : Suffixes) (n : String) (attrs : (List KoreApp)) : Outcome (Option Int) :=
  ((do let __k_lv_0 ← (if (lits).known then (pure (__kayo_fn_word_sole (lits).all)) else (pure Option.none)); (let sole := __k_lv_0; (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_word_marks mode n attrs)); (match __k_scrut_1 with | (Option.some w) => (let __k_scrut_2 := (KayoMap.get rs "mint-literal-suffix-against-marks"); (match __k_scrut_2 with | (Option.some "marks-width") => (pure (Option.some w)) | level => (do let __k_if_5 ← (if (lits).known then (do let __k_fl_3 ← (pure (lits).all); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun acc v => (if acc then (pure (v == w)) else pure false)) __k_fi_4) else pure false); if __k_if_5 then (pure (Option.some w)) else (if (level == (Option.some "literal-width")) then (pure sole) else (pure Option.none))))) | Option.none => (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_word_unmarked mode n attrs)); if __k_if_6 then (pure sole) else (pure Option.none)))))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_word_width (rs : (KayoMap String String)) (lits : Suffixes) (n : String) (attrs : (List KoreApp)) : Outcome (Option Int) :=
  ((KayoBody.lift (__kayo_fn_word_width_under (KayoMap.getOr rs "mint-kore-width" "by-name") rs lits n attrs)) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_word_table_of (fam_list : (List String)) (ss : (List KoreSentence)) (start : KorePattern) (rs : (KayoMap String String)) : Outcome Words :=
  ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure fam_list); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun a m => (pure (KayoSet.insert a m))) __k_fi_1); (let fams := __k_lv_2; (do let __k_lv_8 ← (do let __k_arg_7 ← (do let __k_fl_3 ← (pure ((__kayo_fn_word_bodies ss) ++ [start])); let __k_fi_4 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_3.foldlM (fun acc p => (do let __k_fl_5 ← (KayoBody.lift (__kayo_fn_references p)); let __k_fi_6 ← (pure acc); __k_fl_5.foldlM (fun a f => (pure (KayoSet.insert a f))) __k_fi_6)) __k_fi_4); KayoBody.lift (__kayo_fn_word_parametric __k_arg_7 ss)); (let blocked := __k_lv_8; (do let __k_lv_9 ← (KayoBody.lift (__kayo_fn_word_census fams (__kayo_fn_word_bodies ss) (KayoMap.empty : KayoMap String (List Int)))); (let text := __k_lv_9; (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_word_census fams [start] text)); (let full := __k_lv_10; (let sorts := (__kayo_fn_word_nullary_sorts ss); (do let __k_lv_13 ← (do let __k_sf_12 ← (if blocked then (pure (KayoSet.empty : KayoSet String)) else (KayoBody.lift (__kayo_fn_word_conflicts fam_list sorts full))); pure ({ present := true, families := fams, widths := (KayoMap.empty : KayoMap String Int), unsettled := (KayoSet.empty : KayoSet String), conflicted := __k_sf_12 } : Words)); (let empty := __k_lv_13; (do let __k_lv_28 ← (do let __k_fl_14 ← (KayoLift.kLift (__kayo_fn_word_unary_families ss)); let __k_fi_15 ← (pure empty); __k_fl_14.foldlM (fun acc m => (do let __k_fl_16 ← (KayoBody.lift (__kayo_fn_word_nested fams ((__kayo_fn_word_bodies ss) ++ [start]))); let __k_fi_17 ← (pure acc); __k_fl_16.foldlM (fun ws y => (do let __k_scrut_24 ← (do let __k_t1_20 ← (do let __k_arg_19 ← (do let __k_arg_18 ← (KayoBody.lift (__kayo_fn_word_key y)); pure (__kayo_fn_word_literal_width blocked full __k_arg_18)); pure (__kayo_fn_word_admitted __k_arg_19)); let __k_t2_23 ← (do let __k_arg_22 ← (do let __k_arg_21 ← (KayoBody.lift (__kayo_fn_word_key y)); pure (__kayo_fn_word_literal_width blocked text __k_arg_21)); pure (__kayo_fn_word_admitted __k_arg_22)); pure (__k_t1_20, __k_t2_23)); (match __k_scrut_24 with | ((Option.some w), before) => (do let __k_lv_25 ← (KayoBody.lift (__kayo_fn_word_key (KoreSort.App m [y]))); (let key := __k_lv_25; (do let __k_sf_27 ← (do let __k_if_26 ← (if (before != Option.none) then (pure (before != (Option.some w))) else pure false); if __k_if_26 then (pure (KayoSet.insert (ws).unsettled key)) else (pure (ws).unsettled)); pure ({ ws with widths := (KayoMap.insert (ws).widths key w), unsettled := __k_sf_27 } : Words)))) | _ => (pure ws)))) __k_fi_17)) __k_fi_15); (let nested := __k_lv_28; (do let __k_fl_29 ← (KayoLift.kLift (__kayo_fn_word_unary_families ss)); let __k_fi_30 ← (pure nested); __k_fl_29.foldlM (fun acc m => (do let __k_fl_31 ← (pure sorts); let __k_fi_32 ← (pure acc); __k_fl_31.foldlM (fun __fold_acc __fold_elem => (let ws := __fold_acc; (do let __k_lv_34 ← (pure __fold_elem); (let __k_p1_43 := (__k_lv_34).1; let __k_p2_44 := (__k_lv_34).2; (let n := __k_p1_43; (let attrs := __k_p2_44; (do let __k_lv_35 ← (KayoBody.lift (__kayo_fn_word_key (KoreSort.App m [(KoreSort.App n ([] : List KoreSort))]))); (let key := __k_lv_35; (do let __k_lv_36 ← (KayoBody.lift (__kayo_fn_word_key (KoreSort.App n ([] : List KoreSort)))); (let arg := __k_lv_36; (do let __k_scrut_38 ← (do let __k_arg_37 ← (KayoBody.lift (__kayo_fn_word_width rs (__kayo_fn_word_suffixes blocked full arg) n attrs)); pure (__kayo_fn_word_admitted __k_arg_37)); (match __k_scrut_38 with | (Option.some w) => (do let __k_lv_40 ← (do let __k_arg_39 ← (KayoBody.lift (__kayo_fn_word_width rs (__kayo_fn_word_suffixes blocked text arg) n attrs)); pure (__kayo_fn_word_admitted __k_arg_39)); (let before := __k_lv_40; (do let __k_sf_42 ← (do let __k_if_41 ← (if (before != Option.none) then (pure (before != (Option.some w))) else pure false); if __k_if_41 then (pure (KayoSet.insert (ws).unsettled key)) else (pure (ws).unsettled)); pure ({ ws with widths := (KayoMap.insert (ws).widths key w), unsettled := __k_sf_42 } : Words)))) | Option.none => (pure ws))))))))))))) __k_fi_32)) __k_fi_30)))))))))))))) : KayoBody Unit Unit Empty Words).run (fun _ => .timeout)
@[expose] def __kayo_fn_word_table (ss : (List KoreSentence)) (start : KorePattern) (rs : (KayoMap String String)) : Outcome Words :=
  ((do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_word_family_list ss)); (match __k_scrut_0 with | [] => (pure ({ present := false, families := (KayoSet.empty : KayoSet String), widths := (KayoMap.empty : KayoMap String Int), unsettled := (KayoSet.empty : KayoSet String), conflicted := (KayoSet.empty : KayoSet String) } : Words)) | fam_list => (KayoBody.lift (__kayo_fn_word_table_of fam_list ss start rs)))) : KayoBody Unit Unit Empty Words).run (fun _ => .timeout)
@[expose] def __kayo_fn_marked_width (ws : Words) (ss : (List KoreSentence)) (s : KoreSort) : Outcome (Option Int) :=
  ((do let __k_scrut_1 ← (do let __k_t1_0 ← (KayoBody.lift (__kayo_fn_width_of ws s)); pure (__k_t1_0, s)); (match __k_scrut_1 with | (Option.none, (KoreSort.App _ [(KoreSort.App n [])])) => (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_word_name_width n)); (let named := __k_lv_2; (do let __k_lv_9 ← (do let __k_fl_3 ← (pure (__kayo_fn_word_nullary_sorts ss)); let __k_fi_4 ← (pure Option.none); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let m := __k_p1_7; (let attrs := __k_p2_8; (if (m == n) then (KayoBody.lift (__kayo_fn_word_nat_width attrs)) else (pure acc)))))))) __k_fi_4); (let counted := __k_lv_9; (do let __k_arg_11 ← (do let __k_if_10 ← (if (counted == Option.none) then pure true else (pure (counted == named))); if __k_if_10 then (pure named) else (if (named == Option.none) then (pure counted) else (pure Option.none))); pure (__kayo_fn_word_admitted __k_arg_11)))))) | (w, _) => (pure w))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_suffix_outside (ss : (List KoreSentence)) (start : KorePattern) (rs : (KayoMap String String)) : Outcome Bool :=
  ((if ((KayoMap.get rs "mint-literal-suffix-against-marks") == (Option.some "marks-width")) then (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_word_table ss start rs)); (let ws := __k_lv_0; (if (ws).present then (do let __k_fl_1 ← (pure ((__kayo_fn_word_bodies ss) ++ [start])); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc p => (if acc then pure true else (do let __k_fl_3 ← (KayoBody.lift (__kayo_fn_word_dvs_of p ([] : List (KoreSort × String)))); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let out := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_10 := (__k_lv_6).1; let __k_p2_11 := (__k_lv_6).2; (let s := __k_p1_10; (let text := __k_p2_11; (if out then pure true else (do let __k_scrut_9 ← (do let __k_t1_7 ← (KayoBody.lift (__kayo_fn_width_of ws s)); let __k_t2_8 ← (KayoBody.lift (__kayo_fn_word_parts text)); pure (__k_t1_7, __k_t2_8)); (match __k_scrut_9 with | ((Option.some w), (Option.some (_, v))) => (pure (v != w)) | _ => (pure false)))))))))) __k_fi_4))) __k_fi_2) else pure false))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)

end KayoSpec
