module
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsCollCanon
public import Spec.BuiltinsFloat
public import Spec.BuiltinsScalar

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_int_arg (th : Theory) (p : KorePattern) : Outcome (Option Int) :=
  ((match p with | (KorePattern.Dv s raw) => (if ((__kayo_fn_dv_domain th s) == (Option.some "INT.Int")) then (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_int_literal __k_arg_0)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_is_coll_key (key : String) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (kayoStrStartsWith key "LIST.") then pure true else (pure (kayoStrStartsWith key "SET."))); if __k_sc_0 then pure true else (pure (kayoStrStartsWith key "MAP."))) : Id Bool)
@[expose] def __kayo_fn_item_sort : KoreSort :=
  (KoreSort.App "SortKItem" [])
@[expose] def __kayo_fn_coll_at (th : Theory) (s : KoreSort) : (Option Coll) :=
  Id.run ((match s with | (KoreSort.App n []) => (pure (KayoMap.get (th).colls n)) | _ => (pure Option.none)) : Id (Option Coll))
def __kayo_fn_family_of_sort (th : Theory) (s : KoreSort) : (Option String) :=
  Id.run ((match s with | (KoreSort.App n []) => (let __k_scrut_0 := (KayoMap.get (th).sort_hooks n); (match __k_scrut_0 with | (Option.some h) => (if (h == "LIST.List") then (pure (Option.some "LIST")) else (if (h == "SET.Set") then (pure (Option.some "SET")) else (if (h == "MAP.Map") then (pure (Option.some "MAP")) else (pure Option.none)))) | Option.none => (pure Option.none))) | _ => (pure Option.none)) : Id (Option String))
def __kayo_fn_hooked_writers (th : Theory) (key : String) (args : (List KoreSort)) (r : KoreSort) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure ((th).syms).entries); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let n := __k_p1_6; (let info := __k_p2_7; (match info with | (SymInfo.Sym [] xs out) => (do let __k_if_5 ← (do let __k_sc_4 ← (if (out == r) then (pure (xs == args)) else pure false); if __k_sc_4 then (pure ((KayoMap.get (th).hooks n) == (Option.some key))) else pure false); if __k_if_5 then (pure (acc ++ [n])) else (pure acc)) | _ => (pure acc)))))))) __k_fi_1) : Id (List String))
def __kayo_fn_sole_writer (th : Theory) (key : String) (args : (List KoreSort)) (r : KoreSort) : String :=
  (match (__kayo_fn_hooked_writers th key args r) with | [n] => n | _ => "")
def __kayo_fn_partial_coll (th : Theory) (s : KoreSort) : (Option Coll) :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_family_of_sort th s); (match __k_scrut_0 with | (Option.some fam) => (do let __k_lv_1 ← (if (fam == "MAP") then (pure [(__kayo_fn_item_sort ), (__kayo_fn_item_sort )]) else (pure [(__kayo_fn_item_sort )])); (let items := __k_lv_1; (let e := (__kayo_fn_sole_writer th (KayoConcat.kConcat fam ".element") items s); (if (e == "") then (pure Option.none) else (pure (Option.some (Coll.Coll fam (__kayo_fn_sole_writer th (KayoConcat.kConcat fam ".unit") ([] : List KoreSort) s) e (__kayo_fn_sole_writer th (KayoConcat.kConcat fam ".concat") [s, s] s)))))))) | Option.none => (pure Option.none))) : Id (Option Coll))
def __kayo_fn_coll_or_partial (th : Theory) (s : KoreSort) : (Option Coll) :=
  (match (__kayo_fn_coll_at th s) with | (Option.some c) => (Option.some c) | Option.none => (__kayo_fn_partial_coll th s))
@[expose] def __kayo_fn_facts_read (th : Theory) : Bool :=
  Id.run ((if (!(th).explicit) then pure true else (if ((__kayo_fn_reading th "constructor-term-value-count") != Option.none) then (pure ((__kayo_fn_reading th "functional-attribute-meaning") != Option.none)) else pure false)) : Id Bool)
def __kayo_fn_is_partial (th : Theory) (s : KoreSort) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (th).partial_on then (pure ((__kayo_fn_coll_at th s) == Option.none)) else pure false); if __k_sc_0 then (pure ((__kayo_fn_partial_coll th s) != Option.none)) else pure false) : Id Bool)
def __kayo_fn_bool_out (r : KoreSort) (b : (Option Bool)) : KayoRes CollOut :=
  (match b with | (Option.some v) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.B v))); pure (CollOut.Val __k_ca_0)) | Option.none => (pure (CollOut.Halt (KoreEnd.Unsupported "coll-key"))))
@[expose] def __kayo_fn_elem_of (c : Coll) (xs : (List KorePattern)) : KorePattern :=
  (match c with | (Coll.Coll _ _ e _) => (KorePattern.App (KoreApp.App e [] xs)))
@[expose] def __kayo_fn_payload (p : KorePattern) : (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App _ _ xs)) => xs | _ => [])
@[expose] def __kayo_fn_item_of (p : KorePattern) : KorePattern :=
  (match (__kayo_fn_payload p) with | (x :: _) => x | _ => p)
def __kayo_fn_comm_active (th : Theory) : Bool :=
  Id.run ((let m := (__kayo_fn_reading th "constructor-attribute-meaning"); (if (m == (Option.some "constructors-unless-equated")) then pure true else (pure (m == (Option.some "constructors-for-sort"))))) : Id Bool)
def __kayo_fn_is_comm_ctor (th : Theory) (f : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) (_ :: [_]) _ attrs) => (do let __k_sc_3 ← (do let __k_sc_2 ← (if (n == f) then (pure (__kayo_fn_bare attrs "constructor")) else pure false); if __k_sc_2 then (pure (__kayo_fn_bare attrs "comm")) else pure false); if __k_sc_3 then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
@[expose] section
inductive kayo_comm_sameIn where
  | call_comm_same (th : Theory) (x : KorePattern) (y : KorePattern)
  | call_same_item (th : Theory) (x : KorePattern) (y : KorePattern)
inductive kayo_comm_sameOut where
  | ret_comm_same : Bool → kayo_comm_sameOut
  | ret_same_item : (Option Bool) → kayo_comm_sameOut
abbrev __kayo_req_comm_same {ε : Type} (th : Theory) (x : KorePattern) (y : KorePattern) : KayoBody kayo_comm_sameIn kayo_comm_sameOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_comm_same th x y)) fun
    | .ret_comm_same v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_same_item {ε : Type} (th : Theory) (x : KorePattern) (y : KorePattern) : KayoBody kayo_comm_sameIn kayo_comm_sameOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_same_item th x y)) fun
    | .ret_same_item v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_comm_same (th : Theory) (x : KorePattern) (y : KorePattern) : KayoBody kayo_comm_sameIn kayo_comm_sameOut Empty Bool :=
  (let __k_scrut_0 := (x, y); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App f fs (x1 :: [x2]))), (KorePattern.App (KoreApp.App g gs (y1 :: [y2])))) => (do let __k_sc_2 ← (do let __k_sc_1 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_1 then (pure (__kayo_fn_is_comm_ctor th f)) else pure false); if __k_sc_2 then (do let __k_sc_6 ← (do let __k_sc_4 ← (do let __k_cmp_3 ← ((__kayo_req_same_item th x1 y1)); pure (__k_cmp_3 == (Option.some true))); if __k_sc_4 then (do let __k_cmp_5 ← ((__kayo_req_same_item th x2 y2)); pure (__k_cmp_5 == (Option.some true))) else pure false); if __k_sc_6 then pure true else (do let __k_sc_8 ← (do let __k_cmp_7 ← ((__kayo_req_same_item th x1 y2)); pure (__k_cmp_7 == (Option.some true))); if __k_sc_8 then (do let __k_cmp_9 ← ((__kayo_req_same_item th x2 y1)); pure (__k_cmp_9 == (Option.some true))) else pure false)) else pure false) | _ => (pure false)))
def __kayo_body_same_item (th : Theory) (x : KorePattern) (y : KorePattern) : KayoBody kayo_comm_sameIn kayo_comm_sameOut Empty (Option Bool) :=
  (do let __k_scrut_1 ← (do let __k_t1_0 ← (KayoBody.lift (__kayo_fn_same_value th x y)); pure (__k_t1_0, (x, y))); (match __k_scrut_1 with | (Option.none, ((KorePattern.Dv s raw), (KorePattern.Dv t w))) => (do let __k_if_2 ← (if (s == t) then (pure ((__kayo_fn_dv_domain th s) == (Option.some "FLOAT.Float"))) else pure false); if __k_if_2 then (KayoBody.lift (__kayo_fn_nan_items_same raw w)) else (pure Option.none)) | (Option.none, (_, _)) => (do let __k_if_3 ← (if (__kayo_fn_comm_active th) then ((__kayo_req_comm_same th x y)) else pure false); if __k_if_3 then (pure (Option.some true)) else (pure Option.none)) | (same, (_, _)) => (pure same)))
def kayo_comm_same_body : kayo_comm_sameIn → KayoBody kayo_comm_sameIn kayo_comm_sameOut Empty kayo_comm_sameOut
  | .call_comm_same th x y => do let v ← __kayo_body_comm_same th x y; pure (.ret_comm_same v)
  | .call_same_item th x y => do let v ← __kayo_body_same_item th x y; pure (.ret_same_item v)
def kayo_comm_same_step (r : kayo_comm_sameIn → Outcome kayo_comm_sameOut) (s : kayo_comm_sameIn) := (kayo_comm_same_body s).run r
theorem kayo_comm_same_fuel_mono : FuelMono (runFuel kayo_comm_same_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_comm_same_body)
theorem kayo_comm_same_step_eq (__r : kayo_comm_sameIn → Outcome kayo_comm_sameOut) (th : Theory) (x : KorePattern) (y : KorePattern) :
    kayo_comm_same_step __r (.call_comm_same th x y) =
      KayoProg.run (do let v ← __kayo_body_comm_same th x y; pure (.ret_comm_same v)) __r := rfl
abbrev kayo_same_itemIn := kayo_comm_sameIn
abbrev kayo_same_itemOut := kayo_comm_sameOut
abbrev kayo_same_item_step := kayo_comm_same_step
theorem kayo_same_item_fuel_mono : FuelMono (runFuel kayo_same_item_step) := kayo_comm_same_fuel_mono
theorem kayo_same_item_step_eq (__r : kayo_comm_sameIn → Outcome kayo_comm_sameOut) (th : Theory) (x : KorePattern) (y : KorePattern) :
    kayo_same_item_step __r (.call_same_item th x y) =
      KayoProg.run (do let v ← __kayo_body_same_item th x y; pure (.ret_same_item v)) __r := rfl
def __kayo_fn_comm_same_fuel (fuel : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_comm_same_step fuel (.call_comm_same th x y) with
  | .ret_comm_same v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_comm_same := @__kayo_fn_comm_same_fuel
def __kayo_fn_comm_same (th : Theory) (x : KorePattern) (y : KorePattern) : Outcome Bool := __kayo_fn_comm_same_fuel defaultFuel th x y
def __kayo_fn_same_item_fuel (fuel : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) : Outcome (Option Bool) := do
  match ← runFuel kayo_comm_same_step fuel (.call_same_item th x y) with
  | .ret_same_item v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_same_item := @__kayo_fn_same_item_fuel
def __kayo_fn_same_item (th : Theory) (x : KorePattern) (y : KorePattern) : Outcome (Option Bool) := __kayo_fn_same_item_fuel defaultFuel th x y
end
@[expose] def __kayo_fn_seek (th : Theory) (x : KorePattern) (elems : (List KorePattern)) : Outcome Seek :=
  ((do let __k_fl_0 ← (pure elems); let __k_fi_1 ← (pure Seek.Miss); __k_fl_0.foldlM (fun acc e => (match acc with | (Seek.Hit _) => (pure acc) | _ => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_same_item th x (__kayo_fn_item_of e))); (match __k_scrut_2 with | (Option.some true) => (pure (Seek.Hit e)) | (Option.some false) => (pure acc) | Option.none => (pure Seek.Unsure))))) __k_fi_1) : KayoBody Unit Unit Empty Seek).run (fun _ => .timeout)
def __kayo_fn_member (th : Theory) (x : KorePattern) (es : (List KorePattern)) : Outcome (Option Bool) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_seek th x es)); (match __k_scrut_0 with | (Seek.Hit _) => (pure (Option.some true)) | (Seek.Miss ) => (pure (Option.some false)) | (Seek.Unsure ) => (pure Option.none))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
def __kayo_fn_keep_where (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (inside : Bool) : Outcome (Option (List KorePattern)) :=
  ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (Option.some ([] : List KorePattern))); __k_fl_0.foldlM (fun acc x => (match acc with | Option.none => (pure acc) | (Option.some kept) => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_member th (__kayo_fn_item_of x) ys)); (match __k_scrut_2 with | (Option.some found) => (if (found == inside) then (pure (Option.some (kept ++ [x]))) else (pure acc)) | Option.none => (pure Option.none))))) __k_fi_1) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
@[expose] def __kayo_fn_chain (c : Coll) (items : (List KorePattern)) : KayoRes KorePattern :=
  (match c with | (Coll.Coll _ u _ k) => (let __k_scrut_0 := (items).reverse; (match __k_scrut_0 with | [] => (pure (KorePattern.App (KoreApp.App u ([] : List KoreSort) ([] : List KorePattern)))) | (last :: rest) => (do let __k_fl_1 ← (pure rest); let __k_fi_2 ← (pure last); __k_fl_1.foldlM (fun acc x => (pure (KorePattern.App (KoreApp.App k ([] : List KoreSort) [x, acc])))) __k_fi_2))))
@[expose] def __kayo_fn_fam_of (c : Coll) : String :=
  (match c with | (Coll.Coll fam _ _ _) => fam)
@[expose] def __kayo_fn_write_coll (c : Coll) (items : (List KorePattern)) : Outcome KorePattern :=
  ((if ((__kayo_fn_fam_of c) == "LIST") then (KayoLift.kLift (__kayo_fn_chain c items)) else (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_sort_pats items)); KayoLift.kLift (__kayo_fn_chain c __k_arg_0))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_kept_out (c : Coll) (kept : (Option (List KorePattern))) : Outcome CollOut :=
  ((match kept with | (Option.some xs) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_write_coll c xs)); pure (CollOut.Val __k_ca_0)) | Option.none => (pure (CollOut.Halt (KoreEnd.Unsupported "coll-key")))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_decided (th : Theory) (param : String) (entry : String) (want : String) : (Option CollOut) :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_reading th param); (match __k_scrut_0 with | (Option.some v) => (if (v == want) then (pure Option.none) else (do let __k_if_1 ← (if (v == "no-value") then pure true else (pure (v == "empty-no-value"))); if __k_if_1 then (pure (Option.some CollOut.NoVal)) else (pure (Option.some (CollOut.Halt (KoreEnd.Unsupported (KayoConcat.kConcat "reading:" param))))))) | Option.none => (pure (Option.some (CollOut.Halt (KoreEnd.Open [entry])))))) : Id (Option CollOut))
def __kayo_fn_off_range (th : Theory) : CollOut :=
  (match (__kayo_fn_decided th "list-off-range" T356 "") with | (Option.some o) => o | Option.none => (CollOut.NoVal ))
@[expose] def __kayo_fn_sizes (xs : (List KorePattern)) : Int :=
  Id.run ((pure (Int.ofNat (UInt64.ofNat (xs).length).toNat)) : Id Int)
def __kayo_fn_list_get (th : Theory) (es : (List KorePattern)) (i : Int) : KayoRes CollOut :=
  (let n := (__kayo_fn_sizes es); (do let __k_if_1 ← (if (decide (i >= (0 : Int))) then (pure (decide (i < n))) else pure false); if __k_if_1 then (pure (CollOut.Val (__kayo_fn_item_of (kayoListGetOr es (UInt64.ofInt i) (KorePattern.Top (KoreSort.Var "_")))))) else (do let __k_if_3 ← (if (decide (i < (0 : Int))) then (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kAdd n i)); pure (decide (__k_cmp_2 >= (0 : Int)))) else pure false); if __k_if_3 then (do let __k_ca_7 ← (do let __k_arg_6 ← (do let __k_i_5 ← (do let __k_iv_4 ← (KayoLift.kLift (KayoInt.kAdd n i)); pure (UInt64.ofInt __k_iv_4)); pure (kayoListGetOr es __k_i_5 (KorePattern.Top (KoreSort.Var "_")))); pure (__kayo_fn_item_of __k_arg_6)); pure (CollOut.Val __k_ca_7)) else (pure (__kayo_fn_off_range th)))))
@[expose] def __kayo_fn_value_of (p : KorePattern) : KorePattern :=
  (match (__kayo_fn_payload p) with | (_ :: [v]) => v | _ => p)
def __kayo_fn_coll_item1 (th : Theory) (key : String) (c : Coll) (xs : (List KorePattern)) (k : KorePattern) : Outcome CollOut :=
  ((if (key == "LIST.get") then (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_int_arg th k)); (match __k_scrut_0 with | (Option.some i) => (KayoLift.kLift (__kayo_fn_list_get th xs i)) | Option.none => (pure CollOut.Stuck))) else (if (key == "MAP.lookup") then (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_seek th k xs)); (match __k_scrut_1 with | (Seek.Hit e) => (pure (CollOut.Val (__kayo_fn_value_of e))) | (Seek.Miss ) => (pure CollOut.NoVal) | (Seek.Unsure ) => (pure (CollOut.Halt (KoreEnd.Unsupported "coll-key"))))) else (if (key == "MAP.remove") then (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_keep_where th xs [(__kayo_fn_elem_of c [k])] false)); KayoBody.lift (__kayo_fn_kept_out c __k_arg_2)) else (pure CollOut.Stuck)))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_drop_n (xs : (List KorePattern)) (n : Int) : (List KorePattern) :=
  Id.run ((pure (kayoListDrop xs (UInt64.ofInt n))) : Id (List KorePattern))
def __kayo_fn_take_n (xs : (List KorePattern)) (n : Int) : (List KorePattern) :=
  Id.run ((pure (kayoListTake xs (UInt64.ofInt n))) : Id (List KorePattern))
def __kayo_fn_list_range (th : Theory) (c : Coll) (es : (List KorePattern)) (a : Int) (b : Int) : Outcome CollOut :=
  ((let n := (__kayo_fn_sizes es); (do let __k_if_3 ← (do let __k_sc_1 ← (if (decide (a >= (0 : Int))) then (pure (decide (b >= (0 : Int)))) else pure false); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kAdd a b)); pure (decide (__k_cmp_2 <= n))) else pure false); if __k_if_3 then (do let __k_ca_7 ← (do let __k_arg_6 ← (do let __k_arg_5 ← (do let __k_a_4 ← (KayoLift.kLift (KayoInt.kSub n a)); KayoLift.kLift (KayoInt.kSub __k_a_4 b)); pure (__kayo_fn_take_n (__kayo_fn_drop_n es a) __k_arg_5)); KayoBody.lift (__kayo_fn_write_coll c __k_arg_6)); pure (CollOut.Val __k_ca_7)) else (pure (__kayo_fn_off_range th)))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_from_back (th : Theory) : (Option CollOut) :=
  (__kayo_fn_decided th "list-off-range" T356 "from-back-update")
def __kayo_fn_splice (xs : (List KorePattern)) (i : Int) (ys : (List KorePattern)) : (List KorePattern) :=
  Id.run ((pure (((__kayo_fn_take_n xs i) ++ ys) ++ (__kayo_fn_drop_n xs ((i : Int) + (__kayo_fn_sizes ys))))) : Id (List KorePattern))
def __kayo_checked_splice (xs : (List KorePattern)) (i : Int) (ys : (List KorePattern)) : KayoRes (List KorePattern) :=
  (do let __k_b_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (__kayo_fn_sizes ys))); pure (__kayo_fn_drop_n xs __k_arg_0)); pure (((__kayo_fn_take_n xs i) ++ ys) ++ __k_b_1))
def __kayo_fn_list_update (th : Theory) (c : Coll) (es : (List KorePattern)) (i : Int) (v : KorePattern) : Outcome CollOut :=
  ((let n := (__kayo_fn_sizes es); (do let __k_if_1 ← (if (decide (i >= (0 : Int))) then (pure (decide (i < n))) else pure false); if __k_if_1 then (do let __k_ca_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_checked_splice es i [(__kayo_fn_elem_of c [v])])); KayoBody.lift (__kayo_fn_write_coll c __k_arg_2)); pure (CollOut.Val __k_ca_3)) else (do let __k_if_5 ← (if (decide (i < (0 : Int))) then (do let __k_cmp_4 ← (KayoLift.kLift (KayoInt.kAdd n i)); pure (decide (__k_cmp_4 >= (0 : Int)))) else pure false); if __k_if_5 then (let __k_scrut_6 := (__kayo_fn_from_back th); (match __k_scrut_6 with | (Option.some o) => (pure o) | Option.none => (do let __k_ca_9 ← (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kAdd n i)); KayoLift.kLift (__kayo_checked_splice es __k_arg_7 [(__kayo_fn_elem_of c [v])])); KayoBody.lift (__kayo_fn_write_coll c __k_arg_8)); pure (CollOut.Val __k_ca_9)))) else (pure (__kayo_fn_off_range th))))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_map_put (th : Theory) (c : Coll) (xs : (List KorePattern)) (k : KorePattern) (v : KorePattern) : Outcome (Option (List KorePattern)) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_keep_where th xs [(__kayo_fn_elem_of c [k, v])] false)); (match __k_scrut_0 with | (Option.some rest) => (pure (Option.some (rest ++ [(__kayo_fn_elem_of c [k, v])]))) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
def __kayo_fn_coll_item2 (th : Theory) (key : String) (c : Coll) (xs : (List KorePattern)) (k : KorePattern) (v : KorePattern) : Outcome CollOut :=
  ((if (key == "MAP.lookupOrDefault") then (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_seek th k xs)); (match __k_scrut_0 with | (Seek.Hit e) => (pure (CollOut.Val (__kayo_fn_value_of e))) | (Seek.Miss ) => (pure (CollOut.Val v)) | (Seek.Unsure ) => (pure (CollOut.Halt (KoreEnd.Unsupported "coll-key"))))) else (if (key == "MAP.update") then (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_map_put th c xs k v)); (match __k_scrut_1 with | (Option.some ys) => (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_write_coll c ys)); pure (CollOut.Val __k_ca_2)) | Option.none => (pure (CollOut.Halt (KoreEnd.Unsupported "coll-key"))))) else (if (key == "LIST.update") then (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_int_arg th k)); (match __k_scrut_3 with | (Option.some i) => (KayoBody.lift (__kayo_fn_list_update th c xs i v)) | Option.none => (pure CollOut.Stuck))) else (if (key == "LIST.range") then (do let __k_scrut_6 ← (do let __k_t1_4 ← (KayoBody.lift (__kayo_fn_int_arg th k)); let __k_t2_5 ← (KayoBody.lift (__kayo_fn_int_arg th v)); pure (__k_t1_4, __k_t2_5)); (match __k_scrut_6 with | ((Option.some a), (Option.some m)) => (KayoBody.lift (__kayo_fn_list_range th c xs a m)) | _ => (pure CollOut.Stuck))) else (pure CollOut.Stuck))))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
@[expose] section
inductive kayo_repeatIn where
  | call_repeat (x : KorePattern) (n : Int) (acc : (List KorePattern))
inductive kayo_repeatOut where
  | ret_repeat : (List KorePattern) → kayo_repeatOut
abbrev __kayo_req_repeat {ε : Type} (x : KorePattern) (n : Int) (acc : (List KorePattern)) : KayoBody kayo_repeatIn kayo_repeatOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_repeat x n acc)) fun
    | .ret_repeat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_repeat (x : KorePattern) (n : Int) (acc : (List KorePattern)) : KayoBody kayo_repeatIn kayo_repeatOut Empty (List KorePattern) :=
  (if (decide (n <= (0 : Int))) then (pure acc) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub n (1 : Int))); (__kayo_req_repeat x __k_arg_0 (acc ++ [x]))))
def kayo_repeat_body : kayo_repeatIn → KayoBody kayo_repeatIn kayo_repeatOut Empty kayo_repeatOut
  | .call_repeat x n acc => do let v ← __kayo_body_repeat x n acc; pure (.ret_repeat v)
def kayo_repeat_step (r : kayo_repeatIn → Outcome kayo_repeatOut) (s : kayo_repeatIn) := (kayo_repeat_body s).run r
theorem kayo_repeat_fuel_mono : FuelMono (runFuel kayo_repeat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_repeat_body)
def __kayo_fn_repeat_fuel (fuel : Nat) (x : KorePattern) (n : Int) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_repeat_step fuel (.call_repeat x n acc) with
  | .ret_repeat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_repeat := @__kayo_fn_repeat_fuel
def __kayo_fn_repeat (x : KorePattern) (n : Int) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_repeat_fuel defaultFuel x n acc
end
def __kayo_fn_list_fill (th : Theory) (c : Coll) (es : (List KorePattern)) (i : Int) (k : Int) (v : KorePattern) : Outcome CollOut :=
  ((let n := (__kayo_fn_sizes es); (if (decide (k < (0 : Int))) then (do let __k_if_2 ← (if (decide (i >= (0 : Int))) then (do let __k_cmp_1 ← (KayoLift.kLift (KayoInt.kAdd i k)); pure (decide (__k_cmp_1 <= n))) else pure false); if __k_if_2 then (pure (__kayo_fn_unwrap_or (__kayo_fn_decided th "list-fill-negative-length" T799 "") CollOut.NoVal)) else (pure (__kayo_fn_off_range th))) else (if (decide (k > MAX_MADE)) then (pure (CollOut.Halt (KoreEnd.Unsupported "host-size"))) else (do let __k_if_4 ← (if (decide (i >= (0 : Int))) then (do let __k_cmp_3 ← (KayoLift.kLift (KayoInt.kAdd i k)); pure (decide (__k_cmp_3 <= n))) else pure false); if __k_if_4 then (do let __k_ca_7 ← (do let __k_arg_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_repeat (__kayo_fn_elem_of c [v]) k ([] : List KorePattern))); KayoLift.kLift (__kayo_checked_splice es i __k_arg_5)); KayoBody.lift (__kayo_fn_write_coll c __k_arg_6)); pure (CollOut.Val __k_ca_7)) else (do let __k_if_11 ← (do let __k_sc_9 ← (if (decide (i < (0 : Int))) then (do let __k_cmp_8 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) n)); pure (decide (__k_cmp_8 <= i))) else pure false); if __k_sc_9 then (do let __k_cmp_10 ← (KayoLift.kLift (KayoInt.kAdd i k)); pure (decide (__k_cmp_10 <= (0 : Int)))) else pure false); if __k_if_11 then (do let __k_arg_16 ← (do let __k_ca_15 ← (do let __k_arg_14 ← (do let __k_arg_12 ← (KayoLift.kLift (KayoInt.kAdd n i)); let __k_arg_13 ← (KayoBody.lift (__kayo_fn_repeat (__kayo_fn_elem_of c [v]) k ([] : List KorePattern))); KayoLift.kLift (__kayo_checked_splice es __k_arg_12 __k_arg_13)); KayoBody.lift (__kayo_fn_write_coll c __k_arg_14)); pure (CollOut.Val __k_ca_15)); pure (__kayo_fn_unwrap_or (__kayo_fn_from_back th) __k_arg_16)) else (pure (__kayo_fn_off_range th))))))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_coll_item3 (th : Theory) (key : String) (c : Coll) (xs : (List KorePattern)) (k : KorePattern) (n : KorePattern) (v : KorePattern) : Outcome CollOut :=
  ((if (key == "LIST.fill") then (do let __k_scrut_2 ← (do let __k_t1_0 ← (KayoBody.lift (__kayo_fn_int_arg th k)); let __k_t2_1 ← (KayoBody.lift (__kayo_fn_int_arg th n)); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_2 with | ((Option.some i), (Option.some m)) => (KayoBody.lift (__kayo_fn_list_fill th c xs i m v)) | _ => (pure CollOut.Stuck))) else (pure CollOut.Stuck)) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
@[expose] section
inductive kayo_list_countIn where
  | call_list_count (th : Theory) (p : KorePattern)
inductive kayo_list_countOut where
  | ret_list_count : (Option Int) → kayo_list_countOut
abbrev __kayo_req_list_count {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_list_countIn kayo_list_countOut ε (Option Int) :=
  KayoBody.bind (KayoBody.request (.call_list_count th p)) fun
    | .ret_list_count v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_list_count (th : Theory) (p : KorePattern) : KayoBody kayo_list_countIn kayo_list_countOut Empty (Option Int) :=
  (match p with | (KorePattern.App (KoreApp.App f [] ps)) => (let __k_scrut_0 := ((KayoMap.getOr (th).hooks f ""), ps); (match __k_scrut_0 with | ("LIST.unit", []) => (pure (Option.some (0 : Int))) | ("LIST.element", [_]) => (pure (Option.some (1 : Int))) | ("LIST.make", (n :: [_])) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_int_arg th n)); (match __k_scrut_1 with | (Option.some k) => (if (decide (k >= (0 : Int))) then (pure (Option.some k)) else (pure Option.none)) | Option.none => (pure Option.none))) | ("LIST.concat", (a :: [b])) => (do let __k_scrut_4 ← (do let __k_t1_2 ← ((__kayo_req_list_count th a)); let __k_t2_3 ← ((__kayo_req_list_count th b)); pure (__k_t1_2, __k_t2_3)); (match __k_scrut_4 with | ((Option.some m), (Option.some n)) => (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kAdd m n)); pure (Option.some __k_arg_5)) | _ => (pure Option.none))) | ("LIST.range", (a :: (i :: [j]))) => (do let __k_scrut_10 ← (do let __k_t1_6 ← ((__kayo_req_list_count th a)); let __k_t2_9 ← (do let __k_t1_7 ← (KayoBody.lift (__kayo_fn_int_arg th i)); let __k_t2_8 ← (KayoBody.lift (__kayo_fn_int_arg th j)); pure (__k_t1_7, __k_t2_8)); pure (__k_t1_6, __k_t2_9)); (match __k_scrut_10 with | ((Option.some n), ((Option.some m), (Option.some k))) => (do let __k_if_14 ← (do let __k_sc_11 ← (if (decide (m >= (0 : Int))) then (pure (decide (k >= (0 : Int)))) else pure false); if __k_sc_11 then (do let __k_cmp_13 ← (do let __k_a_12 ← (KayoLift.kLift (KayoInt.kSub n m)); KayoLift.kLift (KayoInt.kSub __k_a_12 k)); pure (decide (__k_cmp_13 >= (0 : Int)))) else pure false); if __k_if_14 then (do let __k_arg_16 ← (do let __k_a_15 ← (KayoLift.kLift (KayoInt.kSub n m)); KayoLift.kLift (KayoInt.kSub __k_a_15 k)); pure (Option.some __k_arg_16)) else (pure Option.none)) | _ => (pure Option.none))) | _ => (pure Option.none))) | _ => (pure Option.none))
def kayo_list_count_body : kayo_list_countIn → KayoBody kayo_list_countIn kayo_list_countOut Empty kayo_list_countOut
  | .call_list_count th p => do let v ← __kayo_body_list_count th p; pure (.ret_list_count v)
def kayo_list_count_step (r : kayo_list_countIn → Outcome kayo_list_countOut) (s : kayo_list_countIn) := (kayo_list_count_body s).run r
theorem kayo_list_count_fuel_mono : FuelMono (runFuel kayo_list_count_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_list_count_body)
def __kayo_fn_list_count_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (Option Int) := do
  match ← runFuel kayo_list_count_step fuel (.call_list_count th p) with
  | .ret_list_count v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_list_count := @__kayo_fn_list_count_fuel
def __kayo_fn_list_count (th : Theory) (p : KorePattern) : Outcome (Option Int) := __kayo_fn_list_count_fuel defaultFuel th p
end
@[expose] section
inductive kayo_list_partsIn where
  | call_list_parts (th : Theory) (p : KorePattern)
inductive kayo_list_partsOut where
  | ret_list_parts : (Option (List KorePattern)) → kayo_list_partsOut
abbrev __kayo_req_list_parts {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_list_partsIn kayo_list_partsOut ε (Option (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_list_parts th p)) fun
    | .ret_list_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_list_parts (th : Theory) (p : KorePattern) : KayoBody kayo_list_partsIn kayo_list_partsOut Empty (Option (List KorePattern)) :=
  (match p with | (KorePattern.App (KoreApp.App f [] ps)) => (let __k_scrut_0 := ((KayoMap.getOr (th).hooks f ""), ps); (match __k_scrut_0 with | ("LIST.unit", []) => (pure (Option.some ([] : List KorePattern))) | ("LIST.element", [x]) => (pure (Option.some [x])) | ("LIST.make", (_ :: [v])) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_list_count th p)); (match __k_scrut_1 with | (Option.some 0) => (pure (Option.some ([] : List KorePattern))) | (Option.some 1) => (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_surely_valued th v)); if __k_if_2 then (pure (Option.some [v])) else (pure Option.none)) | _ => (pure Option.none))) | ("LIST.concat", (a :: [b])) => (do let __k_scrut_5 ← (do let __k_t1_3 ← ((__kayo_req_list_parts th a)); let __k_t2_4 ← ((__kayo_req_list_parts th b)); pure (__k_t1_3, __k_t2_4)); (match __k_scrut_5 with | ((Option.some xs), (Option.some ys)) => (pure (Option.some (xs ++ ys))) | _ => (pure Option.none))) | ("LIST.range", (a :: (i :: [_]))) => (do let __k_scrut_10 ← (do let __k_t1_6 ← ((__kayo_req_list_parts th a)); let __k_t2_9 ← (do let __k_t1_7 ← (KayoBody.lift (__kayo_fn_int_arg th i)); let __k_t2_8 ← (KayoBody.lift (__kayo_fn_list_count th p)); pure (__k_t1_7, __k_t2_8)); pure (__k_t1_6, __k_t2_9)); (match __k_scrut_10 with | ((Option.some xs), ((Option.some m), (Option.some n))) => (do let __k_lv_21 ← (do let __k_fl_11 ← (pure xs); let __k_fi_12 ← (pure (([] : List KorePattern), (0 : Int))); __k_fl_11.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_13 ← (pure __fold_acc); (let __k_p1_19 := (__k_lv_13).1; let __k_p2_20 := (__k_lv_13).2; (let acc := __k_p1_19; (let at_pos := __k_p2_20; (let x := __fold_elem; (do let __k_t1_17 ← (do let __k_if_16 ← (if (decide (at_pos >= m)) then (do let __k_cmp_15 ← (KayoLift.kLift (KayoInt.kAdd m n)); pure (decide (at_pos < __k_cmp_15))) else pure false); if __k_if_16 then (pure (acc ++ [x])) else (pure acc)); let __k_t2_18 ← (KayoLift.kLift (KayoInt.kAdd at_pos (1 : Int))); pure (__k_t1_17, __k_t2_18)))))))) __k_fi_12); (let __k_p1_22 := (__k_lv_21).1; let __k_p2_23 := (__k_lv_21).2; (let kept := __k_p1_22; (pure (Option.some kept))))) | _ => (pure Option.none))) | _ => (pure Option.none))) | _ => (pure Option.none))
def kayo_list_parts_body : kayo_list_partsIn → KayoBody kayo_list_partsIn kayo_list_partsOut Empty kayo_list_partsOut
  | .call_list_parts th p => do let v ← __kayo_body_list_parts th p; pure (.ret_list_parts v)
def kayo_list_parts_step (r : kayo_list_partsIn → Outcome kayo_list_partsOut) (s : kayo_list_partsIn) := (kayo_list_parts_body s).run r
theorem kayo_list_parts_fuel_mono : FuelMono (runFuel kayo_list_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_list_parts_body)
def __kayo_fn_list_parts_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (Option (List KorePattern)) := do
  match ← runFuel kayo_list_parts_step fuel (.call_list_parts th p) with
  | .ret_list_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_list_parts := @__kayo_fn_list_parts_fuel
def __kayo_fn_list_parts (th : Theory) (p : KorePattern) : Outcome (Option (List KorePattern)) := __kayo_fn_list_parts_fuel defaultFuel th p
end
def __kayo_fn_list_update_all (th : Theory) (c : Coll) (es : (List KorePattern)) (i : Int) (src : (List KorePattern)) : Outcome CollOut :=
  ((let n := (__kayo_fn_sizes es); (let m := (__kayo_fn_sizes src); (do let __k_if_3 ← (if (decide (i >= (0 : Int))) then (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kAdd i m)); pure (decide (__k_cmp_2 <= n))) else pure false); if __k_if_3 then (do let __k_ca_9 ← (do let __k_arg_8 ← (do let __k_arg_7 ← (do let __k_fl_4 ← (pure src); kayoFilterMapGather (β := KorePattern) __k_fl_4 (fun __fold_el_1 => (let x := __fold_el_1; (pure (Option.some (__kayo_fn_elem_of c [(__kayo_fn_item_of x)])))))); KayoLift.kLift (__kayo_checked_splice es i __k_arg_7)); KayoBody.lift (__kayo_fn_write_coll c __k_arg_8)); pure (CollOut.Val __k_ca_9)) else (do let __k_if_13 ← (do let __k_sc_11 ← (if (decide (i < (0 : Int))) then (do let __k_cmp_10 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) n)); pure (decide (__k_cmp_10 <= i))) else pure false); if __k_sc_11 then (do let __k_cmp_12 ← (KayoLift.kLift (KayoInt.kAdd i m)); pure (decide (__k_cmp_12 <= (0 : Int)))) else pure false); if __k_if_13 then (do let __k_arg_21 ← (do let __k_ca_20 ← (do let __k_arg_19 ← (do let __k_arg_14 ← (KayoLift.kLift (KayoInt.kAdd n i)); let __k_arg_18 ← (do let __k_fl_15 ← (pure src); kayoFilterMapGather (β := KorePattern) __k_fl_15 (fun __fold_el_3 => (let x := __fold_el_3; (pure (Option.some (__kayo_fn_elem_of c [(__kayo_fn_item_of x)])))))); KayoLift.kLift (__kayo_checked_splice es __k_arg_14 __k_arg_18)); KayoBody.lift (__kayo_fn_write_coll c __k_arg_19)); pure (CollOut.Val __k_ca_20)); pure (__kayo_fn_unwrap_or (__kayo_fn_from_back th) __k_arg_21)) else (pure (__kayo_fn_off_range th)))))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_made_list_valued (th : Theory) (p : KorePattern) : Outcome Bool :=
  ((match p with | (KorePattern.App (KoreApp.App f [] (m :: [v]))) => (do let __k_sc_0 ← (if ((KayoMap.get (th).hooks f) == (Option.some "LIST.make")) then (KayoBody.lift (__kayo_fn_surely_valued th v)) else pure false); if __k_sc_0 then (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_int_arg th m)); (match __k_scrut_1 with | (Option.some k) => (pure (decide (k >= (0 : Int)))) | Option.none => (pure false))) else pure false) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_key_only (k : KorePattern) (e : KorePattern) : Bool :=
  (match e with | (KorePattern.App (KoreApp.App _ _ (x :: [_]))) => (x == k) | _ => false)
def __kayo_fn_unread_dv (th : Theory) (p : KorePattern) : Bool :=
  Id.run ((match p with | (KorePattern.Dv (KoreSort.App n ss) _) => (if (!(KayoMap.contains (th).sort_hooks n)) then (pure ((__kayo_fn_dv_domain th (KoreSort.App n ss)) == Option.none)) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_choice_of (th : Theory) (app : KorePattern) (es : (List KorePattern)) : CollOut :=
  Id.run ((match es with | [] => (pure (__kayo_fn_unwrap_or (__kayo_fn_decided th "collection-order-and-choice" T206 "") CollOut.NoVal)) | [e] => (do let __k_if_0 ← (if (__kayo_fn_key_only (__kayo_fn_item_of e) e) then (pure (__kayo_fn_unread_dv th (__kayo_fn_value_of e))) else pure false); if __k_if_0 then (pure (CollOut.Halt (KoreEnd.Unsupported "held-dv"))) else (pure (CollOut.Val (__kayo_fn_item_of e)))) | _ => (pure (CollOut.Val app))) : Id CollOut)
@[expose] section
inductive kayo_dedupIn where
  | call_dedup (th : Theory) (xs : (List KorePattern))
inductive kayo_dedupOut where
  | ret_dedup : (Option (List KorePattern)) → kayo_dedupOut
abbrev __kayo_req_dedup {ε : Type} (th : Theory) (xs : (List KorePattern)) : KayoBody kayo_dedupIn kayo_dedupOut ε (Option (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_dedup th xs)) fun
    | .ret_dedup v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_dedup (th : Theory) (xs : (List KorePattern)) : KayoBody kayo_dedupIn kayo_dedupOut Empty (Option (List KorePattern)) :=
  (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (Option.some ([] : List KorePattern))); __k_fl_0.foldlM (fun acc x => (match acc with | Option.none => (pure acc) | (Option.some kept) => (do let __k_scrut_6 ← (do let __k_arg_5 ← (do let __k_fl_2 ← (pure kept); kayoFilterMapGather (β := KorePattern) __k_fl_2 (fun __fold_el_1 => (let k := __fold_el_1; (pure (Option.some (KorePattern.App (KoreApp.App "" ([] : List KoreSort) [k]))))))); KayoBody.lift (__kayo_fn_member th x __k_arg_5)); (match __k_scrut_6 with | (Option.some true) => (pure acc) | (Option.some false) => (pure (Option.some (kept ++ [x]))) | Option.none => (pure Option.none))))) __k_fi_1)
def kayo_dedup_body : kayo_dedupIn → KayoBody kayo_dedupIn kayo_dedupOut Empty kayo_dedupOut
  | .call_dedup th xs => do let v ← __kayo_body_dedup th xs; pure (.ret_dedup v)
def kayo_dedup_step (r : kayo_dedupIn → Outcome kayo_dedupOut) (s : kayo_dedupIn) := (kayo_dedup_body s).run r
theorem kayo_dedup_fuel_mono : FuelMono (runFuel kayo_dedup_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_dedup_body)
def __kayo_fn_dedup_fuel (fuel : Nat) (th : Theory) (xs : (List KorePattern)) : Outcome (Option (List KorePattern)) := do
  match ← runFuel kayo_dedup_step fuel (.call_dedup th xs) with
  | .ret_dedup v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_dedup := @__kayo_fn_dedup_fuel
def __kayo_fn_dedup (th : Theory) (xs : (List KorePattern)) : Outcome (Option (List KorePattern)) := __kayo_fn_dedup_fuel defaultFuel th xs
end
def __kayo_fn_carried_set_writer (th : Theory) (r : KoreSort) (xs : (List KorePattern)) : (Option KorePattern) :=
  Id.run ((if ((__kayo_fn_reading th "hook-at-declared-sort") != (Option.some "hook-carries")) then (pure Option.none) else (let __k_scrut_0 := (xs, (__kayo_fn_dv_domain th (__kayo_fn_item_sort ))); (match __k_scrut_0 with | ([(KorePattern.Dv s raw)], (Option.some dom)) => (if (s == (__kayo_fn_item_sort )) then (do let __k_lv_8 ← (do let __k_fl_1 ← (pure ((th).hooks).entries); kayoFilterMapGather (β := (String × KoreSort)) __k_fl_1 (fun __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let n := __k_p1_6; (let h := __k_p2_7; (if (h == "SET.element") then (let __k_scrut_4 := (KayoMap.get (th).syms n); (match __k_scrut_4 with | (Option.some (SymInfo.Sym [] [arg_s] res)) => (do let __k_if_5 ← (if (res == r) then (pure ((__kayo_fn_dv_domain th arg_s) == (Option.some dom))) else pure false); if __k_if_5 then (pure (Option.some (n, arg_s))) else (pure Option.none)) | _ => (pure Option.none))) else (pure Option.none)))))))); (let writers := __k_lv_8; (match writers with | [(n, arg_s)] => (pure (Option.some (KorePattern.App (KoreApp.App n ([] : List KoreSort) [(KorePattern.Dv arg_s raw)])))) | _ => (pure Option.none)))) else (pure Option.none)) | _ => (pure Option.none)))) : Id (Option KorePattern))
def __kayo_fn_into_coll (th : Theory) (r : KoreSort) (xs : (List KorePattern)) : Outcome CollOut :=
  ((let __k_scrut_0 := (__kayo_fn_coll_or_partial th r); (match __k_scrut_0 with | (Option.some c) => (do let __k_ca_5 ← (do let __k_arg_4 ← (do let __k_fl_1 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let x := __fold_el_1; (pure (Option.some (__kayo_fn_elem_of c [x])))))); KayoBody.lift (__kayo_fn_write_coll c __k_arg_4)); pure (CollOut.Val __k_ca_5)) | Option.none => (let __k_scrut_6 := (__kayo_fn_carried_set_writer th r xs); (match __k_scrut_6 with | (Option.some v) => (pure (CollOut.Val v)) | Option.none => (pure (CollOut.Halt (KoreEnd.Unsupported "coll-unwritten"))))))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_listing (th : Theory) (r : KoreSort) (app : KorePattern) (xs : (List KorePattern)) : Outcome CollOut :=
  ((let __k_scrut_0 := (__kayo_fn_coll_or_partial th r); (match __k_scrut_0 with | (Option.some c) => (match xs with | [] => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_write_coll c ([] : List KorePattern))); pure (CollOut.Val __k_ca_1)) | [x] => (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_write_coll c [(__kayo_fn_elem_of c [x])])); pure (CollOut.Val __k_ca_2)) | _ => (pure (CollOut.Val app))) | Option.none => (pure (CollOut.Halt (KoreEnd.Unsupported "list-unwritten"))))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_values_listing (th : Theory) (r : KoreSort) (app : KorePattern) (vs : (List KorePattern)) : Outcome CollOut :=
  ((match vs with | (v :: more) => (do let __k_scrut_2 ← (do let __k_fl_0 ← (pure more); let __k_fi_1 ← (pure (Option.some true)); __k_fl_0.foldlM (fun acc w => (match acc with | (Option.some true) => (KayoBody.lift (__kayo_fn_same_value th v w)) | _ => (pure acc))) __k_fi_1); (match __k_scrut_2 with | (Option.some true) => (let __k_scrut_3 := (__kayo_fn_coll_or_partial th r); (match __k_scrut_3 with | (Option.some c) => (do let __k_ca_8 ← (do let __k_arg_7 ← (do let __k_fl_4 ← (pure vs); kayoFilterMapGather (β := KorePattern) __k_fl_4 (fun __fold_el_1 => (let x := __fold_el_1; (pure (Option.some (__kayo_fn_elem_of c [x])))))); KayoBody.lift (__kayo_fn_write_coll c __k_arg_7)); pure (CollOut.Val __k_ca_8)) | Option.none => (pure (CollOut.Halt (KoreEnd.Unsupported "list-unwritten"))))) | (Option.some false) => (pure (CollOut.Val app)) | Option.none => (pure (CollOut.Halt (KoreEnd.Unsupported "coll-key"))))) | [] => (KayoBody.lift (__kayo_fn_listing th r app ([] : List KorePattern)))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_one_coll (th : Theory) (key : String) (app : KorePattern) (r : KoreSort) (xs : (List KorePattern)) : Outcome CollOut :=
  ((do let __k_if_1 ← (do let __k_sc_0 ← (if (key == "LIST.size") then pure true else (pure (key == "SET.size"))); if __k_sc_0 then pure true else (pure (key == "MAP.size"))); if __k_if_1 then (do let __k_ca_2 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.I (__kayo_fn_sizes xs)))); pure (CollOut.Val __k_ca_2)) else (do let __k_if_3 ← (if (key == "SET.choice") then pure true else (pure (key == "MAP.choice"))); if __k_if_3 then (pure (__kayo_fn_choice_of th app xs)) else (do let __k_if_4 ← (if (key == "SET.set2list") then pure true else (pure (key == "MAP.keys_list"))); if __k_if_4 then (do let __k_arg_8 ← (do let __k_fl_5 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_5 (fun __fold_el_1 => (let x := __fold_el_1; (pure (Option.some (__kayo_fn_item_of x)))))); KayoBody.lift (__kayo_fn_listing th r app __k_arg_8)) else (if (key == "MAP.values") then (do let __k_arg_12 ← (do let __k_fl_9 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_9 (fun __fold_el_3 => (let x := __fold_el_3; (pure (Option.some (__kayo_fn_value_of x)))))); KayoBody.lift (__kayo_fn_values_listing th r app __k_arg_12)) else (if (key == "MAP.keys") then (do let __k_arg_16 ← (do let __k_fl_13 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_13 (fun __fold_el_5 => (let x := __fold_el_5; (pure (Option.some (__kayo_fn_item_of x)))))); KayoBody.lift (__kayo_fn_into_coll th r __k_arg_16)) else (if (key == "SET.list2set") then (do let __k_scrut_21 ← (do let __k_arg_20 ← (do let __k_fl_17 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_17 (fun __fold_el_7 => (let x := __fold_el_7; (pure (Option.some (__kayo_fn_item_of x)))))); KayoBody.lift (__kayo_fn_dedup th __k_arg_20)); (match __k_scrut_21 with | (Option.some ys) => (KayoBody.lift (__kayo_fn_into_coll th r ys)) | Option.none => (pure (CollOut.Halt (KoreEnd.Unsupported "coll-key"))))) else (pure CollOut.Stuck))))))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_all_in (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome (Option Bool) :=
  ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (Option.some true)); __k_fl_0.foldlM (fun acc x => (match acc with | (Option.some true) => (KayoBody.lift (__kayo_fn_member th (__kayo_fn_item_of x) ys)) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
def __kayo_fn_binding_in (th : Theory) (x : KorePattern) (ys : (List KorePattern)) : Outcome (Option Bool) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_seek th (__kayo_fn_item_of x) ys)); (match __k_scrut_0 with | (Seek.Hit e) => (KayoBody.lift (__kayo_fn_same_value th (__kayo_fn_value_of x) (__kayo_fn_value_of e))) | (Seek.Miss ) => (pure (Option.some false)) | (Seek.Unsure ) => (pure Option.none))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
def __kayo_fn_bindings_in (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome (Option Bool) :=
  ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (Option.some true)); __k_fl_0.foldlM (fun acc x => (match acc with | (Option.some true) => (KayoBody.lift (__kayo_fn_binding_in th x ys)) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
def __kayo_fn_comm_overlap (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (do let __k_fl_2 ← (pure ys); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun hit y => (if hit then pure true else (KayoBody.lift (__kayo_fn_comm_same th (__kayo_fn_item_of x) (__kayo_fn_item_of y))))) __k_fi_3))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_key_valuedIn where
  | call_key_valued (th : Theory) (p : KorePattern)
inductive kayo_key_valuedOut where
  | ret_key_valued : Bool → kayo_key_valuedOut
abbrev __kayo_req_key_valued {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_key_valuedIn kayo_key_valuedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_key_valued th p)) fun
    | .ret_key_valued v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_key_valued (th : Theory) (p : KorePattern) : KayoBody kayo_key_valuedIn kayo_key_valuedOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_0 ← (if (!(KayoSet.contains (th).funcs f)) then pure true else (pure (KayoSet.contains (th).total f))); if __k_sc_0 then (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc x => (if acc then ((__kayo_req_key_valued th x)) else pure false)) __k_fi_2) else pure false) | _ => (pure true))
def kayo_key_valued_body : kayo_key_valuedIn → KayoBody kayo_key_valuedIn kayo_key_valuedOut Empty kayo_key_valuedOut
  | .call_key_valued th p => do let v ← __kayo_body_key_valued th p; pure (.ret_key_valued v)
def kayo_key_valued_step (r : kayo_key_valuedIn → Outcome kayo_key_valuedOut) (s : kayo_key_valuedIn) := (kayo_key_valued_body s).run r
theorem kayo_key_valued_fuel_mono : FuelMono (runFuel kayo_key_valued_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_key_valued_body)
def __kayo_fn_key_valued_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_key_valued_step fuel (.call_key_valued th p) with
  | .ret_key_valued v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_key_valued := @__kayo_fn_key_valued_fuel
def __kayo_fn_key_valued (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_key_valued_fuel defaultFuel th p
end
@[expose] section
inductive kayo_differingIn where
  | call_differing (xs : (List KorePattern)) (ys : (List KorePattern))
inductive kayo_differingOut where
  | ret_differing : (List (KorePattern × KorePattern)) → kayo_differingOut
abbrev __kayo_req_differing {ε : Type} (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_differingIn kayo_differingOut ε (List (KorePattern × KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_differing xs ys)) fun
    | .ret_differing v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_differing (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_differingIn kayo_differingOut Empty (List (KorePattern × KorePattern)) :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ((x :: xr), (y :: yr)) => (if (x == y) then ((__kayo_req_differing xr yr)) else (do let __k_b_1 ← ((__kayo_req_differing xr yr)); pure ([(x, y)] ++ __k_b_1))) | _ => (pure ([] : List (KorePattern × KorePattern)))))
def kayo_differing_body : kayo_differingIn → KayoBody kayo_differingIn kayo_differingOut Empty kayo_differingOut
  | .call_differing xs ys => do let v ← __kayo_body_differing xs ys; pure (.ret_differing v)
def kayo_differing_step (r : kayo_differingIn → Outcome kayo_differingOut) (s : kayo_differingIn) := (kayo_differing_body s).run r
theorem kayo_differing_fuel_mono : FuelMono (runFuel kayo_differing_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_differing_body)
def __kayo_fn_differing_fuel (fuel : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome (List (KorePattern × KorePattern)) := do
  match ← runFuel kayo_differing_step fuel (.call_differing xs ys) with
  | .ret_differing v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_differing := @__kayo_fn_differing_fuel
def __kayo_fn_differing (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome (List (KorePattern × KorePattern)) := __kayo_fn_differing_fuel defaultFuel xs ys
end
@[expose] section
inductive kayo_peeledIn where
  | call_peeled (th : Theory) (a : KorePattern) (b : KorePattern)
inductive kayo_peeledOut where
  | ret_peeled : (KorePattern × KorePattern) → kayo_peeledOut
abbrev __kayo_req_peeled {ε : Type} (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_peeledIn kayo_peeledOut ε (KorePattern × KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_peeled th a b)) fun
    | .ret_peeled v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_peeled (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_peeledIn kayo_peeledOut Empty (KorePattern × KorePattern) :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App f fs xs)), (KorePattern.App (KoreApp.App g gs ys))) => (do let __k_if_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_1 then (pure ((UInt64.ofNat (xs).length) == (UInt64.ofNat (ys).length))) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_one_way_head th f fs)) else pure false); if __k_if_3 then (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_differing xs ys)); (match __k_scrut_4 with | [(x, y)] => ((__kayo_req_peeled th x y)) | _ => (pure (a, b)))) else (pure (a, b))) | _ => (pure (a, b))))
def kayo_peeled_body : kayo_peeledIn → KayoBody kayo_peeledIn kayo_peeledOut Empty kayo_peeledOut
  | .call_peeled th a b => do let v ← __kayo_body_peeled th a b; pure (.ret_peeled v)
def kayo_peeled_step (r : kayo_peeledIn → Outcome kayo_peeledOut) (s : kayo_peeledIn) := (kayo_peeled_body s).run r
theorem kayo_peeled_fuel_mono : FuelMono (runFuel kayo_peeled_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_peeled_body)
def __kayo_fn_peeled_fuel (fuel : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome (KorePattern × KorePattern) := do
  match ← runFuel kayo_peeled_step fuel (.call_peeled th a b) with
  | .ret_peeled v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_peeled := @__kayo_fn_peeled_fuel
def __kayo_fn_peeled (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome (KorePattern × KorePattern) := __kayo_fn_peeled_fuel defaultFuel th a b
end
def __kayo_fn_key_apart (th : Theory) (x : KorePattern) (y : KorePattern) : Outcome (Option KorePattern) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_peeled th x y)); (let __k_p1_4 := (__k_lv_0).1; let __k_p2_5 := (__k_lv_0).2; (let a := __k_p1_4; (let b := __k_p2_5; (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_result_in (th).syms a)); (match __k_scrut_1 with | (Option.some s) => (do let __k_if_3 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_key_valued th a)); if __k_sc_2 then (KayoBody.lift (__kayo_fn_key_valued th b)) else pure false); if __k_if_3 then (pure (Option.some (KorePattern.Not s (KorePattern.Ceil s s (KorePattern.And s [a, b]))))) else (pure Option.none)) | Option.none => (pure Option.none))))))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_keys_apart (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome (Option (List KorePattern)) :=
  ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (Option.some ([] : List KorePattern))); __k_fl_0.foldlM (fun acc x => (do let __k_fl_2 ← (pure ys); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun out y => (match out with | Option.none => (pure out) | (Option.some ns) => (do let __k_if_5 ← (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_same_item th (__kayo_fn_item_of x) (__kayo_fn_item_of y))); pure (__k_cmp_4 == Option.none)); if __k_if_5 then (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_key_apart th (__kayo_fn_item_of x) (__kayo_fn_item_of y))); (match __k_scrut_6 with | (Option.some n) => (pure (Option.some (ns ++ [n]))) | Option.none => (pure Option.none))) else (pure out)))) __k_fi_3)) __k_fi_1) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
@[expose] def __kayo_fn_needing (v : KorePattern) (ns : (List KorePattern)) : KorePattern :=
  (if (ns == []) then v else (KorePattern.App (KoreApp.App NEEDS [] (v :: ns))))
def __kayo_fn_disjoint_join (th : Theory) (c : Coll) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome CollOut :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure Seek.Miss); __k_fl_0.foldlM (fun acc x => (match acc with | (Seek.Hit _) => (pure acc) | _ => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_seek th (__kayo_fn_item_of x) ys)); (match __k_scrut_2 with | (Seek.Hit e) => (pure (Seek.Hit e)) | (Seek.Miss ) => (pure acc) | (Seek.Unsure ) => (pure Seek.Unsure))))) __k_fi_1); (let verdict := __k_lv_3; (match verdict with | (Seek.Hit _) => (pure CollOut.NoVal) | (Seek.Unsure ) => (do let __k_if_5 ← (do let __k_sc_4 ← (if (th).explicit then (pure ((__kayo_fn_reading th "constructor-attribute-meaning") == Option.none)) else pure false); if __k_sc_4 then (KayoBody.lift (__kayo_fn_comm_overlap th xs ys)) else pure false); if __k_if_5 then (pure (CollOut.Halt (KoreEnd.Open ["kk:t396-ctor-attribute-alone"]))) else (do let __k_scrut_7 ← (do let __k_t2_6 ← (KayoBody.lift (__kayo_fn_keys_apart th xs ys)); pure ((KayoMap.contains (th).readings KEYS_ASKED), __k_t2_6)); (match __k_scrut_7 with | (true, (Option.some ns)) => (do let __k_ca_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_write_coll c (xs ++ ys))); pure (__kayo_fn_needing __k_arg_8 ns)); pure (CollOut.Val __k_ca_9)) | _ => (pure (CollOut.Halt (KoreEnd.Unsupported "coll-key")))))) | (Seek.Miss ) => (do let __k_ca_10 ← (KayoBody.lift (__kayo_fn_write_coll c (xs ++ ys))); pure (CollOut.Val __k_ca_10))))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_map_difference (th : Theory) (c : Coll) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome CollOut :=
  ((do let __k_arg_3 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (Option.some ([] : List KorePattern))); __k_fl_0.foldlM (fun acc x => (match acc with | Option.none => (pure acc) | (Option.some kept) => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_binding_in th x ys)); (match __k_scrut_2 with | (Option.some true) => (pure acc) | (Option.some false) => (pure (Option.some (kept ++ [x]))) | Option.none => (pure Option.none))))) __k_fi_1); KayoBody.lift (__kayo_fn_kept_out c __k_arg_3)) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_map_update_all (th : Theory) (c : Coll) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome CollOut :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_keep_where th xs ys false)); (match __k_scrut_0 with | (Option.some rest) => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_write_coll c (rest ++ ys))); pure (CollOut.Val __k_ca_1)) | Option.none => (pure (CollOut.Halt (KoreEnd.Unsupported "coll-key"))))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_set_union (th : Theory) (c : Coll) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome CollOut :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_keep_where th ys xs false)); (match __k_scrut_0 with | (Option.some extra) => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_write_coll c (xs ++ extra))); pure (CollOut.Val __k_ca_1)) | Option.none => (pure (CollOut.Halt (KoreEnd.Unsupported "coll-key"))))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_sym_sorts (th : Theory) (f : String) : (Option ((List KoreSort) × KoreSort)) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym [] args r)) => (pure (Option.some (args, r))) | _ => (pure Option.none))) : Id (Option ((List KoreSort) × KoreSort)))
def __kayo_fn_shares_by_reading (th : Theory) (c : Coll) (key : String) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (key == "SET.concat") then (pure ((__kayo_fn_reading th "hook-at-declared-sort") == Option.none)) else pure false); if __k_sc_0 then (match c with | (Coll.Coll _ _ e _) => (let __k_scrut_1 := (__kayo_fn_sym_sorts th e); (match __k_scrut_1 with | (Option.some ([i], _)) => (pure (i != (__kayo_fn_item_sort ))) | _ => (pure false)))) else pure false) : Id Bool)
def __kayo_fn_two_colls (th : Theory) (key : String) (r : KoreSort) (c : Coll) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome CollOut :=
  ((if (key == "LIST.concat") then (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_write_coll c (xs ++ ys))); pure (CollOut.Val __k_ca_0)) else (do let __k_if_1 ← (if (key == "SET.concat") then pure true else (pure (key == "MAP.concat"))); if __k_if_1 then (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_disjoint_join th c xs ys)); (match __k_scrut_2 with | (CollOut.NoVal ) => (if (__kayo_fn_shares_by_reading th c key) then (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_write_coll c (xs ++ ys))); pure (CollOut.Val __k_ca_3)) else (pure CollOut.NoVal)) | other => (pure other))) else (if (key == "SET.union") then (KayoBody.lift (__kayo_fn_set_union th c xs ys)) else (if (key == "SET.intersection") then (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_keep_where th xs ys true)); KayoBody.lift (__kayo_fn_kept_out c __k_arg_4)) else (if (key == "SET.difference") then (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_keep_where th xs ys false)); KayoBody.lift (__kayo_fn_kept_out c __k_arg_5)) else (if (key == "SET.inclusion") then (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_all_in th xs ys)); KayoLift.kLift (__kayo_fn_bool_out r __k_arg_6)) else (if (key == "MAP.inclusion") then (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_bindings_in th xs ys)); KayoLift.kLift (__kayo_fn_bool_out r __k_arg_7)) else (if (key == "MAP.difference") then (KayoBody.lift (__kayo_fn_map_difference th c xs ys)) else (if (key == "MAP.updateAll") then (KayoBody.lift (__kayo_fn_map_update_all th c xs ys)) else (if (key == "MAP.removeAll") then (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_keep_where th xs ys false)); KayoBody.lift (__kayo_fn_kept_out c __k_arg_8)) else (pure CollOut.Stuck))))))))))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_list_make (th : Theory) (c : Coll) (app : KorePattern) (k : Int) (v : KorePattern) : Outcome CollOut :=
  ((if (decide (k < (0 : Int))) then (pure (__kayo_fn_off_range th)) else (if (decide (k > MAX_MADE)) then (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_surely_valued th v)); if __k_if_0 then (pure (CollOut.Val app)) else (pure (CollOut.Halt (KoreEnd.Unsupported "host-size")))) else (do let __k_ca_2 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_repeat (__kayo_fn_elem_of c [v]) k ([] : List KorePattern))); KayoBody.lift (__kayo_fn_write_coll c __k_arg_1)); pure (CollOut.Val __k_ca_2)))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_sort_name (s : KoreSort) : String :=
  (match s with | (KoreSort.App n []) => n | _ => "")
def __kayo_fn_int_domain (th : Theory) (s : KoreSort) : Bool :=
  Id.run ((pure ((KayoMap.get (th).sort_hooks (__kayo_fn_sort_name s)) == (Option.some "INT.Int"))) : Id Bool)
def __kayo_fn_hooked_writer (th : Theory) (key : String) (args : (List KoreSort)) (r : KoreSort) : KayoRes (Option String) :=
  (let __k_scrut_0 := (__kayo_fn_hooked_writers th key args r); (match __k_scrut_0 with | (n :: _) => (pure (Option.some n)) | [] => (pure Option.none)))
def __kayo_fn_list_domain (th : Theory) (r : KoreSort) : KayoRes Bool :=
  (if ((KayoMap.get (th).sort_hooks (__kayo_fn_sort_name r)) == (Option.some "LIST.List")) then (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_hooked_writer th "LIST.element" [(__kayo_fn_item_sort )] r)); pure (__k_cmp_0 != Option.none)) else pure false)
@[expose] def __kayo_fn_made_of (th : Theory) (p : KorePattern) : Outcome (Option (Int × KorePattern)) :=
  ((match p with | (KorePattern.App (KoreApp.App f [] (m :: [v]))) => (do let __k_if_1 ← (do let __k_sc_0 ← (if (th).make_on then (pure ((KayoMap.get (th).hooks f) == (Option.some "LIST.make"))) else pure false); if __k_sc_0 then (KayoBody.lift (__kayo_fn_surely_valued th v)) else pure false); if __k_if_1 then (do let __k_scrut_3 ← (do let __k_t1_2 ← (KayoBody.lift (__kayo_fn_int_arg th m)); pure (__k_t1_2, (KayoMap.get (th).syms f))); (match __k_scrut_3 with | ((Option.some k), (Option.some (SymInfo.Sym [] (n :: [i]) r))) => (do let __k_if_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (if (decide (k >= (0 : Int))) then (pure (i == (__kayo_fn_item_sort ))) else pure false); if __k_sc_4 then (pure (__kayo_fn_int_domain th n)) else pure false); if __k_sc_5 then (KayoLift.kLift (__kayo_fn_list_domain th r)) else pure false); if __k_if_6 then (pure (Option.some (k, v))) else (pure Option.none)) | _ => (pure Option.none))) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option (Int × KorePattern))).run (fun _ => .timeout)
def __kayo_fn_on_made (th : Theory) (key : String) (r : KoreSort) (args : (List KorePattern)) : Outcome (Option CollOut) :=
  ((if (key == "LIST.size") then (match args with | [p] => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_made_of th p)); (match __k_scrut_0 with | (Option.some (k, _)) => (if (__kayo_fn_int_domain th r) then (do let __k_arg_2 ← (do let __k_ca_1 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.I k))); pure (CollOut.Val __k_ca_1)); pure (Option.some __k_arg_2)) else (pure Option.none)) | Option.none => (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_list_count th p)); (match __k_scrut_3 with | (Option.some k) => (if (__kayo_fn_int_domain th r) then (do let __k_arg_5 ← (do let __k_ca_4 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.I k))); pure (CollOut.Val __k_ca_4)); pure (Option.some __k_arg_5)) else (pure Option.none)) | Option.none => (pure Option.none))))) | _ => (pure Option.none)) else (if (key == "LIST.get") then (match args with | (p :: [q]) => (do let __k_scrut_8 ← (do let __k_t1_6 ← (KayoBody.lift (__kayo_fn_made_of th p)); let __k_t2_7 ← (KayoBody.lift (__kayo_fn_int_arg th q)); pure (__k_t1_6, __k_t2_7)); (match __k_scrut_8 with | ((Option.some (k, v)), (Option.some i)) => (do let __k_if_11 ← (do let __k_sc_9 ← (if (decide (i >= (0 : Int))) then (pure (decide (i < k))) else pure false); if __k_sc_9 then pure true else (if (decide (i < (0 : Int))) then (do let __k_cmp_10 ← (KayoLift.kLift (KayoInt.kAdd k i)); pure (decide (__k_cmp_10 >= (0 : Int)))) else pure false)); if __k_if_11 then (pure (Option.some (CollOut.Val v))) else (pure (Option.some (__kayo_fn_off_range th)))) | _ => (pure Option.none))) | _ => (pure Option.none)) else (if (key == "LIST.in") then (match args with | (x :: [p]) => (do let __k_scrut_12 ← (KayoBody.lift (__kayo_fn_made_of th p)); (match __k_scrut_12 with | (Option.some (k, v)) => (if (k == (0 : Int)) then (do let __k_arg_13 ← (KayoLift.kLift (__kayo_fn_bool_out r (Option.some false))); pure (Option.some __k_arg_13)) else (do let __k_scrut_14 ← (KayoBody.lift (__kayo_fn_same_value th x v)); (match __k_scrut_14 with | (Option.some b) => (do let __k_arg_15 ← (KayoLift.kLift (__kayo_fn_bool_out r (Option.some b))); pure (Option.some __k_arg_15)) | Option.none => (pure Option.none)))) | Option.none => (pure Option.none))) | _ => (pure Option.none)) else (pure Option.none)))) : KayoBody Unit Unit Empty (Option CollOut)).run (fun _ => .timeout)
def __kayo_fn_unwritten_make (th : Theory) (sorts : (List KoreSort)) (r : KoreSort) (app : KorePattern) (args : (List KorePattern)) : Outcome CollOut :=
  ((let __k_scrut_0 := (sorts, args); (match __k_scrut_0 with | ((n :: [i]), (m :: [v])) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_int_arg th m)); (match __k_scrut_1 with | (Option.some k) => (if (decide (k < (0 : Int))) then (pure (__kayo_fn_off_range th)) else (do let __k_if_3 ← (do let __k_sc_2 ← (if (i == (__kayo_fn_item_sort )) then (pure (__kayo_fn_int_domain th n)) else pure false); if __k_sc_2 then (KayoLift.kLift (__kayo_fn_list_domain th r)) else pure false); if __k_if_3 then (let __k_scrut_4 := (k, (__kayo_fn_hooked_writers th "LIST.unit" ([] : List KoreSort) r)); (match __k_scrut_4 with | (0, [u]) => (do let __k_if_5 ← (KayoBody.lift (__kayo_fn_surely_valued th v)); if __k_if_5 then (pure (CollOut.Val (KorePattern.App (KoreApp.App u ([] : List KoreSort) ([] : List KorePattern))))) else (pure CollOut.Stuck)) | (0, (_ :: (_ :: _))) => (pure CollOut.Stuck) | _ => (do let __k_if_8 ← (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_surely_valued th v)); if __k_sc_6 then pure true else (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_held th v)); pure (!__k_nb_7))); if __k_if_8 then (pure (CollOut.Val app)) else (pure CollOut.Stuck)))) else (pure CollOut.Stuck))) | Option.none => (pure CollOut.Stuck))) | _ => (pure CollOut.Stuck))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
def __kayo_fn_other_domain (th : Theory) (key : String) (r : KoreSort) : Bool :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_dv_domain th r); (match __k_scrut_0 with | (Option.some d) => (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (!(kayoStrStartsWith d "LIST.")) then (pure (!(kayoStrStartsWith d "SET."))) else pure false); if __k_sc_1 then (pure (!(kayoStrStartsWith d "MAP."))) else pure false); if __k_sc_2 then (pure (kayoStrEndsWith key ".unit")) else pure false); if __k_sc_3 then (pure ((__kayo_fn_reading th "hook-at-declared-sort") != (Option.some "rest"))) else pure false) | Option.none => (pure false))) : Id Bool)
def __kayo_fn_partial_concat (th : Theory) (c : Coll) (app : KorePattern) (args : (List KorePattern)) : Outcome CollOut :=
  ((if ((__kayo_fn_fam_of c) == "LIST") then (pure (CollOut.Val app)) else (match args with | (p :: [q]) => (do let __k_scrut_2 ← (do let __k_t1_0 ← (KayoBody.lift (__kayo_fn_coll_items c p)); let __k_t2_1 ← (KayoBody.lift (__kayo_fn_coll_items c q)); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_2 with | ((Option.some xs), (Option.some ys)) => (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_disjoint_join th c xs ys)); (match __k_scrut_3 with | (CollOut.Val _) => (pure (CollOut.Val app)) | other => (pure other))) | _ => (pure CollOut.Stuck))) | _ => (pure CollOut.Stuck))) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
@[expose] section
inductive kayo_arg_itemsIn where
  | call_arg_items (th : Theory) (s : KoreSort) (p : KorePattern)
  | call_coll_ops (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern))
  | call_coll_ops_rest (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern))
  | call_coll_raw (th : Theory) (key : String) (f : String) (args : (List KorePattern))
  | call_partial_size_kept (th : Theory) (s : KoreSort) (p : KorePattern)
inductive kayo_arg_itemsOut where
  | ret_arg_items : (Option (Coll × (List KorePattern))) → kayo_arg_itemsOut
  | ret_coll_ops : CollOut → kayo_arg_itemsOut
  | ret_coll_ops_rest : CollOut → kayo_arg_itemsOut
  | ret_coll_raw : CollOut → kayo_arg_itemsOut
  | ret_partial_size_kept : Bool → kayo_arg_itemsOut
abbrev __kayo_req_arg_items {ε : Type} (th : Theory) (s : KoreSort) (p : KorePattern) : KayoBody kayo_arg_itemsIn kayo_arg_itemsOut ε (Option (Coll × (List KorePattern))) :=
  KayoBody.bind (KayoBody.request (.call_arg_items th s p)) fun
    | .ret_arg_items v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_coll_ops {ε : Type} (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) : KayoBody kayo_arg_itemsIn kayo_arg_itemsOut ε CollOut :=
  KayoBody.bind (KayoBody.request (.call_coll_ops th key app sorts r args)) fun
    | .ret_coll_ops v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_coll_ops_rest {ε : Type} (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) : KayoBody kayo_arg_itemsIn kayo_arg_itemsOut ε CollOut :=
  KayoBody.bind (KayoBody.request (.call_coll_ops_rest th key app sorts r args)) fun
    | .ret_coll_ops_rest v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_coll_raw {ε : Type} (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : KayoBody kayo_arg_itemsIn kayo_arg_itemsOut ε CollOut :=
  KayoBody.bind (KayoBody.request (.call_coll_raw th key f args)) fun
    | .ret_coll_raw v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_partial_size_kept {ε : Type} (th : Theory) (s : KoreSort) (p : KorePattern) : KayoBody kayo_arg_itemsIn kayo_arg_itemsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_partial_size_kept th s p)) fun
    | .ret_partial_size_kept v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_arg_items (th : Theory) (s : KoreSort) (p : KorePattern) : KayoBody kayo_arg_itemsIn kayo_arg_itemsOut Empty (Option (Coll × (List KorePattern))) :=
  (let __k_scrut_0 := (__kayo_fn_coll_or_partial th s); (match __k_scrut_0 with | (Option.some c) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_coll_items c p)); (match __k_scrut_1 with | (Option.some xs) => (pure (Option.some (c, xs))) | Option.none => (do let __k_if_2 ← (if (__kayo_fn_is_partial th s) then (pure (__kayo_fn_facts_read th)) else pure false); if __k_if_2 then (match p with | (KorePattern.App (KoreApp.App g [] gargs)) => (let __k_scrut_3 := (KayoMap.get (th).hooks g); (match __k_scrut_3 with | (Option.some key) => (do let __k_if_4 ← (if (__kayo_fn_is_coll_key key) then (pure (!(__kayo_fn_is_coll_ctor key))) else pure false); if __k_if_4 then (do let __k_scrut_5 ← ((__kayo_req_coll_raw th key g gargs)); (match __k_scrut_5 with | (CollOut.Val v) => (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_coll_items c v)); (match __k_scrut_6 with | (Option.some xs) => (pure (Option.some (c, xs))) | Option.none => (pure Option.none))) | _ => (pure Option.none))) else (pure Option.none)) | Option.none => (pure Option.none))) | _ => (pure Option.none)) else (pure Option.none)))) | Option.none => (pure Option.none)))
def __kayo_body_coll_ops (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) : KayoBody kayo_arg_itemsIn kayo_arg_itemsOut Empty CollOut :=
  (if (key == "LIST.make") then (let __k_scrut_0 := ((__kayo_fn_coll_at th r), args); (match __k_scrut_0 with | ((Option.some c), (n :: [v])) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_int_arg th n)); (match __k_scrut_1 with | (Option.some k) => (KayoBody.lift (__kayo_fn_list_make th c app k v)) | Option.none => (pure CollOut.Stuck))) | (Option.none, _) => (KayoBody.lift (__kayo_fn_unwritten_make th sorts r app args)) | _ => (pure CollOut.Stuck))) else (do let __k_lv_3 ← (do let __k_if_2 ← (if (th).make_on then pure true else (pure (key == "LIST.size"))); if __k_if_2 then (KayoBody.lift (__kayo_fn_on_made th key r args)) else (pure Option.none)); (let made := __k_lv_3; (match made with | (Option.some o) => (pure o) | Option.none => ((__kayo_req_coll_ops_rest th key app sorts r args))))))
def __kayo_body_coll_ops_rest (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) : KayoBody kayo_arg_itemsIn kayo_arg_itemsOut Empty CollOut :=
  (let __k_scrut_0 := (sorts, args); (match __k_scrut_0 with | ([s], [p]) => (do let __k_scrut_1 ← ((__kayo_req_arg_items th s p)); (match __k_scrut_1 with | (Option.some (_, xs)) => (KayoBody.lift (__kayo_fn_one_coll th key app r xs)) | Option.none => (do let __k_if_2 ← (if (key == "SET.size") then ((__kayo_req_partial_size_kept th s p)) else pure false); if __k_if_2 then (pure (CollOut.Val app)) else (pure CollOut.Stuck)))) | ((s :: [t]), (p :: [q])) => (if (key == "LIST.push") then (do let __k_scrut_3 ← ((__kayo_req_arg_items th t q)); (match __k_scrut_3 with | (Option.some (c, xs)) => (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_write_coll c ([(__kayo_fn_elem_of c [p])] ++ xs))); pure (CollOut.Val __k_ca_4)) | Option.none => (pure CollOut.Stuck))) else (do let __k_if_6 ← (do let __k_sc_5 ← (if (key == "LIST.in") then pure true else (pure (key == "SET.in"))); if __k_sc_5 then pure true else (pure (key == "MAP.in_keys"))); if __k_if_6 then (do let __k_scrut_7 ← ((__kayo_req_arg_items th t q)); (match __k_scrut_7 with | (Option.some (_, xs)) => (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_member th p xs)); KayoLift.kLift (__kayo_fn_bool_out r __k_arg_8)) | Option.none => (pure CollOut.Stuck))) else (do let __k_scrut_11 ← (do let __k_t1_9 ← ((__kayo_req_arg_items th s p)); let __k_t2_10 ← ((__kayo_req_arg_items th t q)); pure (__k_t1_9, __k_t2_10)); (match __k_scrut_11 with | ((Option.some (c, xs)), (Option.some (_, ys))) => (KayoBody.lift (__kayo_fn_two_colls th key r c xs ys)) | ((Option.some (c, [])), Option.none) => (do let __k_if_14 ← (do let __k_sc_13 ← (do let __k_sc_12 ← (if (key == "LIST.concat") then (pure (s == r)) else pure false); if __k_sc_12 then (pure (t == r)) else pure false); if __k_sc_13 then (KayoBody.lift (__kayo_fn_made_list_valued th q)) else pure false); if __k_if_14 then (pure (CollOut.Val q)) else (KayoBody.lift (__kayo_fn_coll_item1 th key c ([] : List KorePattern) q))) | (Option.none, (Option.some (_, []))) => (do let __k_if_17 ← (do let __k_sc_16 ← (do let __k_sc_15 ← (if (key == "LIST.concat") then (pure (s == r)) else pure false); if __k_sc_15 then (pure (t == r)) else pure false); if __k_sc_16 then (KayoBody.lift (__kayo_fn_made_list_valued th p)) else pure false); if __k_if_17 then (pure (CollOut.Val p)) else (pure CollOut.Stuck)) | ((Option.some (c, xs)), Option.none) => (KayoBody.lift (__kayo_fn_coll_item1 th key c xs q)) | _ => (pure CollOut.Stuck))))) | ((s :: (_ :: [t])), (p :: (q :: [v]))) => (if (key == "LIST.updateAll") then (do let __k_scrut_22 ← (do let __k_t1_18 ← ((__kayo_req_arg_items th s p)); let __k_t2_21 ← (do let __k_t1_19 ← (KayoBody.lift (__kayo_fn_int_arg th q)); let __k_t2_20 ← ((__kayo_req_arg_items th t v)); pure (__k_t1_19, __k_t2_20)); pure (__k_t1_18, __k_t2_21)); (match __k_scrut_22 with | ((Option.some (c, xs)), ((Option.some k), (Option.some (_, ys)))) => (KayoBody.lift (__kayo_fn_list_update_all th c xs k ys)) | _ => (pure CollOut.Stuck))) else (do let __k_scrut_23 ← ((__kayo_req_arg_items th s p)); (match __k_scrut_23 with | (Option.some (c, xs)) => (KayoBody.lift (__kayo_fn_coll_item2 th key c xs q v)) | Option.none => (if (key == "LIST.range") then (do let __k_scrut_29 ← (do let __k_t2_28 ← (do let __k_t1_24 ← (KayoBody.lift (__kayo_fn_list_parts th p)); let __k_t2_27 ← (do let __k_t1_25 ← (KayoBody.lift (__kayo_fn_int_arg th q)); let __k_t2_26 ← (KayoBody.lift (__kayo_fn_int_arg th v)); pure (__k_t1_25, __k_t2_26)); pure (__k_t1_24, __k_t2_27)); pure ((__kayo_fn_coll_or_partial th r), __k_t2_28)); (match __k_scrut_29 with | ((Option.some c), ((Option.some xs), ((Option.some a), (Option.some b)))) => (do let __k_arg_33 ← (do let __k_fl_30 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_30 (fun __fold_el_1 => (let x := __fold_el_1; (pure (Option.some (__kayo_fn_elem_of c [x])))))); KayoBody.lift (__kayo_fn_list_range th c __k_arg_33 a b)) | _ => (pure CollOut.Stuck))) else (pure CollOut.Stuck))))) | ((s :: (_ :: (_ :: [_]))), (p :: (q :: (n :: [v])))) => (do let __k_scrut_34 ← ((__kayo_req_arg_items th s p)); (match __k_scrut_34 with | (Option.some (c, xs)) => (KayoBody.lift (__kayo_fn_coll_item3 th key c xs q n v)) | Option.none => (pure CollOut.Stuck))) | _ => (pure CollOut.Stuck)))
def __kayo_body_coll_raw (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : KayoBody kayo_arg_itemsIn kayo_arg_itemsOut Empty CollOut :=
  (let app := (KorePattern.App (KoreApp.App f ([] : List KoreSort) args)); (let __k_scrut_1 := (__kayo_fn_sym_sorts th f); (match __k_scrut_1 with | Option.none => (pure CollOut.Stuck) | (Option.some (sorts, r)) => (do let __k_if_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (key == "LIST.unit") then pure true else (pure (key == "SET.unit"))); if __k_sc_2 then pure true else (pure (key == "MAP.unit"))); if __k_sc_3 then pure true else (pure (key == "LIST.element"))); if __k_sc_4 then pure true else (pure (key == "SET.element"))); if __k_sc_5 then pure true else (pure (key == "MAP.element"))); if __k_if_6 then (let __k_scrut_7 := (__kayo_fn_coll_or_partial th r); (match __k_scrut_7 with | (Option.some _) => (pure (CollOut.Val app)) | Option.none => (do let __k_if_8 ← (if (!(th).explicit) then (pure (__kayo_fn_other_domain th key r)) else pure false); if __k_if_8 then (pure CollOut.NoVal) else (pure CollOut.Stuck)))) else (do let __k_if_10 ← (do let __k_sc_9 ← (if (key == "LIST.concat") then pure true else (pure (key == "SET.concat"))); if __k_sc_9 then pure true else (pure (key == "MAP.concat"))); if __k_if_10 then (let __k_scrut_11 := (__kayo_fn_coll_at th r); (match __k_scrut_11 with | (Option.some _) => ((__kayo_req_coll_ops th key app sorts r args)) | Option.none => (let __k_scrut_12 := (__kayo_fn_partial_coll th r); (match __k_scrut_12 with | (Option.some c) => (KayoBody.lift (__kayo_fn_partial_concat th c app args)) | Option.none => ((__kayo_req_coll_ops th key app sorts r args)))))) else ((__kayo_req_coll_ops th key app sorts r args)))))))
def __kayo_body_partial_size_kept (th : Theory) (s : KoreSort) (p : KorePattern) : KayoBody kayo_arg_itemsIn kayo_arg_itemsOut Empty Bool :=
  (do let __k_sc_1 ← (do let __k_sc_0 ← (if (th).explicit then (pure (__kayo_fn_is_partial th s)) else pure false); if __k_sc_0 then (pure (!(__kayo_fn_facts_read th))) else pure false); if __k_sc_1 then (match p with | (KorePattern.App (KoreApp.App g [] gargs)) => (let __k_scrut_2 := (KayoMap.get (th).hooks g); (match __k_scrut_2 with | (Option.some hk) => (do let __k_sc_3 ← (if (__kayo_fn_is_coll_key hk) then (pure (!(__kayo_fn_is_coll_ctor hk))) else pure false); if __k_sc_3 then (do let __k_scrut_4 ← ((__kayo_req_coll_raw th hk g gargs)); (match __k_scrut_4 with | (CollOut.Val v) => (let __k_scrut_5 := (__kayo_fn_coll_or_partial th s); (match __k_scrut_5 with | (Option.some c) => (do let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_coll_items c v)); pure (__k_cmp_6 != Option.none)) | Option.none => (pure false))) | _ => (pure false))) else pure false) | Option.none => (pure false))) | _ => (pure false)) else pure false)
def kayo_arg_items_body : kayo_arg_itemsIn → KayoBody kayo_arg_itemsIn kayo_arg_itemsOut Empty kayo_arg_itemsOut
  | .call_arg_items th s p => do let v ← __kayo_body_arg_items th s p; pure (.ret_arg_items v)
  | .call_coll_ops th key app sorts r args => do let v ← __kayo_body_coll_ops th key app sorts r args; pure (.ret_coll_ops v)
  | .call_coll_ops_rest th key app sorts r args => do let v ← __kayo_body_coll_ops_rest th key app sorts r args; pure (.ret_coll_ops_rest v)
  | .call_coll_raw th key f args => do let v ← __kayo_body_coll_raw th key f args; pure (.ret_coll_raw v)
  | .call_partial_size_kept th s p => do let v ← __kayo_body_partial_size_kept th s p; pure (.ret_partial_size_kept v)
def kayo_arg_items_step (r : kayo_arg_itemsIn → Outcome kayo_arg_itemsOut) (s : kayo_arg_itemsIn) := (kayo_arg_items_body s).run r
theorem kayo_arg_items_fuel_mono : FuelMono (runFuel kayo_arg_items_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_arg_items_body)
theorem kayo_arg_items_step_eq (__r : kayo_arg_itemsIn → Outcome kayo_arg_itemsOut) (th : Theory) (s : KoreSort) (p : KorePattern) :
    kayo_arg_items_step __r (.call_arg_items th s p) =
      KayoProg.run (do let v ← __kayo_body_arg_items th s p; pure (.ret_arg_items v)) __r := rfl
abbrev kayo_coll_opsIn := kayo_arg_itemsIn
abbrev kayo_coll_opsOut := kayo_arg_itemsOut
abbrev kayo_coll_ops_step := kayo_arg_items_step
theorem kayo_coll_ops_fuel_mono : FuelMono (runFuel kayo_coll_ops_step) := kayo_arg_items_fuel_mono
theorem kayo_coll_ops_step_eq (__r : kayo_arg_itemsIn → Outcome kayo_arg_itemsOut) (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) :
    kayo_coll_ops_step __r (.call_coll_ops th key app sorts r args) =
      KayoProg.run (do let v ← __kayo_body_coll_ops th key app sorts r args; pure (.ret_coll_ops v)) __r := rfl
abbrev kayo_coll_ops_restIn := kayo_arg_itemsIn
abbrev kayo_coll_ops_restOut := kayo_arg_itemsOut
abbrev kayo_coll_ops_rest_step := kayo_arg_items_step
theorem kayo_coll_ops_rest_fuel_mono : FuelMono (runFuel kayo_coll_ops_rest_step) := kayo_arg_items_fuel_mono
theorem kayo_coll_ops_rest_step_eq (__r : kayo_arg_itemsIn → Outcome kayo_arg_itemsOut) (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) :
    kayo_coll_ops_rest_step __r (.call_coll_ops_rest th key app sorts r args) =
      KayoProg.run (do let v ← __kayo_body_coll_ops_rest th key app sorts r args; pure (.ret_coll_ops_rest v)) __r := rfl
abbrev kayo_coll_rawIn := kayo_arg_itemsIn
abbrev kayo_coll_rawOut := kayo_arg_itemsOut
abbrev kayo_coll_raw_step := kayo_arg_items_step
theorem kayo_coll_raw_fuel_mono : FuelMono (runFuel kayo_coll_raw_step) := kayo_arg_items_fuel_mono
theorem kayo_coll_raw_step_eq (__r : kayo_arg_itemsIn → Outcome kayo_arg_itemsOut) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    kayo_coll_raw_step __r (.call_coll_raw th key f args) =
      KayoProg.run (do let v ← __kayo_body_coll_raw th key f args; pure (.ret_coll_raw v)) __r := rfl
abbrev kayo_partial_size_keptIn := kayo_arg_itemsIn
abbrev kayo_partial_size_keptOut := kayo_arg_itemsOut
abbrev kayo_partial_size_kept_step := kayo_arg_items_step
theorem kayo_partial_size_kept_fuel_mono : FuelMono (runFuel kayo_partial_size_kept_step) := kayo_arg_items_fuel_mono
theorem kayo_partial_size_kept_step_eq (__r : kayo_arg_itemsIn → Outcome kayo_arg_itemsOut) (th : Theory) (s : KoreSort) (p : KorePattern) :
    kayo_partial_size_kept_step __r (.call_partial_size_kept th s p) =
      KayoProg.run (do let v ← __kayo_body_partial_size_kept th s p; pure (.ret_partial_size_kept v)) __r := rfl
def __kayo_fn_arg_items_fuel (fuel : Nat) (th : Theory) (s : KoreSort) (p : KorePattern) : Outcome (Option (Coll × (List KorePattern))) := do
  match ← runFuel kayo_arg_items_step fuel (.call_arg_items th s p) with
  | .ret_arg_items v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_arg_items := @__kayo_fn_arg_items_fuel
def __kayo_fn_arg_items (th : Theory) (s : KoreSort) (p : KorePattern) : Outcome (Option (Coll × (List KorePattern))) := __kayo_fn_arg_items_fuel defaultFuel th s p
def __kayo_fn_coll_ops_fuel (fuel : Nat) (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) : Outcome CollOut := do
  match ← runFuel kayo_arg_items_step fuel (.call_coll_ops th key app sorts r args) with
  | .ret_coll_ops v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_coll_ops := @__kayo_fn_coll_ops_fuel
def __kayo_fn_coll_ops (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) : Outcome CollOut := __kayo_fn_coll_ops_fuel defaultFuel th key app sorts r args
def __kayo_fn_coll_ops_rest_fuel (fuel : Nat) (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) : Outcome CollOut := do
  match ← runFuel kayo_arg_items_step fuel (.call_coll_ops_rest th key app sorts r args) with
  | .ret_coll_ops_rest v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_coll_ops_rest := @__kayo_fn_coll_ops_rest_fuel
def __kayo_fn_coll_ops_rest (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) : Outcome CollOut := __kayo_fn_coll_ops_rest_fuel defaultFuel th key app sorts r args
def __kayo_fn_coll_raw_fuel (fuel : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : Outcome CollOut := do
  match ← runFuel kayo_arg_items_step fuel (.call_coll_raw th key f args) with
  | .ret_coll_raw v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_coll_raw := @__kayo_fn_coll_raw_fuel
def __kayo_fn_coll_raw (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : Outcome CollOut := __kayo_fn_coll_raw_fuel defaultFuel th key f args
def __kayo_fn_partial_size_kept_fuel (fuel : Nat) (th : Theory) (s : KoreSort) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_arg_items_step fuel (.call_partial_size_kept th s p) with
  | .ret_partial_size_kept v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_partial_size_kept := @__kayo_fn_partial_size_kept_fuel
def __kayo_fn_partial_size_kept (th : Theory) (s : KoreSort) (p : KorePattern) : Outcome Bool := __kayo_fn_partial_size_kept_fuel defaultFuel th s p
end
def __kayo_fn_partial_in (th : Theory) (ss : (List KoreSort)) : Bool :=
  Id.run ((if (th).partial_on then (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (pure (__kayo_fn_is_partial th s)))) __k_fi_1) else pure false) : Id Bool)
@[expose] section
inductive kayo_certainIn where
  | call_certain (th : Theory) (p : KorePattern)
  | call_counted (th : Theory) (p : KorePattern)
inductive kayo_certainOut where
  | ret_certain : Bool → kayo_certainOut
  | ret_counted : Bool → kayo_certainOut
abbrev __kayo_req_certain {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_certainIn kayo_certainOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_certain th p)) fun
    | .ret_certain v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_counted {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_certainIn kayo_certainOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_counted th p)) fun
    | .ret_counted v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_certain (th : Theory) (p : KorePattern) : KayoBody kayo_certainIn kayo_certainOut Empty Bool :=
  (match p with | (KorePattern.Dv _ _) => (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_held th p)); pure (!__k_nb_0)) | (KorePattern.App (KoreApp.App f _ xs)) => (do let __k_sc_6 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (f == "inj") then pure true else (pure (KayoSet.contains (th).total f))); if __k_sc_1 then pure true else (if (KayoSet.contains (th).ctors f) then (pure ((__kayo_fn_reading th "constructor-term-value-count") == (Option.some "one-value"))) else pure false)); if __k_sc_2 then pure true else (pure (__kayo_fn_is_coll_ctor (KayoMap.getOr (th).hooks f "")))); if __k_sc_3 then (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun acc x => (if acc then ((__kayo_req_certain th x)) else pure false)) __k_fi_5) else pure false); if __k_sc_6 then pure true else ((__kayo_req_counted th p))) | _ => (pure false))
def __kayo_body_counted (th : Theory) (p : KorePattern) : KayoBody kayo_certainIn kayo_certainOut Empty Bool :=
  (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_made_of th p)); pure (__k_cmp_0 != Option.none)); if __k_sc_1 then pure true else (do let __k_sc_3 ← (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_list_count th p)); pure (__k_cmp_2 != Option.none)); if __k_sc_3 then (match p with | (KorePattern.App (KoreApp.App f [] xs)) => (do let __k_sc_4 ← (if ((KayoMap.get (th).hooks f) == (Option.some "LIST.range")) then pure true else (pure ((KayoMap.get (th).hooks f) == (Option.some "LIST.concat")))); if __k_sc_4 then (do let __k_fl_5 ← (pure xs); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc x => (if acc then ((__kayo_req_certain th x)) else pure false)) __k_fi_6) else pure false) | _ => (pure false)) else pure false))
def kayo_certain_body : kayo_certainIn → KayoBody kayo_certainIn kayo_certainOut Empty kayo_certainOut
  | .call_certain th p => do let v ← __kayo_body_certain th p; pure (.ret_certain v)
  | .call_counted th p => do let v ← __kayo_body_counted th p; pure (.ret_counted v)
def kayo_certain_step (r : kayo_certainIn → Outcome kayo_certainOut) (s : kayo_certainIn) := (kayo_certain_body s).run r
theorem kayo_certain_fuel_mono : FuelMono (runFuel kayo_certain_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_certain_body)
theorem kayo_certain_step_eq (__r : kayo_certainIn → Outcome kayo_certainOut) (th : Theory) (p : KorePattern) :
    kayo_certain_step __r (.call_certain th p) =
      KayoProg.run (do let v ← __kayo_body_certain th p; pure (.ret_certain v)) __r := rfl
abbrev kayo_countedIn := kayo_certainIn
abbrev kayo_countedOut := kayo_certainOut
abbrev kayo_counted_step := kayo_certain_step
theorem kayo_counted_fuel_mono : FuelMono (runFuel kayo_counted_step) := kayo_certain_fuel_mono
theorem kayo_counted_step_eq (__r : kayo_certainIn → Outcome kayo_certainOut) (th : Theory) (p : KorePattern) :
    kayo_counted_step __r (.call_counted th p) =
      KayoProg.run (do let v ← __kayo_body_counted th p; pure (.ret_counted v)) __r := rfl
def __kayo_fn_certain_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_certain_step fuel (.call_certain th p) with
  | .ret_certain v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_certain := @__kayo_fn_certain_fuel
def __kayo_fn_certain (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_certain_fuel defaultFuel th p
def __kayo_fn_counted_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_certain_step fuel (.call_counted th p) with
  | .ret_counted v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_counted := @__kayo_fn_counted_fuel
def __kayo_fn_counted (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_counted_fuel defaultFuel th p
end
@[expose] section
inductive kayo_doubtful_atomsIn where
  | call_doubtful_atoms (th : Theory) (p : KorePattern)
inductive kayo_doubtful_atomsOut where
  | ret_doubtful_atoms : (List KorePattern) → kayo_doubtful_atomsOut
abbrev __kayo_req_doubtful_atoms {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_doubtful_atomsIn kayo_doubtful_atomsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_doubtful_atoms th p)) fun
    | .ret_doubtful_atoms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_doubtful_atoms (th : Theory) (p : KorePattern) : KayoBody kayo_doubtful_atomsIn kayo_doubtful_atomsOut Empty (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App _ _ xs)) => (do let __k_lv_3 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc x => (do let __k_b_2 ← ((__kayo_req_doubtful_atoms th x)); pure (acc ++ __k_b_2))) __k_fi_1); (let inner := __k_lv_3; (do let __k_if_5 ← (if (inner == ([] : List KorePattern)) then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_certain th p)); pure (!__k_nb_4)) else pure false); if __k_if_5 then (pure [p]) else (pure inner)))) | (KorePattern.Dv _ _) => (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_certain th p)); if __k_if_6 then (pure ([] : List KorePattern)) else (pure [p])) | _ => (pure [p]))
def kayo_doubtful_atoms_body : kayo_doubtful_atomsIn → KayoBody kayo_doubtful_atomsIn kayo_doubtful_atomsOut Empty kayo_doubtful_atomsOut
  | .call_doubtful_atoms th p => do let v ← __kayo_body_doubtful_atoms th p; pure (.ret_doubtful_atoms v)
def kayo_doubtful_atoms_step (r : kayo_doubtful_atomsIn → Outcome kayo_doubtful_atomsOut) (s : kayo_doubtful_atomsIn) := (kayo_doubtful_atoms_body s).run r
theorem kayo_doubtful_atoms_fuel_mono : FuelMono (runFuel kayo_doubtful_atoms_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_doubtful_atoms_body)
def __kayo_fn_doubtful_atoms_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_doubtful_atoms_step fuel (.call_doubtful_atoms th p) with
  | .ret_doubtful_atoms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_doubtful_atoms := @__kayo_fn_doubtful_atoms_fuel
def __kayo_fn_doubtful_atoms (th : Theory) (p : KorePattern) : Outcome (List KorePattern) := __kayo_fn_doubtful_atoms_fuel defaultFuel th p
end
@[expose] section
inductive kayo_has_blankIn where
  | call_has_blank (p : KorePattern)
inductive kayo_has_blankOut where
  | ret_has_blank : Bool → kayo_has_blankOut
abbrev __kayo_req_has_blank {ε : Type} (p : KorePattern) : KayoBody kayo_has_blankIn kayo_has_blankOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_has_blank p)) fun
    | .ret_has_blank v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_has_blank (p : KorePattern) : KayoBody kayo_has_blankIn kayo_has_blankOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ xs)) => (if (f == "") then pure true else (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_has_blank x)))) __k_fi_1)) | _ => (pure false))
def kayo_has_blank_body : kayo_has_blankIn → KayoBody kayo_has_blankIn kayo_has_blankOut Empty kayo_has_blankOut
  | .call_has_blank p => do let v ← __kayo_body_has_blank p; pure (.ret_has_blank v)
def kayo_has_blank_step (r : kayo_has_blankIn → Outcome kayo_has_blankOut) (s : kayo_has_blankIn) := (kayo_has_blank_body s).run r
theorem kayo_has_blank_fuel_mono : FuelMono (runFuel kayo_has_blank_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_has_blank_body)
def __kayo_fn_has_blank_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_has_blank_step fuel (.call_has_blank p) with
  | .ret_has_blank v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_has_blank := @__kayo_fn_has_blank_fuel
def __kayo_fn_has_blank (p : KorePattern) : Outcome Bool := __kayo_fn_has_blank_fuel defaultFuel p
end
@[expose] section
inductive kayo_loose_atomsIn where
  | call_loose_atoms (th : Theory) (p : KorePattern)
inductive kayo_loose_atomsOut where
  | ret_loose_atoms : (List KorePattern) → kayo_loose_atomsOut
abbrev __kayo_req_loose_atoms {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_loose_atomsIn kayo_loose_atomsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_loose_atoms th p)) fun
    | .ret_loose_atoms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_loose_atoms (th : Theory) (p : KorePattern) : KayoBody kayo_loose_atomsIn kayo_loose_atomsOut Empty (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App f _ xs)) => (do let __k_if_1 ← (do let __k_sc_0 ← (if (KayoSet.contains (th).funcs f) then (pure (!(KayoSet.contains (th).total f))) else pure false); if __k_sc_0 then (pure ((KayoMap.getOr (th).hooks f "") == "")) else pure false); if __k_if_1 then (pure [p]) else (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure ([] : List KorePattern)); __k_fl_2.foldlM (fun acc x => (do let __k_b_4 ← ((__kayo_req_loose_atoms th x)); pure (acc ++ __k_b_4))) __k_fi_3)) | _ => (pure ([] : List KorePattern)))
def kayo_loose_atoms_body : kayo_loose_atomsIn → KayoBody kayo_loose_atomsIn kayo_loose_atomsOut Empty kayo_loose_atomsOut
  | .call_loose_atoms th p => do let v ← __kayo_body_loose_atoms th p; pure (.ret_loose_atoms v)
def kayo_loose_atoms_step (r : kayo_loose_atomsIn → Outcome kayo_loose_atomsOut) (s : kayo_loose_atomsIn) := (kayo_loose_atoms_body s).run r
theorem kayo_loose_atoms_fuel_mono : FuelMono (runFuel kayo_loose_atoms_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_loose_atoms_body)
def __kayo_fn_loose_atoms_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_loose_atoms_step fuel (.call_loose_atoms th p) with
  | .ret_loose_atoms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_loose_atoms := @__kayo_fn_loose_atoms_fuel
def __kayo_fn_loose_atoms (th : Theory) (p : KorePattern) : Outcome (List KorePattern) := __kayo_fn_loose_atoms_fuel defaultFuel th p
end
@[expose] section
inductive kayo_occurs_inIn where
  | call_occurs_in (x : KorePattern) (p : KorePattern)
inductive kayo_occurs_inOut where
  | ret_occurs_in : Bool → kayo_occurs_inOut
abbrev __kayo_req_occurs_in {ε : Type} (x : KorePattern) (p : KorePattern) : KayoBody kayo_occurs_inIn kayo_occurs_inOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_occurs_in x p)) fun
    | .ret_occurs_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_occurs_in (x : KorePattern) (p : KorePattern) : KayoBody kayo_occurs_inIn kayo_occurs_inOut Empty Bool :=
  (if (x == p) then pure true else (match p with | (KorePattern.App (KoreApp.App _ _ xs)) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc y => (if acc then pure true else ((__kayo_req_occurs_in x y)))) __k_fi_1) | _ => (pure false)))
def kayo_occurs_in_body : kayo_occurs_inIn → KayoBody kayo_occurs_inIn kayo_occurs_inOut Empty kayo_occurs_inOut
  | .call_occurs_in x p => do let v ← __kayo_body_occurs_in x p; pure (.ret_occurs_in v)
def kayo_occurs_in_step (r : kayo_occurs_inIn → Outcome kayo_occurs_inOut) (s : kayo_occurs_inIn) := (kayo_occurs_in_body s).run r
theorem kayo_occurs_in_fuel_mono : FuelMono (runFuel kayo_occurs_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_occurs_in_body)
def __kayo_fn_occurs_in_fuel (fuel : Nat) (x : KorePattern) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_occurs_in_step fuel (.call_occurs_in x p) with
  | .ret_occurs_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_occurs_in := @__kayo_fn_occurs_in_fuel
def __kayo_fn_occurs_in (x : KorePattern) (p : KorePattern) : Outcome Bool := __kayo_fn_occurs_in_fuel defaultFuel x p
end
def __kayo_fn_settle_partial (th : Theory) (key : String) (app : KorePattern) (args : (List KorePattern)) (out : CollOut) : Outcome CollOut :=
  ((match out with | (CollOut.Val v) => (if (__kayo_fn_is_coll_ctor key) then (pure out) else (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_has_blank v)); if __k_if_0 then (pure (CollOut.Val app)) else (do let __k_lv_4 ← (do let __k_fl_1 ← (pure args); let __k_fi_2 ← (pure ([] : List KorePattern)); __k_fl_1.foldlM (fun acc a => (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_doubtful_atoms th a)); pure (acc ++ __k_b_3))) __k_fi_2); (let atoms := __k_lv_4; (do let __k_if_9 ← (do let __k_fl_5 ← (pure atoms); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc x => (if acc then (do let __k_sc_7 ← (KayoBody.lift (__kayo_fn_occurs_in x v)); if __k_sc_7 then pure true else (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_loose_atoms th x)); pure (__k_cmp_8 == [x]))) else pure false)) __k_fi_6); if __k_if_9 then (pure out) else (pure (CollOut.Val app))))))) | _ => (pure out)) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
@[expose] section
inductive kayo_coll_answerIn where
  | call_coll_answer (th : Theory) (key : String) (f : String) (args : (List KorePattern))
inductive kayo_coll_answerOut where
  | ret_coll_answer : CollOut → kayo_coll_answerOut
abbrev __kayo_req_coll_answer {ε : Type} (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : KayoBody kayo_coll_answerIn kayo_coll_answerOut ε CollOut :=
  KayoBody.bind (KayoBody.request (.call_coll_answer th key f args)) fun
    | .ret_coll_answer v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_coll_answer (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : KayoBody kayo_coll_answerIn kayo_coll_answerOut Empty CollOut :=
  (if (!(th).partial_on) then (KayoBody.lift (__kayo_fn_coll_raw th key f args)) else (let __k_scrut_0 := (__kayo_fn_sym_sorts th f); (match __k_scrut_0 with | Option.none => (pure CollOut.Stuck) | (Option.some (sorts, r)) => (if (__kayo_fn_partial_in th (sorts ++ [r])) then (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_coll_raw th key f args)); KayoBody.lift (__kayo_fn_settle_partial th key (KorePattern.App (KoreApp.App f ([] : List KoreSort) args)) args __k_arg_1)) else (KayoBody.lift (__kayo_fn_coll_raw th key f args))))))
def kayo_coll_answer_body : kayo_coll_answerIn → KayoBody kayo_coll_answerIn kayo_coll_answerOut Empty kayo_coll_answerOut
  | .call_coll_answer th key f args => do let v ← __kayo_body_coll_answer th key f args; pure (.ret_coll_answer v)
def kayo_coll_answer_step (r : kayo_coll_answerIn → Outcome kayo_coll_answerOut) (s : kayo_coll_answerIn) := (kayo_coll_answer_body s).run r
theorem kayo_coll_answer_fuel_mono : FuelMono (runFuel kayo_coll_answer_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_coll_answer_body)
def __kayo_fn_coll_answer_fuel (fuel : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : Outcome CollOut := do
  match ← runFuel kayo_coll_answer_step fuel (.call_coll_answer th key f args) with
  | .ret_coll_answer v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_coll_answer := @__kayo_fn_coll_answer_fuel
def __kayo_fn_coll_answer (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : Outcome CollOut := __kayo_fn_coll_answer_fuel defaultFuel th key f args
end
@[expose] section
inductive kayo_holds_free_literalIn where
  | call_holds_free_literal (th : Theory) (p : KorePattern)
inductive kayo_holds_free_literalOut where
  | ret_holds_free_literal : Bool → kayo_holds_free_literalOut
abbrev __kayo_req_holds_free_literal {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_holds_free_literalIn kayo_holds_free_literalOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_holds_free_literal th p)) fun
    | .ret_holds_free_literal v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_holds_free_literal (th : Theory) (p : KorePattern) : KayoBody kayo_holds_free_literalIn kayo_holds_free_literalOut Empty Bool :=
  (match p with | (KorePattern.Dv s raw) => (if ((__kayo_fn_dv_domain th s) == (Option.some "FLOAT.Float")) then (do let __k_nb_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_float_literal __k_arg_0)); pure (!__k_nb_1)) else pure false) | (KorePattern.App (KoreApp.App _ _ xs)) => (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_holds_free_literal th x)))) __k_fi_3) | _ => (pure false))
def kayo_holds_free_literal_body : kayo_holds_free_literalIn → KayoBody kayo_holds_free_literalIn kayo_holds_free_literalOut Empty kayo_holds_free_literalOut
  | .call_holds_free_literal th p => do let v ← __kayo_body_holds_free_literal th p; pure (.ret_holds_free_literal v)
def kayo_holds_free_literal_step (r : kayo_holds_free_literalIn → Outcome kayo_holds_free_literalOut) (s : kayo_holds_free_literalIn) := (kayo_holds_free_literal_body s).run r
theorem kayo_holds_free_literal_fuel_mono : FuelMono (runFuel kayo_holds_free_literal_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_holds_free_literal_body)
def __kayo_fn_holds_free_literal_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_holds_free_literal_step fuel (.call_holds_free_literal th p) with
  | .ret_holds_free_literal v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_free_literal := @__kayo_fn_holds_free_literal_fuel
def __kayo_fn_holds_free_literal (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_holds_free_literal_fuel defaultFuel th p
end
def __kayo_fn_several (th : Theory) (n : KorePattern) : Outcome Bool :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_int_arg th n)); (match __k_scrut_0 with | (Option.some k) => (pure (decide (k >= (2 : Int)))) | Option.none => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_copies_free_literal (th : Theory) (p : KorePattern) : Outcome Bool :=
  ((match p with | (KorePattern.App (KoreApp.App f [] (_ :: (_ :: (n :: [v]))))) => (do let __k_sc_0 ← (if ((KayoMap.get (th).hooks f) == (Option.some "LIST.fill")) then (KayoBody.lift (__kayo_fn_holds_free_literal th v)) else pure false); if __k_sc_0 then (KayoBody.lift (__kayo_fn_several th n)) else pure false) | (KorePattern.App (KoreApp.App f [] (n :: [v]))) => (do let __k_sc_1 ← (if ((KayoMap.get (th).hooks f) == (Option.some "LIST.make")) then (KayoBody.lift (__kayo_fn_holds_free_literal th v)) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_several th n)) else pure false) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_settle_value (th : Theory) (key : String) (app : KorePattern) (args : (List KorePattern)) (out : CollOut) : Outcome CollOut :=
  ((match out with | (CollOut.Val v) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_copies_free_literal th app)); if __k_if_0 then (pure (CollOut.Val app)) else (do let __k_if_6 ← (do let __k_sc_5 ← (if (__kayo_fn_is_coll_ctor key) then pure true else (do let __k_fl_1 ← (pure args); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc a => (if acc then (do let __k_fl_3 ← (KayoBody.lift (__kayo_fn_loose_atoms th a)); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun ok x => (if ok then (KayoBody.lift (__kayo_fn_occurs_in x v)) else pure false)) __k_fi_4) else pure false)) __k_fi_2)); if __k_sc_5 then pure true else (pure (!(KayoMap.contains (th).readings "#unnamed")))); if __k_if_6 then (pure out) else (pure (CollOut.Halt (KoreEnd.Unsupported "residual-dropped"))))) | _ => (pure out)) : KayoBody Unit Unit Empty CollOut).run (fun _ => .timeout)
@[expose] section
inductive kayo_coll_hookIn where
  | call_coll_hook (th : Theory) (key : String) (f : String) (args : (List KorePattern))
inductive kayo_coll_hookOut where
  | ret_coll_hook : CollOut → kayo_coll_hookOut
abbrev __kayo_req_coll_hook {ε : Type} (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : KayoBody kayo_coll_hookIn kayo_coll_hookOut ε CollOut :=
  KayoBody.bind (KayoBody.request (.call_coll_hook th key f args)) fun
    | .ret_coll_hook v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_coll_hook (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : KayoBody kayo_coll_hookIn kayo_coll_hookOut Empty CollOut :=
  (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_coll_answer th key f args)); KayoBody.lift (__kayo_fn_settle_value th key (KorePattern.App (KoreApp.App f ([] : List KoreSort) args)) args __k_arg_0))
def kayo_coll_hook_body : kayo_coll_hookIn → KayoBody kayo_coll_hookIn kayo_coll_hookOut Empty kayo_coll_hookOut
  | .call_coll_hook th key f args => do let v ← __kayo_body_coll_hook th key f args; pure (.ret_coll_hook v)
def kayo_coll_hook_step (r : kayo_coll_hookIn → Outcome kayo_coll_hookOut) (s : kayo_coll_hookIn) := (kayo_coll_hook_body s).run r
theorem kayo_coll_hook_fuel_mono : FuelMono (runFuel kayo_coll_hook_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_coll_hook_body)
def __kayo_fn_coll_hook_fuel (fuel : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : Outcome CollOut := do
  match ← runFuel kayo_coll_hook_step fuel (.call_coll_hook th key f args) with
  | .ret_coll_hook v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_coll_hook := @__kayo_fn_coll_hook_fuel
def __kayo_fn_coll_hook (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : Outcome CollOut := __kayo_fn_coll_hook_fuel defaultFuel th key f args
end
def __kayo_fn_partial_residual (th : Theory) (p : KorePattern) : Bool :=
  Id.run ((if (th).partial_on then (match p with | (KorePattern.App (KoreApp.App f [] _)) => (let key := (KayoMap.getOr (th).hooks f ""); (do let __k_sc_1 ← (if (__kayo_fn_is_coll_key key) then (pure (!(__kayo_fn_is_coll_ctor key))) else pure false); if __k_sc_1 then (let __k_scrut_2 := (__kayo_fn_sym_sorts th f); (match __k_scrut_2 with | (Option.some (sorts, r)) => (pure (__kayo_fn_partial_in th (sorts ++ [r]))) | Option.none => (pure false))) else pure false)) | _ => (pure false)) else pure false) : Id Bool)
@[expose] def __kayo_fn_kept_residual (th : Theory) (p : KorePattern) : Outcome Bool :=
  ((if (__kayo_fn_partial_residual th p) then pure true else (KayoBody.lift (__kayo_fn_copies_free_literal th p))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_unnamed_value_key (key : String) : Bool :=
  Id.run ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (key == "SET.choice") then pure true else (pure (key == "MAP.choice"))); if __k_sc_0 then pure true else (pure (key == "SET.set2list"))); if __k_sc_1 then pure true else (pure (key == "MAP.keys_list"))); if __k_sc_2 then pure true else (pure (key == "MAP.values"))) : Id Bool)
def __kayo_fn_kept_op (th : Theory) (f : String) (xs : (List KorePattern)) : Outcome Bool :=
  ((let key := (KayoMap.getOr (th).hooks f ""); (do let __k_sc_2 ← (do let __k_sc_1 ← (if (key != "LIST.make") then (pure (!(__kayo_fn_unnamed_value_key key))) else pure false); if __k_sc_1 then (pure (__kayo_fn_partial_residual th (KorePattern.App (KoreApp.App f ([] : List KoreSort) xs)))) else pure false); if __k_sc_2 then (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun acc x => (if acc then (KayoBody.lift (__kayo_fn_certain th x)) else pure false)) __k_fi_4) else pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_holds_unwrittenIn where
  | call_holds_unwritten (th : Theory) (p : KorePattern)
inductive kayo_holds_unwrittenOut where
  | ret_holds_unwritten : Bool → kayo_holds_unwrittenOut
abbrev __kayo_req_holds_unwritten {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_holds_unwrittenIn kayo_holds_unwrittenOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_holds_unwritten th p)) fun
    | .ret_holds_unwritten v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_holds_unwritten (th : Theory) (p : KorePattern) : KayoBody kayo_holds_unwrittenIn kayo_holds_unwrittenOut Empty Bool :=
  (do let __k_sc_0 ← (if (th).make_on then pure true else (pure (th).partial_on)); if __k_sc_0 then (match p with | (KorePattern.App (KoreApp.App f _ xs)) => (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_2 ← (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_made_of th p)); pure (__k_cmp_1 != Option.none)); if __k_sc_2 then (let __k_scrut_3 := (__kayo_fn_sym_sorts th f); (match __k_scrut_3 with | (Option.some (_, r)) => (pure ((__kayo_fn_coll_at th r) == Option.none)) | Option.none => (pure false))) else pure false); if __k_sc_4 then pure true else (KayoBody.lift (__kayo_fn_kept_op th f xs))); if __k_sc_5 then pure true else (do let __k_fl_6 ← (pure xs); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_holds_unwritten th x)))) __k_fi_7)) | _ => (pure false)) else pure false)
def kayo_holds_unwritten_body : kayo_holds_unwrittenIn → KayoBody kayo_holds_unwrittenIn kayo_holds_unwrittenOut Empty kayo_holds_unwrittenOut
  | .call_holds_unwritten th p => do let v ← __kayo_body_holds_unwritten th p; pure (.ret_holds_unwritten v)
def kayo_holds_unwritten_step (r : kayo_holds_unwrittenIn → Outcome kayo_holds_unwrittenOut) (s : kayo_holds_unwrittenIn) := (kayo_holds_unwritten_body s).run r
theorem kayo_holds_unwritten_fuel_mono : FuelMono (runFuel kayo_holds_unwritten_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_holds_unwritten_body)
def __kayo_fn_holds_unwritten_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_holds_unwritten_step fuel (.call_holds_unwritten th p) with
  | .ret_holds_unwritten v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_unwritten := @__kayo_fn_holds_unwritten_fuel
def __kayo_fn_holds_unwritten (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_holds_unwritten_fuel defaultFuel th p
end
@[expose] section
inductive kayo_unwritten_sortsIn where
  | call_unwritten_sorts (th : Theory) (p : KorePattern) (acc : (List KoreSort))
inductive kayo_unwritten_sortsOut where
  | ret_unwritten_sorts : (List KoreSort) → kayo_unwritten_sortsOut
abbrev __kayo_req_unwritten_sorts {ε : Type} (th : Theory) (p : KorePattern) (acc : (List KoreSort)) : KayoBody kayo_unwritten_sortsIn kayo_unwritten_sortsOut ε (List KoreSort) :=
  KayoBody.bind (KayoBody.request (.call_unwritten_sorts th p acc)) fun
    | .ret_unwritten_sorts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unwritten_sorts (th : Theory) (p : KorePattern) (acc : (List KoreSort)) : KayoBody kayo_unwritten_sortsIn kayo_unwritten_sortsOut Empty (List KoreSort) :=
  (match p with | (KorePattern.App (KoreApp.App f _ xs)) => (do let __k_lv_2 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun a x => ((__kayo_req_unwritten_sorts th x a))) __k_fi_1); (let below := __k_lv_2; (do let __k_scrut_4 ← (do let __k_t1_3 ← (KayoBody.lift (__kayo_fn_made_of th p)); pure (__k_t1_3, (__kayo_fn_sym_sorts th f))); (match __k_scrut_4 with | ((Option.some _), (Option.some (_, r))) => (do let __k_if_7 ← (if ((__kayo_fn_coll_at th r) != Option.none) then pure true else (do let __k_fl_5 ← (pure below); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun b s => (if b then pure true else (pure (s == r)))) __k_fi_6)); if __k_if_7 then (pure below) else (pure (below ++ [r]))) | _ => (pure below))))) | _ => (pure acc))
def kayo_unwritten_sorts_body : kayo_unwritten_sortsIn → KayoBody kayo_unwritten_sortsIn kayo_unwritten_sortsOut Empty kayo_unwritten_sortsOut
  | .call_unwritten_sorts th p acc => do let v ← __kayo_body_unwritten_sorts th p acc; pure (.ret_unwritten_sorts v)
def kayo_unwritten_sorts_step (r : kayo_unwritten_sortsIn → Outcome kayo_unwritten_sortsOut) (s : kayo_unwritten_sortsIn) := (kayo_unwritten_sorts_body s).run r
theorem kayo_unwritten_sorts_fuel_mono : FuelMono (runFuel kayo_unwritten_sorts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unwritten_sorts_body)
def __kayo_fn_unwritten_sorts_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (acc : (List KoreSort)) : Outcome (List KoreSort) := do
  match ← runFuel kayo_unwritten_sorts_step fuel (.call_unwritten_sorts th p acc) with
  | .ret_unwritten_sorts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unwritten_sorts := @__kayo_fn_unwritten_sorts_fuel
def __kayo_fn_unwritten_sorts (th : Theory) (p : KorePattern) (acc : (List KoreSort)) : Outcome (List KoreSort) := __kayo_fn_unwritten_sorts_fuel defaultFuel th p acc
end
@[expose] def __kayo_fn_unwritten_at (th : Theory) (p : KorePattern) : Outcome (Option KoreSort) :=
  ((match p with | (KorePattern.App (KoreApp.App f _ xs)) => (do let __k_if_2 ← (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_made_of th p)); pure (__k_cmp_0 != Option.none)); if __k_sc_1 then pure true else (KayoBody.lift (__kayo_fn_kept_op th f xs))); if __k_if_2 then (let __k_scrut_3 := (__kayo_fn_sym_sorts th f); (match __k_scrut_3 with | (Option.some (_, r)) => (if ((__kayo_fn_coll_at th r) == Option.none) then (pure (Option.some r)) else (pure Option.none)) | Option.none => (pure Option.none))) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
@[expose] def __kayo_fn_unwritten_beside_held (th : Theory) (p : KorePattern) : Outcome Bool :=
  ((do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_holds_unwritten th p)); if __k_sc_0 then (KayoBody.lift (__kayo_fn_held th p)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)

end KayoSpec
