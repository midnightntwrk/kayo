module
public import Spec.RefuteGround
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_axiom_bodies (ss : (List KoreSentence)) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_5 ← (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_3 then (pure Option.none) else (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_stated_body body)); pure (Option.some __k_arg_4))) | _ => (pure Option.none)); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_empty_cast_pairs (ss : (List KoreSentence)) (bodies : (List KorePattern)) : (List (KoreSort × KoreSort)) :=
  Id.run ((do let __k_lv_7 ← (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.SymbolDecl (KoreHead.Head m []) (a :: [b]) r attrs) => (do let __k_if_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (if (a == r) then (pure (b == r)) else pure false); if __k_sc_3 then (pure (__kayo_fn_bare attrs "function")) else pure false); if __k_sc_4 then (pure (__kayo_fn_bare attrs "total")) else pure false); if __k_sc_5 then (pure (__kayo_fn_bare attrs "idem")) else pure false); if __k_if_6 then (pure (Option.some m)) else (pure Option.none)) | _ => (pure Option.none))))); (let coverers := __k_lv_7; (if (coverers == ([] : List String)) then (pure ([] : List (KoreSort × KoreSort))) else (do let __k_fl_8 ← (pure bodies); kayoFilterMapGather (β := (KoreSort × KoreSort)) __k_fl_8 (fun __fold_el_4 => (let b := __fold_el_4; (match b with | (KorePattern.Not _ (KorePattern.And _ (x :: [y]))) => (let __k_scrut_11 := (x, y); (match __k_scrut_11 with | ((KorePattern.App (KoreApp.App "inj" (lo :: [hi]) [(KorePattern.ElemVar _)])), (KorePattern.App (KoreApp.App f [] ((KorePattern.ElemVar v) :: [(KorePattern.ElemVar w)])))) => (do let __k_if_12 ← (if (v != w) then (pure (__kayo_fn_has coverers f)) else pure false); if __k_if_12 then (pure (Option.some (lo, hi))) else (pure Option.none)) | ((KorePattern.App (KoreApp.App f [] ((KorePattern.ElemVar v) :: [(KorePattern.ElemVar w)]))), (KorePattern.App (KoreApp.App "inj" (lo :: [hi]) [(KorePattern.ElemVar _)]))) => (do let __k_if_13 ← (if (v != w) then (pure (__kayo_fn_has coverers f)) else pure false); if __k_if_13 then (pure (Option.some (lo, hi))) else (pure Option.none)) | _ => (pure Option.none))) | _ => (pure Option.none)))))))) : Id (List (KoreSort × KoreSort)))
@[expose] section
inductive kayo_empty_start_castIn where
  | call_empty_start_cast (th : Theory) (pairs : (List (KoreSort × KoreSort))) (p : KorePattern)
inductive kayo_empty_start_castOut where
  | ret_empty_start_cast : Bool → kayo_empty_start_castOut
abbrev __kayo_req_empty_start_cast {ε : Type} (th : Theory) (pairs : (List (KoreSort × KoreSort))) (p : KorePattern) : KayoBody kayo_empty_start_castIn kayo_empty_start_castOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_empty_start_cast th pairs p)) fun
    | .ret_empty_start_cast v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_empty_start_cast (th : Theory) (pairs : (List (KoreSort × KoreSort))) (p : KorePattern) : KayoBody kayo_empty_start_castIn kayo_empty_start_castOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f fs xs)) => (do let __k_sc_7 ← (if (f == "inj") then (match fs with | (a :: [c]) => (do let __k_fl_0 ← (pure pairs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_3).1; let __k_p2_6 := (__k_lv_3).2; (let lo := __k_p1_5; (let hi := __k_p2_6; (if acc then pure true else (if (lo == a) then (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_sorts_below th c)); pure (__kayo_fn_has_kore_sort __k_arg_4 hi)) else pure false)))))))) __k_fi_1) | _ => (pure false)) else pure false); if __k_sc_7 then pure true else (do let __k_fl_8 ← (pure xs); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_empty_start_cast th pairs x)))) __k_fi_9)) | _ => (pure false))
def kayo_empty_start_cast_body : kayo_empty_start_castIn → KayoBody kayo_empty_start_castIn kayo_empty_start_castOut Empty kayo_empty_start_castOut
  | .call_empty_start_cast th pairs p => do let v ← __kayo_body_empty_start_cast th pairs p; pure (.ret_empty_start_cast v)
def kayo_empty_start_cast_step (r : kayo_empty_start_castIn → Outcome kayo_empty_start_castOut) (s : kayo_empty_start_castIn) := (kayo_empty_start_cast_body s).run r
theorem kayo_empty_start_cast_fuel_mono : FuelMono (runFuel kayo_empty_start_cast_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_empty_start_cast_body)
def __kayo_fn_empty_start_cast_fuel (fuel : Nat) (th : Theory) (pairs : (List (KoreSort × KoreSort))) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_empty_start_cast_step fuel (.call_empty_start_cast th pairs p) with
  | .ret_empty_start_cast v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_empty_start_cast := @__kayo_fn_empty_start_cast_fuel
def __kayo_fn_empty_start_cast (th : Theory) (pairs : (List (KoreSort × KoreSort))) (p : KorePattern) : Outcome Bool := __kayo_fn_empty_start_cast_fuel defaultFuel th pairs p
end
def __kayo_fn_sort_attrs_of (ss : (List KoreSentence)) (r : KoreSort) : (List KoreApp) :=
  Id.run ((match r with | (KoreSort.App n []) => (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KoreApp)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SortDecl m _ attrs) => (if (m == n) then (pure attrs) else (pure acc)) | (KoreSentence.HookedSortDecl m _ attrs) => (if (m == n) then (pure attrs) else (pure acc)) | _ => (pure acc))) __k_fi_1) | _ => (pure ([] : List KoreApp))) : Id (List KoreApp))
def __kayo_fn_array_ctor_clash (ss : (List KoreSentence)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head _ []) (l :: (n :: [(KoreSort.App "SortKItem" [])])) (KoreSort.App "SortArray" []) attrs) => (do let __k_sc_2 ← (if (__kayo_fn_has_attr attrs "constructor") then (pure (__kayo_fn_has_attr (__kayo_fn_sort_attrs_of ss l) "hook")) else pure false); if __k_sc_2 then (pure (__kayo_fn_has_attr (__kayo_fn_sort_attrs_of ss n) "hook")) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_injective_fn_clash (th : Theory) (ss : (List KoreSentence)) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (do let __k_sc_2 ← (if (__kayo_fn_has_attr attrs "function") then (pure (__kayo_fn_has_attr attrs "injective")) else pure false); if __k_sc_2 then (do let __k_sc_3 ← (if (__kayo_fn_has_attr attrs "unit") then pure true else (if (__kayo_fn_bare attrs "comm") then (pure ((th).apart != (KayoSet.empty : KayoSet String))) else pure false)); if __k_sc_3 then pure true else (do let __k_fl_4 ← (pure ss); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b x => (if b then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App g _ _)) (KorePattern.Bottom _)) _) => (pure (g == f)) | _ => (pure false)))) __k_fi_5)) else pure false) | (KoreSentence.HookedSymbolDecl _ _ _ attrs) => (do let __k_sc_6 ← (if (__kayo_fn_has_attr attrs "function") then (pure (__kayo_fn_has_attr attrs "injective")) else pure false); if __k_sc_6 then (do let __k_cmp_7 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); pure (__k_cmp_7 == (Option.some "LIST.make"))) else pure false) | _ => (pure false)))) __k_fi_1)
def __kayo_fn_io_exhaustive_clash (ss : (List KoreSentence)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head _ []) _ (KoreSort.App n _) attrs) => (if (__kayo_fn_has_attr attrs "constructor") then (if (n == "SortIOInt") then pure true else (pure (n == "SortIOString"))) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_law_ctor_clash (th : Theory) (ss : (List KoreSentence)) : Bool :=
  Id.run ((if ((th).unit_ctors != ([] : List String)) then pure true else (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f ps) (a :: [b]) r attrs) => (do let __k_sc_2 ← (if (__kayo_fn_bare attrs "constructor") then (pure (!(KayoSet.contains ((th).ovl).members f))) else pure false); if __k_sc_2 then (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (if (ps == ([] : List String)) then (pure (a != b)) else pure false); if __k_sc_3 then (pure (a != r)) else pure false); if __k_sc_4 then (pure (b != r)) else pure false); if __k_sc_5 then (pure (__kayo_fn_has_attr attrs "unit")) else pure false); if __k_sc_6 then pure true else (do let __k_sc_8 ← (do let __k_sc_7 ← (if (ps != ([] : List String)) then (pure (__kayo_fn_bare attrs "comm")) else pure false); if __k_sc_7 then (pure (a == b)) else pure false); if __k_sc_8 then (pure (a == r)) else pure false)) else pure false) | _ => (pure false)))) __k_fi_1)) : Id Bool)
def __kayo_fn_overload_covered_clash (th : Theory) : Bool :=
  Id.run ((pure (((th).ovl).links != (KayoSet.empty : KayoSet String))) : Id Bool)
def __kayo_fn_powmod_one_value_clash (th : Theory) (ss : (List KoreSentence)) : Outcome (Option (List String)) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc s => (match acc with | (Option.some _) => (pure acc) | Option.none => (match s with | (KoreSentence.Axiom _ (KorePattern.Exists _ (KoreElemVar.ElemVar x _) (KorePattern.Equals _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar y _)) (KorePattern.App (KoreApp.App f [] ps)))) attrs) => (do let __k_if_8 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (if (x == y) then (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_2)) else pure false); if __k_sc_3 then (pure ((KayoMap.get (th).hooks f) == (Option.some "INT.powmod"))) else pure false); if __k_sc_4 then (pure ((UInt64.ofNat (ps).length) == (3 : UInt64))) else pure false); if __k_sc_5 then (do let __k_fl_6 ← (pure ps); let __k_fi_7 ← (pure true); __k_fl_6.foldlM (fun ok p => (if ok then (match p with | (KorePattern.ElemVar _) => (pure true) | _ => (pure false)) else pure false)) __k_fi_7) else pure false); if __k_if_8 then (do let __k_lv_12 ← (do let __k_fl_9 ← (pure ss); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun b d => (if b then pure true else (match d with | (KoreSentence.HookedSymbolDecl (KoreHead.Head g _) _ _ dattrs) => (do let __k_sc_11 ← (if (g == f) then (pure (__kayo_fn_bare dattrs "function")) else pure false); if __k_sc_11 then (pure (__kayo_fn_bare dattrs "total")) else pure false) | _ => (pure false)))) __k_fi_10); (let is_tf := __k_lv_12; (do let __k_arg_13 ← (if is_tf then (pure ["kk:t465-total-with-function", T836]) else (pure [T836])); pure (Option.some __k_arg_13)))) else (pure Option.none)) | _ => (pure Option.none)))) __k_fi_1) : KayoBody Unit Unit Empty (Option (List String))).run (fun _ => .timeout)
def __kayo_fn_token_only_clash (ss : (List KoreSentence)) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head f _) _ r attrs) => (let rattrs := (__kayo_fn_sort_attrs_of ss r); (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); pure (__k_cmp_3 == (Option.some "STRING.string2token"))); if __k_sc_4 then (pure (__kayo_fn_has_attr rattrs "hasDomainValues")) else pure false); if __k_sc_5 then (pure (!(__kayo_fn_has_attr rattrs "hook"))) else pure false); if __k_sc_6 then (do let __k_fl_7 ← (pure ss); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun b x => (if b then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Not _ (KorePattern.And _ ((KorePattern.App (KoreApp.App g _ [(KorePattern.ElemVar _)])) :: [(KorePattern.App _)]))) _) => (pure (g == f)) | _ => (pure false)))) __k_fi_8) else pure false)) | _ => (pure false)))) __k_fi_1)
def __kayo_fn_reading_clash (th : Theory) (ss : (List KoreSentence)) : Outcome (Option KoreEnd) :=
  ((do let __k_if_0 ← (if ((__kayo_fn_reading th "array-value-identity") == (Option.some "maps")) then (pure (__kayo_fn_array_ctor_clash ss)) else pure false); if __k_if_0 then (pure (Option.some (KoreEnd.NoModel ["kk:t764-array-sort"]))) else (do let __k_if_1 ← (if ((__kayo_fn_reading th "injective-function-symbol-meaning") == (Option.some "injective-word")) then (KayoLift.kLift (__kayo_fn_injective_fn_clash th ss)) else pure false); if __k_if_1 then (pure (Option.some (KoreEnd.NoModel ["kk:t801-injective-function-symbol"]))) else (do let __k_if_2 ← (if ((__kayo_fn_reading th "hookless-token-sort-inhabitants") == (Option.some "only-dvs")) then (KayoLift.kLift (__kayo_fn_token_only_clash ss)) else pure false); if __k_if_2 then (pure (Option.some (KoreEnd.NoModel ["kk:t766-token-sort-only-tokens"]))) else (do let __k_if_3 ← (if ((__kayo_fn_reading th "io-result-sort-membership") == (Option.some "exhaustive")) then (pure (__kayo_fn_io_exhaustive_clash ss)) else pure false); if __k_if_3 then (pure (Option.some (KoreEnd.NoModel ["kk:t770-io-result-error-sorts"]))) else (do let __k_if_4 ← (if ((__kayo_fn_reading th "overload-covered-arguments") == (Option.some "distinct")) then (pure (__kayo_fn_overload_covered_clash th)) else pure false); if __k_if_4 then (pure (Option.some (KoreEnd.NoModel ["kk:t197-overload-ctor"]))) else (do let __k_if_5 ← (if (__kayo_fn_law_ctor_clash th ss) then (pure ((__kayo_fn_reading th "constructor-attribute-meaning") == (Option.some "no-confusion"))) else pure false); if __k_if_5 then (pure (Option.some (KoreEnd.NoModel ["kk:t396-ctor-attribute-alone"]))) else (do let __k_if_9 ← (do let __k_sc_6 ← (if ((th).unit_ctors != ([] : List String)) then (pure ((__kayo_fn_reading th "injective-attribute-meaning") == (Option.some "injectivity-axiom"))) else pure false); if __k_sc_6 then (do let __k_fl_7 ← (pure (th).unit_ctors); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun acc n => (if acc then pure true else (pure (__kayo_fn_has (th).inj_marks n)))) __k_fi_8) else pure false); if __k_if_9 then (pure (Option.some (KoreEnd.NoModel ["kk:t493-injective-attribute-alone"]))) else (do let __k_if_12 ← (do let __k_sc_11 ← (do let __k_sc_10 ← (if ((__kayo_fn_reading th "injective-attribute-meaning") == (Option.some "injectivity-axiom")) then (pure ((th).inj_marks != ([] : List String))) else pure false); if __k_sc_10 then (pure (th).equated_on) else pure false); if __k_sc_11 then (KayoBody.lift (__kayo_fn_void_facts th)) else pure false); if __k_if_12 then (pure (Option.some (KoreEnd.NoModel ["kk:t493-injective-attribute-alone"]))) else (do let __k_scrut_13 ← (KayoBody.lift (__kayo_fn_powmod_one_value_clash th ss)); (match __k_scrut_13 with | (Option.some ids) => (pure (Option.some (KoreEnd.NoModel ids))) | Option.none => (pure Option.none))))))))))) : KayoBody Unit Unit Empty (Option KoreEnd)).run (fun _ => .timeout)
def __kayo_fn_union_routes (th : Theory) (ss : (List KoreSentence)) (start : KorePattern) (ids : (List String)) : Outcome (List String) :=
  ((do let __k_if_0 ← (if (ids == [T842]) then (pure (!(KayoMap.contains (th).readings BRIEF))) else pure false); if __k_if_0 then (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_ground_clash th (__kayo_fn_unbounded ss) start)); pure (ids ++ __k_b_1)) else (pure ids)) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_before_search (th : Theory) (ss : (List KoreSentence)) (start : KorePattern) : Outcome (Option KoreEnd) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_reading_clash th ss)); (match __k_scrut_0 with | (Option.some e) => (pure (Option.some e)) | Option.none => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_hook_clash th ss start)); (match __k_scrut_1 with | (Option.some e) => (pure (Option.some e)) | Option.none => (if ((th).unit_void != ([] : List String)) then (pure (Option.some (KoreEnd.NoModel (th).unit_void))) else (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_refute th ss start)); (match __k_scrut_2 with | (Option.some (KoreEnd.NoModel ids)) => (do let __k_arg_6 ← (do let __k_ca_5 ← (do let __k_arg_4 ← (do let __k_if_3 ← (if (th).unit_read then (pure (__kayo_fn_has ids T836)) else pure false); if __k_if_3 then (pure (["kk:t100-ctor-unit"] ++ ids)) else (pure ids)); KayoBody.lift (__kayo_fn_union_routes th ss start __k_arg_4)); pure (KoreEnd.NoModel __k_ca_5)); pure (Option.some __k_arg_6)) | Option.none => (do let __k_scrut_7 ← (KayoBody.lift (__kayo_fn_ground_clash th ss start)); (match __k_scrut_7 with | [] => (do let __k_lv_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_axiom_bodies ss)); pure (__kayo_fn_empty_cast_pairs ss __k_arg_8)); (let pairs := __k_lv_9; (do let __k_if_10 ← (if (pairs != ([] : List (KoreSort × KoreSort))) then (KayoBody.lift (__kayo_fn_empty_start_cast th pairs start)) else pure false); if __k_if_10 then (pure (Option.some (KoreEnd.Finals ([] : List KorePattern)))) else (pure Option.none)))) | ids => (pure (Option.some (KoreEnd.NoModel ids))))) | other => (pure other)))))))) : KayoBody Unit Unit Empty (Option KoreEnd)).run (fun _ => .timeout)
def __kayo_fn_rules_with_t409 (rules : (List Rule)) (n : Int) : (List Rule) :=
  Id.run ((do let __k_fl_0 ← (pure rules); kayoFilterMapGather (β := Rule) __k_fl_0 (fun __fold_el_1 => (let r := __fold_el_1; (do let __k_item_3 ← (match r with | (Rule.Rule (Prio.Unknown "kk:t409-priority-not-numeral") l cs x ps w) => (pure (Rule.Rule (Prio.Known n) l cs x ps w)) | _ => (pure r)); pure (Option.some __k_item_3))))) : Id (List Rule))
def __kayo_fn_settle_t03_classes (th : Theory) (start : KorePattern) (out : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_2 ← (match out with | (KoreEnd.Open ids) => (if (__kayo_fn_has ids "kk:t03-applied-rule-blocks") then (do let __k_fl_0 ← (pure ids); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc id => (if acc then (if (id == "kk:t03-applied-rule-blocks") then pure true else (pure (id == "kk:t409-priority-not-numeral"))) else pure false)) __k_fi_1) else pure false) | _ => (pure false)); (let t03_open := __k_lv_2; (do let __k_if_3 ← (if t03_open then (pure (!(KayoMap.contains (th).readings "rule-blocks-with-undefined-result"))) else pure false); if __k_if_3 then (let th_on := ({ th with readings := (KayoMap.insert (th).readings "rule-blocks-with-undefined-result" "applied-blocks") } : Theory); (let th_off := ({ th with readings := (KayoMap.insert (th).readings "rule-blocks-with-undefined-result" "undefined-rhs-does-not-block") } : Theory); (do let __k_lv_6 ← (KayoBody.lift (__kayo_fn_evaluate th_on start)); (let on := __k_lv_6; (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_evaluate th_off start)); (let off := __k_lv_7; (let __k_scrut_8 := (on, off); (match __k_scrut_8 with | ((KoreEnd.Finals a), (KoreEnd.Finals b)) => (if (a == b) then (pure (KoreEnd.Finals a)) else (pure out)) | _ => (pure out))))))))) else (pure out)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_settle_t409_classes (th : Theory) (start : KorePattern) (out : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_settle_t03_classes th start out)); (let base := __k_lv_0; (if (base == (KoreEnd.Open ["kk:t409-priority-not-numeral"])) then (do let __k_lv_3 ← (do let __k_sf_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (__kayo_fn_rules_with_t409 (th).rules __k_arg_1)); pure ({ th with rules := __k_sf_2 } : Theory)); (let th_low := __k_lv_3; (let th_mid := ({ th with rules := (__kayo_fn_rules_with_t409 (th).rules (50 : Int)) } : Theory); (do let __k_lv_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_evaluate th_low start)); KayoBody.lift (__kayo_fn_settle_t03_classes th_low start __k_arg_5)); (let low := __k_lv_6; (do let __k_lv_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_evaluate th_mid start)); KayoBody.lift (__kayo_fn_settle_t03_classes th_mid start __k_arg_7)); (let mid := __k_lv_8; (let __k_scrut_9 := (low, mid); (match __k_scrut_9 with | ((KoreEnd.Finals a), (KoreEnd.Finals b)) => (if (a == b) then (pure (KoreEnd.Finals a)) else (pure base)) | _ => (pure base)))))))))) else (pure base)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] def __kayo_fn_after_search (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_refine_end th start e)); KayoBody.lift (__kayo_fn_settle_t409_classes th start __k_arg_0)) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] section
inductive kayo_conditionedIn where
  | call_conditioned (p : KorePattern)
inductive kayo_conditionedOut where
  | ret_conditioned : Bool → kayo_conditionedOut
abbrev __kayo_req_conditioned {ε : Type} (p : KorePattern) : KayoBody kayo_conditionedIn kayo_conditionedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_conditioned p)) fun
    | .ret_conditioned v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_conditioned (p : KorePattern) : KayoBody kayo_conditionedIn kayo_conditionedOut Empty Bool :=
  (match p with | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KorePattern.Not _ _) => (pure true) | (KorePattern.Ceil _ _ _) => (pure true) | _ => ((__kayo_req_conditioned x))))) __k_fi_1) | _ => (pure false))
def kayo_conditioned_body : kayo_conditionedIn → KayoBody kayo_conditionedIn kayo_conditionedOut Empty kayo_conditionedOut
  | .call_conditioned p => do let v ← __kayo_body_conditioned p; pure (.ret_conditioned v)
def kayo_conditioned_step (r : kayo_conditionedIn → Outcome kayo_conditionedOut) (s : kayo_conditionedIn) := (kayo_conditioned_body s).run r
theorem kayo_conditioned_fuel_mono : FuelMono (runFuel kayo_conditioned_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_conditioned_body)
def __kayo_fn_conditioned_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_conditioned_step fuel (.call_conditioned p) with
  | .ret_conditioned v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_conditioned := @__kayo_fn_conditioned_fuel
def __kayo_fn_conditioned (p : KorePattern) : Outcome Bool := __kayo_fn_conditioned_fuel defaultFuel p
end
def __kayo_fn_covering_values (ss : (List KoreSentence)) (bodies : (List KorePattern)) : Bool :=
  Id.run ((if ((__kayo_fn_empty_cast_pairs ss bodies) == ([] : List (KoreSort × KoreSort))) then (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head m []) (_ :: [_]) _ attrs) => (do let __k_sc_3 ← (do let __k_sc_2 ← (if (__kayo_fn_bare attrs "function") then (pure (__kayo_fn_bare attrs "total")) else pure false); if __k_sc_2 then (pure (__kayo_fn_bare attrs "idem")) else pure false); if __k_sc_3 then (do let __k_fl_4 ← (pure bodies); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun hit b => (if hit then pure true else (match b with | (KorePattern.Not _ (KorePattern.And _ xs)) => (do let __k_fl_6 ← (pure xs); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun on x => (if on then pure true else (match x with | (KorePattern.App (KoreApp.App f _ ((KorePattern.ElemVar v) :: [(KorePattern.ElemVar w)]))) => (if (f == m) then (pure (v != w)) else pure false) | _ => (pure false)))) __k_fi_7) | _ => (pure false)))) __k_fi_5) else pure false) | _ => (pure false)))) __k_fi_1) else pure false) : Id Bool)
@[expose] section
inductive kayo_argument_sortsIn where
  | call_argument_sorts (p : KorePattern)
inductive kayo_argument_sortsOut where
  | ret_argument_sorts : (List KoreSort) → kayo_argument_sortsOut
abbrev __kayo_req_argument_sorts {ε : Type} (p : KorePattern) : KayoBody kayo_argument_sortsIn kayo_argument_sortsOut ε (List KoreSort) :=
  KayoBody.bind (KayoBody.request (.call_argument_sorts p)) fun
    | .ret_argument_sorts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_argument_sorts (p : KorePattern) : KayoBody kayo_argument_sortsIn kayo_argument_sortsOut Empty (List KoreSort) :=
  (match p with | (KorePattern.Exists _ (KoreElemVar.ElemVar _ s) x) => (do let __k_b_0 ← ((__kayo_req_argument_sorts x)); pure ([s] ++ __k_b_0)) | _ => (pure ([] : List KoreSort)))
def kayo_argument_sorts_body : kayo_argument_sortsIn → KayoBody kayo_argument_sortsIn kayo_argument_sortsOut Empty kayo_argument_sortsOut
  | .call_argument_sorts p => do let v ← __kayo_body_argument_sorts p; pure (.ret_argument_sorts v)
def kayo_argument_sorts_step (r : kayo_argument_sortsIn → Outcome kayo_argument_sortsOut) (s : kayo_argument_sortsIn) := (kayo_argument_sorts_body s).run r
theorem kayo_argument_sorts_fuel_mono : FuelMono (runFuel kayo_argument_sorts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_argument_sorts_body)
def __kayo_fn_argument_sorts_fuel (fuel : Nat) (p : KorePattern) : Outcome (List KoreSort) := do
  match ← runFuel kayo_argument_sorts_step fuel (.call_argument_sorts p) with
  | .ret_argument_sorts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_argument_sorts := @__kayo_fn_argument_sorts_fuel
def __kayo_fn_argument_sorts (p : KorePattern) : Outcome (List KoreSort) := __kayo_fn_argument_sorts_fuel defaultFuel p
end
def __kayo_fn_covers_of (bodies : (List KorePattern)) : Outcome (List (KoreSort × (List (List KoreSort)))) :=
  ((do let __k_fl_0 ← (pure bodies); kayoFilterMapGather (β := (KoreSort × (List (List KoreSort)))) __k_fl_0 (fun __fold_el_1 => (let b := __fold_el_1; (match b with | (KorePattern.Or s xs) => (do let __k_if_5 ← (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else (pure (x == (KorePattern.Bottom s))))) __k_fi_4); if __k_if_5 then (do let __k_arg_14 ← (do let __k_t2_13 ← (do let __k_fl_6 ← (do let __k_fl_8 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_8 (fun __fold_el_3 => (let x := __fold_el_3; (pure (if (x != (KorePattern.Bottom s)) then Option.some __fold_el_3 else Option.none))))); kayoFilterMapGather (β := (List KoreSort)) __k_fl_6 (fun __fold_el_5 => (let x := __fold_el_5; (do let __k_item_12 ← (KayoBody.lift (__kayo_fn_argument_sorts x)); pure (Option.some __k_item_12))))); pure (s, __k_t2_13)); pure (Option.some __k_arg_14)) else (pure Option.none)) | _ => (pure Option.none))))) : KayoBody Unit Unit Empty (List (KoreSort × (List (List KoreSort))))).run (fun _ => .timeout)
@[expose] section
inductive kayo_groundlessIn where
  | call_groundless (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort))
inductive kayo_groundlessOut where
  | ret_groundless : (List KoreSort) → kayo_groundlessOut
abbrev __kayo_req_groundless {ε : Type} (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort)) : KayoBody kayo_groundlessIn kayo_groundlessOut ε (List KoreSort) :=
  KayoBody.bind (KayoBody.request (.call_groundless covers waiting)) fun
    | .ret_groundless v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_groundless (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort)) : KayoBody kayo_groundlessIn kayo_groundlessOut Empty (List KoreSort) :=
  (do let __k_lv_15 ← (do let __k_fl_0 ← (pure waiting); kayoFilterMapGather (β := KoreSort) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (do let __k_keep_14 ← (do let __k_fl_3 ← (pure covers); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_12 := (__k_lv_6).1; let __k_p2_13 := (__k_lv_6).2; (let t := __k_p1_12; (let gens := __k_p2_13; (if acc then pure true else (if (t == s) then (do let __k_nb_11 ← (do let __k_fl_7 ← (pure gens); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun hit args => (if hit then pure true else (do let __k_fl_9 ← (pure args); let __k_fi_10 ← (pure true); __k_fl_9.foldlM (fun ok a => (if ok then (pure (!(__kayo_fn_has_kore_sort waiting a))) else pure false)) __k_fi_10))) __k_fi_8); pure (!__k_nb_11)) else pure false)))))))) __k_fi_4); pure (if __k_keep_14 then Option.some __fold_el_1 else Option.none))))); (let stuck := __k_lv_15; (if ((UInt64.ofNat (stuck).length) == (UInt64.ofNat (waiting).length)) then (pure stuck) else ((__kayo_req_groundless covers stuck)))))
def kayo_groundless_body : kayo_groundlessIn → KayoBody kayo_groundlessIn kayo_groundlessOut Empty kayo_groundlessOut
  | .call_groundless covers waiting => do let v ← __kayo_body_groundless covers waiting; pure (.ret_groundless v)
def kayo_groundless_step (r : kayo_groundlessIn → Outcome kayo_groundlessOut) (s : kayo_groundlessIn) := (kayo_groundless_body s).run r
theorem kayo_groundless_fuel_mono : FuelMono (runFuel kayo_groundless_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_groundless_body)
def __kayo_fn_groundless_fuel (fuel : Nat) (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort)) : Outcome (List KoreSort) := do
  match ← runFuel kayo_groundless_step fuel (.call_groundless covers waiting) with
  | .ret_groundless v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_groundless := @__kayo_fn_groundless_fuel
def __kayo_fn_groundless (covers : (List (KoreSort × (List (List KoreSort))))) (waiting : (List KoreSort)) : Outcome (List KoreSort) := __kayo_fn_groundless_fuel defaultFuel covers waiting
end
@[expose] section
inductive kayo_has_call_toIn where
  | call_has_call_to (p : KorePattern) (f : String)
inductive kayo_has_call_toOut where
  | ret_has_call_to : Bool → kayo_has_call_toOut
abbrev __kayo_req_has_call_to {ε : Type} (p : KorePattern) (f : String) : KayoBody kayo_has_call_toIn kayo_has_call_toOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_has_call_to p f)) fun
    | .ret_has_call_to v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_has_call_to (p : KorePattern) (f : String) : KayoBody kayo_has_call_toIn kayo_has_call_toOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App g _ _)) => (if (f == g) then pure true else (do let __k_fl_0 ← (pure (__kayo_fn_direct_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_has_call_to x f)))) __k_fi_1)) | _ => (do let __k_fl_2 ← (pure (__kayo_fn_direct_children p)); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_has_call_to x f)))) __k_fi_3))
def kayo_has_call_to_body : kayo_has_call_toIn → KayoBody kayo_has_call_toIn kayo_has_call_toOut Empty kayo_has_call_toOut
  | .call_has_call_to p f => do let v ← __kayo_body_has_call_to p f; pure (.ret_has_call_to v)
def kayo_has_call_to_step (r : kayo_has_call_toIn → Outcome kayo_has_call_toOut) (s : kayo_has_call_toIn) := (kayo_has_call_to_body s).run r
theorem kayo_has_call_to_fuel_mono : FuelMono (runFuel kayo_has_call_to_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_has_call_to_body)
def __kayo_fn_has_call_to_fuel (fuel : Nat) (p : KorePattern) (f : String) : Outcome Bool := do
  match ← runFuel kayo_has_call_to_step fuel (.call_has_call_to p f) with
  | .ret_has_call_to v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_has_call_to := @__kayo_fn_has_call_to_fuel
def __kayo_fn_has_call_to (p : KorePattern) (f : String) : Outcome Bool := __kayo_fn_has_call_to_fuel defaultFuel p f
end
def __kayo_fn_hook_valued (ss : (List KoreSentence)) (bodies : (List KorePattern)) : Outcome (List String) :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_scrut_3 ← (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head f _) _ _ _) => (pure (Option.some f)) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); (let hooked := __k_lv_4; (do let __k_fl_5 ← (pure ss); let __k_fi_6 ← (pure ([] : List String)); __k_fl_5.foldlM (fun __fold_acc_3 __fold_el_4 => (let s := __fold_el_4; (do let __k_scrut_11 ← (match s with | (KoreSentence.SymbolDecl (KoreHead.Head g _) _ _ attrs) => (do let __k_if_10 ← (if (__kayo_fn_bare attrs "function") then (do let __k_fl_8 ← (pure bodies); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun acc b => (if acc then pure true else (match b with | (KorePattern.Implies _ _ (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App h _ _)) r)) => (if (__kayo_fn_has hooked h) then (KayoBody.lift (__kayo_fn_has_call_to r g)) else pure false) | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App h _ _)) r) => (if (__kayo_fn_has hooked h) then (KayoBody.lift (__kayo_fn_has_call_to r g)) else pure false) | _ => (pure false)))) __k_fi_9) else pure false); if __k_if_10 then (pure (Option.some g)) else (pure Option.none)) | _ => (pure Option.none)); (match __k_scrut_11 with | (Option.some __fm_val_5) => (pure (__fold_acc_3 ++ [__fm_val_5])) | Option.none => (pure __fold_acc_3))))) __k_fi_6))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_one_member_sort (bodies : (List KorePattern)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure bodies); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc b => (if acc then pure true else (match b with | (KorePattern.Equals _ _ (KorePattern.ElemVar v) (KorePattern.ElemVar w)) => (pure (v != w)) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_unread_generator (ss : (List KoreSentence)) (bodies : (List KorePattern)) : Outcome Bool :=
  ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head _ [r]) [] (KoreSort.Var q) attrs) => (if (r == q) then (pure (__kayo_fn_bare attrs "constructor")) else pure false) | _ => (pure false)))) __k_fi_1); (let ofany := __k_lv_2; (do let __k_lv_5 ← (do let __k_fl_3 ← (pure ss); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head _ []) (_ :: [_]) _ attrs) => (if (__kayo_fn_bare attrs "constructor") then (pure (__kayo_fn_has_attr attrs "unit")) else pure false) | _ => (pure false)))) __k_fi_4); (let unital := __k_lv_5; (do let __k_lv_6 ← (KayoBody.lift (__kayo_fn_covers_of bodies)); (let covers := __k_lv_6; (do let __k_sc_7 ← (if ofany then (pure unital) else pure false); if __k_sc_7 then pure true else (do let __k_fl_8 ← (pure ss); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.HookedSymbolDecl _ _ r attrs) => (do let __k_sc_12 ← (do let __k_fl_10 ← (pure attrs); let __k_fi_11 ← (pure false); __k_fl_10.foldlM (fun hit x => (if hit then pure true else (match x with | (KoreApp.App "hook" _ [(KorePattern.StrLit k)]) => (if (k == "JSON.string2json") then pure true else (pure (k == "\"JSON.string2json\""))) | _ => (pure false)))) __k_fi_11); if __k_sc_12 then (do let __k_fl_13 ← (pure covers); let __k_fi_14 ← (pure false); __k_fl_13.foldlM (fun __fold_acc __fold_elem => (let hit := __fold_acc; (do let __k_lv_16 ← (pure __fold_elem); (let __k_p1_19 := (__k_lv_16).1; let __k_p2_20 := (__k_lv_16).2; (let t := __k_p1_19; (let gens := __k_p2_20; (if hit then pure true else (if (t == r) then (do let __k_fl_17 ← (pure gens); let __k_fi_18 ← (pure true); __k_fl_17.foldlM (fun all g => (if all then (pure (g == ([] : List KoreSort))) else pure false)) __k_fi_18) else pure false)))))))) __k_fi_14) else pure false) | _ => (pure false)))) __k_fi_9)))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_told (ss : (List KoreSentence)) (e : KoreEnd) : Outcome KoreEnd :=
  ((match e with | (KoreEnd.Finals ps) => (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_axiom_bodies ss)); (let bodies := __k_lv_0; (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_unread_generator ss bodies)); if __k_if_1 then (pure (KoreEnd.Unsupported "nojunk-bears")) else (do let __k_if_4 ← (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_conditioned p)))) __k_fi_3); if __k_if_4 then (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_covers_of bodies)); (let covers := __k_lv_5; (do let __k_if_13 ← (do let __k_cmp_12 ← (do let __k_arg_11 ← (do let __k_fl_6 ← (pure covers); kayoFilterMapGather (β := KoreSort) __k_fl_6 (fun __fold_el_1 => (do let __k_lv_8 ← (pure __fold_el_1); (let __k_p1_9 := (__k_lv_8).1; let __k_p2_10 := (__k_lv_8).2; (let s := __k_p1_9; (pure (Option.some s))))))); KayoBody.lift (__kayo_fn_groundless covers __k_arg_11)); pure (__k_cmp_12 != ([] : List KoreSort))); if __k_if_13 then (pure (KoreEnd.Unsupported "nojunk-bears")) else (pure e)))) else (if (__kayo_fn_covering_values ss bodies) then (pure (KoreEnd.Unsupported "carrier-covered")) else (do let __k_if_18 ← (do let __k_fl_14 ← (KayoBody.lift (__kayo_fn_hook_valued ss bodies)); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun acc g => (if acc then pure true else (do let __k_fl_16 ← (pure ps); let __k_fi_17 ← (pure false); __k_fl_16.foldlM (fun hit p => (if hit then pure true else (KayoBody.lift (__kayo_fn_has_call_to p g)))) __k_fi_17))) __k_fi_15); if __k_if_18 then (pure (KoreEnd.Unsupported "hook-eq")) else (pure e))))))) | (KoreEnd.Open ids) => (do let __k_lv_19 ← (KayoBody.lift (__kayo_fn_axiom_bodies ss)); (let bodies := __k_lv_19; (do let __k_if_20 ← (if (ids == ["kk:t409-priority-not-numeral"]) then (pure (__kayo_fn_one_member_sort bodies)) else pure false); if __k_if_20 then (pure (KoreEnd.Unsupported "priority-classes-undecided")) else (do let __k_if_22 ← (if (__kayo_fn_has ids "kk:t13-fn-no-equation") then (do let __k_cmp_21 ← (KayoBody.lift (__kayo_fn_hook_valued ss bodies)); pure (__k_cmp_21 != ([] : List String))) else pure false); if __k_if_22 then (pure (KoreEnd.Unsupported "hook-eq")) else (pure e))))) | _ => (pure e)) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] section
inductive kayo_holds_ruleIn where
  | call_holds_rule (p : KorePattern)
inductive kayo_holds_ruleOut where
  | ret_holds_rule : Bool → kayo_holds_ruleOut
abbrev __kayo_req_holds_rule {ε : Type} (p : KorePattern) : KayoBody kayo_holds_ruleIn kayo_holds_ruleOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_holds_rule p)) fun
    | .ret_holds_rule v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_holds_rule (p : KorePattern) : KayoBody kayo_holds_ruleIn kayo_holds_ruleOut Empty Bool :=
  (match p with | (KorePattern.Rewrites _ _ _) => (pure true) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_direct_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_holds_rule x)))) __k_fi_1))
def kayo_holds_rule_body : kayo_holds_ruleIn → KayoBody kayo_holds_ruleIn kayo_holds_ruleOut Empty kayo_holds_ruleOut
  | .call_holds_rule p => do let v ← __kayo_body_holds_rule p; pure (.ret_holds_rule v)
def kayo_holds_rule_step (r : kayo_holds_ruleIn → Outcome kayo_holds_ruleOut) (s : kayo_holds_ruleIn) := (kayo_holds_rule_body s).run r
theorem kayo_holds_rule_fuel_mono : FuelMono (runFuel kayo_holds_rule_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_holds_rule_body)
def __kayo_fn_holds_rule_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_holds_rule_step fuel (.call_holds_rule p) with
  | .ret_holds_rule v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_rule := @__kayo_fn_holds_rule_fuel
def __kayo_fn_holds_rule (p : KorePattern) : Outcome Bool := __kayo_fn_holds_rule_fuel defaultFuel p
end
@[expose] section
inductive kayo_off_rule_partIn where
  | call_off_rule_part (p : KorePattern)
inductive kayo_off_rule_partOut where
  | ret_off_rule_part : Bool → kayo_off_rule_partOut
abbrev __kayo_req_off_rule_part {ε : Type} (p : KorePattern) : KayoBody kayo_off_rule_partIn kayo_off_rule_partOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_off_rule_part p)) fun
    | .ret_off_rule_part v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_off_rule_part (p : KorePattern) : KayoBody kayo_off_rule_partIn kayo_off_rule_partOut Empty Bool :=
  (match p with | (KorePattern.Or _ _) => (pure true) | (KorePattern.Implies _ (KorePattern.Top _) _) => (pure true) | (KorePattern.And _ xs) => (do let __k_sc_2 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KorePattern.Not _ (KorePattern.Bottom _)) => (pure true) | _ => (pure false)))) __k_fi_1); if __k_sc_2 then pure true else (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_off_rule_part x)))) __k_fi_4)) | _ => (do let __k_fl_5 ← (pure (__kayo_fn_direct_children p)); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_off_rule_part x)))) __k_fi_6))
def kayo_off_rule_part_body : kayo_off_rule_partIn → KayoBody kayo_off_rule_partIn kayo_off_rule_partOut Empty kayo_off_rule_partOut
  | .call_off_rule_part p => do let v ← __kayo_body_off_rule_part p; pure (.ret_off_rule_part v)
def kayo_off_rule_part_step (r : kayo_off_rule_partIn → Outcome kayo_off_rule_partOut) (s : kayo_off_rule_partIn) := (kayo_off_rule_part_body s).run r
theorem kayo_off_rule_part_fuel_mono : FuelMono (runFuel kayo_off_rule_part_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_off_rule_part_body)
def __kayo_fn_off_rule_part_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_off_rule_part_step fuel (.call_off_rule_part p) with
  | .ret_off_rule_part v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_off_rule_part := @__kayo_fn_off_rule_part_fuel
def __kayo_fn_off_rule_part (p : KorePattern) : Outcome Bool := __kayo_fn_off_rule_part_fuel defaultFuel p
end
@[expose] def __kayo_fn_off_form (body : KorePattern) : Outcome Bool :=
  ((match body with | (KorePattern.Rewrites _ _ _) => (KayoBody.lift (__kayo_fn_off_rule_part body)) | _ => (KayoBody.lift (__kayo_fn_holds_rule body))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_priority_marked (attrs : (List KoreApp)) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_0)); if __k_sc_1 then (if (__kayo_fn_bare attrs "owise") then pure true else (pure (__kayo_fn_has_attr attrs "priority"))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_priority_off_form (mods : (List KoreModule)) (root : String) : Outcome Bool :=
  ((do let __k_fl_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences mods root)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_priority_marked attrs)); if __k_sc_2 then (KayoBody.lift (__kayo_fn_off_form body)) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)

end KayoSpec
