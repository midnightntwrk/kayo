module
public import Spec.SignatureCmp
public import Spec.SignatureCanon
public import Spec.Types
public import Spec.Ast

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_lit_body (raw : String) : KayoRes String :=
  (let n := (UInt64.ofNat (raw).utf8ByteSize); (if (decide (n < (2 : UInt64))) then (pure "") else (do let __k_b_1 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); pure (kayoStrSlice raw (1 : UInt64) __k_b_1))))
@[expose] section
inductive kayo_lookup_sortIn where
  | call_lookup_sort (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort)
inductive kayo_lookup_sortOut where
  | ret_lookup_sort : KoreSort → kayo_lookup_sortOut
abbrev __kayo_req_lookup_sort {ε : Type} (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) : KayoBody kayo_lookup_sortIn kayo_lookup_sortOut ε KoreSort :=
  KayoBody.bind (KayoBody.request (.call_lookup_sort ps xs n fallback)) fun
    | .ret_lookup_sort v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lookup_sort (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) : KayoBody kayo_lookup_sortIn kayo_lookup_sortOut Empty KoreSort :=
  (match ps with | [] => (pure fallback) | (p :: prest) => (match xs with | [] => (pure fallback) | (x :: xrest) => (if (p == n) then (pure x) else ((__kayo_req_lookup_sort prest xrest n fallback)))))
def kayo_lookup_sort_body : kayo_lookup_sortIn → KayoBody kayo_lookup_sortIn kayo_lookup_sortOut Empty kayo_lookup_sortOut
  | .call_lookup_sort ps xs n fallback => do let v ← __kayo_body_lookup_sort ps xs n fallback; pure (.ret_lookup_sort v)
def kayo_lookup_sort_step (r : kayo_lookup_sortIn → Outcome kayo_lookup_sortOut) (s : kayo_lookup_sortIn) := (kayo_lookup_sort_body s).run r
theorem kayo_lookup_sort_fuel_mono : FuelMono (runFuel kayo_lookup_sort_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lookup_sort_body)
def __kayo_fn_lookup_sort_fuel (fuel : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) : Outcome KoreSort := do
  match ← runFuel kayo_lookup_sort_step fuel (.call_lookup_sort ps xs n fallback) with
  | .ret_lookup_sort v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lookup_sort := @__kayo_fn_lookup_sort_fuel
def __kayo_fn_lookup_sort (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) : Outcome KoreSort := __kayo_fn_lookup_sort_fuel defaultFuel ps xs n fallback
end
@[expose] section
inductive kayo_subst_sortIn where
  | call_subst_sort (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort)
inductive kayo_subst_sortOut where
  | ret_subst_sort : KoreSort → kayo_subst_sortOut
abbrev __kayo_req_subst_sort {ε : Type} (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) : KayoBody kayo_subst_sortIn kayo_subst_sortOut ε KoreSort :=
  KayoBody.bind (KayoBody.request (.call_subst_sort ps xs s)) fun
    | .ret_subst_sort v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_subst_sort (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) : KayoBody kayo_subst_sortIn kayo_subst_sortOut Empty KoreSort :=
  (match s with | (KoreSort.Var n) => (KayoBody.lift (__kayo_fn_lookup_sort ps xs n s)) | (KoreSort.App n ss) => (do let __k_ca_4 ← (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := KoreSort) __k_fl_0 (fun __fold_el_1 => (let t := __fold_el_1; (do let __k_item_3 ← ((__kayo_req_subst_sort ps xs t)); pure (Option.some __k_item_3))))); pure (KoreSort.App n __k_ca_4)))
def kayo_subst_sort_body : kayo_subst_sortIn → KayoBody kayo_subst_sortIn kayo_subst_sortOut Empty kayo_subst_sortOut
  | .call_subst_sort ps xs s => do let v ← __kayo_body_subst_sort ps xs s; pure (.ret_subst_sort v)
def kayo_subst_sort_step (r : kayo_subst_sortIn → Outcome kayo_subst_sortOut) (s : kayo_subst_sortIn) := (kayo_subst_sort_body s).run r
theorem kayo_subst_sort_fuel_mono : FuelMono (runFuel kayo_subst_sort_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_subst_sort_body)
def __kayo_fn_subst_sort_fuel (fuel : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) : Outcome KoreSort := do
  match ← runFuel kayo_subst_sort_step fuel (.call_subst_sort ps xs s) with
  | .ret_subst_sort v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_subst_sort := @__kayo_fn_subst_sort_fuel
def __kayo_fn_subst_sort (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) : Outcome KoreSort := __kayo_fn_subst_sort_fuel defaultFuel ps xs s
end
@[expose] def __kayo_fn_bare (attrs : (List KoreApp)) (name : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc a => (if acc then pure true else (match a with | (KoreApp.App n [] []) => (pure (n == name)) | _ => (pure false)))) __k_fi_1) : Id Bool)
@[expose] def __kayo_fn_has_attr (attrs : (List KoreApp)) (key : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc a => (if acc then pure true else (match a with | (KoreApp.App n _ _) => (pure (n == key))))) __k_fi_1) : Id Bool)
@[expose] section
inductive kayo_all_digits_fromIn where
  | call_all_digits_from (s : String) (i : UInt64) (__prev : Option Int)
inductive kayo_all_digits_fromOut where
  | ret_all_digits_from : Bool → kayo_all_digits_fromOut
abbrev __kayo_req_all_digits_from {ε : Type} (s : String) (i : UInt64) (__prev : Option Int) : KayoBody kayo_all_digits_fromIn kayo_all_digits_fromOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_all_digits_from s i __prev)) fun
    | .ret_all_digits_from v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_all_digits_from (s : String) (i : UInt64) (__prev : Option Int) : KayoBody kayo_all_digits_fromIn kayo_all_digits_fromOut Empty Bool :=
  (do let __raw ← (KayoLift.kLift (KayoInt.kSub (UInt64.ofNat (s).utf8ByteSize) i)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (let __k_scrut_0 := (kayoStrByteAt s i); (match __k_scrut_0 with | Option.none => (pure true) | (Option.some b) => (do let __k_if_1 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_if_1 then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_all_digits_from s __k_arg_2 (Option.some __dec))) else (pure false))))))
def kayo_all_digits_from_body : kayo_all_digits_fromIn → KayoBody kayo_all_digits_fromIn kayo_all_digits_fromOut Empty kayo_all_digits_fromOut
  | .call_all_digits_from s i __prev => do let v ← __kayo_body_all_digits_from s i __prev; pure (.ret_all_digits_from v)
def kayo_all_digits_from_step (r : kayo_all_digits_fromIn → Outcome kayo_all_digits_fromOut) (s : kayo_all_digits_fromIn) := (kayo_all_digits_from_body s).run r
theorem kayo_all_digits_from_fuel_mono : FuelMono (runFuel kayo_all_digits_from_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_all_digits_from_body)
def __kayo_worker_all_digits_from (fuel : Nat) (s : String) (i : UInt64) (__prev : Option Int) : Outcome Bool := do
  match ← runFuel kayo_all_digits_from_step fuel (.call_all_digits_from s i __prev) with
  | .ret_all_digits_from v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_fn_all_digits_from_fuel (fuel : Nat) (s : String) (i : UInt64) : Outcome Bool := __kayo_worker_all_digits_from fuel s i Option.none
def __kayo_fn_all_digits_from (s : String) (i : UInt64) : Outcome Bool := __kayo_fn_all_digits_from_fuel defaultFuel s i
end
@[expose] def __kayo_fn_all_digits (s : String) : Outcome Bool :=
  ((KayoBody.lift (__kayo_fn_all_digits_from s (0 : UInt64))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_has (xs : (List String)) (x : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc y => (if acc then pure true else (pure (y == x)))) __k_fi_1) : Id Bool)
@[expose] def __kayo_fn_with_children (p : KorePattern) (kids : (List KorePattern)) : KorePattern :=
  (match (p, kids) with | ((KorePattern.App (KoreApp.App f ss _)), ps) => (KorePattern.App (KoreApp.App f ss ps)) | ((KorePattern.Not s _), [x]) => (KorePattern.Not s x) | ((KorePattern.And s _), xs) => (KorePattern.And s xs) | ((KorePattern.Or s _), xs) => (KorePattern.Or s xs) | ((KorePattern.Implies s _ _), (x :: [y])) => (KorePattern.Implies s x y) | ((KorePattern.Iff s _ _), (x :: [y])) => (KorePattern.Iff s x y) | ((KorePattern.Exists s v _), [x]) => (KorePattern.Exists s v x) | ((KorePattern.Forall s v _), [x]) => (KorePattern.Forall s v x) | ((KorePattern.Mu v _), [x]) => (KorePattern.Mu v x) | ((KorePattern.Nu v _), [x]) => (KorePattern.Nu v x) | ((KorePattern.Ceil a r _), [x]) => (KorePattern.Ceil a r x) | ((KorePattern.Floor a r _), [x]) => (KorePattern.Floor a r x) | ((KorePattern.Equals a r _ _), (x :: [y])) => (KorePattern.Equals a r x y) | ((KorePattern.In a r _ _), (x :: [y])) => (KorePattern.In a r x y) | ((KorePattern.Next s _), [x]) => (KorePattern.Next s x) | ((KorePattern.Rewrites s _ _), (x :: [y])) => (KorePattern.Rewrites s x y) | _ => p)
@[expose] def __kayo_fn_annotated (p : KorePattern) : (Option KoreSort) :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar _ s)) => (Option.some s) | (KorePattern.SetVar (KoreSetVar.SetVar _ s)) => (Option.some s) | (KorePattern.Top s) => (Option.some s) | (KorePattern.Bottom s) => (Option.some s) | (KorePattern.Not s _) => (Option.some s) | (KorePattern.And s _) => (Option.some s) | (KorePattern.Or s _) => (Option.some s) | (KorePattern.Implies s _ _) => (Option.some s) | (KorePattern.Iff s _ _) => (Option.some s) | (KorePattern.Exists s _ _) => (Option.some s) | (KorePattern.Forall s _ _) => (Option.some s) | (KorePattern.Mu (KoreSetVar.SetVar _ s) _) => (Option.some s) | (KorePattern.Nu (KoreSetVar.SetVar _ s) _) => (Option.some s) | (KorePattern.Ceil _ r _) => (Option.some r) | (KorePattern.Floor _ r _) => (Option.some r) | (KorePattern.Equals _ r _ _) => (Option.some r) | (KorePattern.In _ r _ _) => (Option.some r) | (KorePattern.Next s _) => (Option.some s) | (KorePattern.Rewrites s _ _) => (Option.some s) | (KorePattern.Dv s _) => (Option.some s) | _ => Option.none)
@[expose] def __kayo_fn_result_in (syms : (KayoMap String SymInfo)) (p : KorePattern) : Outcome (Option KoreSort) :=
  ((match p with | (KorePattern.App (KoreApp.App f ss _)) => (let __k_scrut_0 := (KayoMap.get syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym ps _ r)) => (if ((UInt64.ofNat (ps).length) == (UInt64.ofNat (ss).length)) then (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss r)); pure (Option.some __k_arg_1)) else (pure Option.none)) | Option.none => (pure Option.none))) | _ => (pure (__kayo_fn_annotated p))) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
@[expose] def __kayo_fn_distinct_vars (ps : (List KorePattern)) : Bool :=
  Id.run ((do let __k_lv_10 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (true, ([] : List KorePattern))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_8 := (__k_lv_2).1; let __k_p2_9 := (__k_lv_2).2; (let good := __k_p1_8; (let seen := __k_p2_9; (let p := __fold_elem; (match p with | (KorePattern.ElemVar _) => (do let __k_t1_7 ← (if good then (do let __k_nb_6 ← (do let __k_fl_4 ← (pure seen); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun acc q => (if acc then pure true else (pure (q == p)))) __k_fi_5); pure (!__k_nb_6)) else pure false); pure (__k_t1_7, (seen ++ [p]))) | _ => (pure (false, seen))))))))) __k_fi_1); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let ok := __k_p1_11; (pure ok)))) : Id Bool)
@[expose] def __kayo_fn_simplification_attr (attrs : (List KoreApp)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc a => (if acc then pure true else (match a with | (KoreApp.App n [] []) => (pure (n == "simplification")) | (KoreApp.App n [] [(KorePattern.StrLit t)]) => (if (n == "simplification") then (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_lit_body t)); KayoBody.lift (__kayo_fn_all_digits __k_arg_2)) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_local_sorts (p : KorePattern) : (List KoreSort) :=
  (match p with | (KorePattern.App (KoreApp.App _ ss _)) => ss | (KorePattern.Exists s (KoreElemVar.ElemVar _ t) _) => [s, t] | (KorePattern.Forall s (KoreElemVar.ElemVar _ t) _) => [s, t] | (KorePattern.Mu (KoreSetVar.SetVar _ t) _) => [t, t] | (KorePattern.Nu (KoreSetVar.SetVar _ t) _) => [t, t] | (KorePattern.Ceil a r _) => [a, r] | (KorePattern.Floor a r _) => [a, r] | (KorePattern.Equals a r _ _) => [a, r] | (KorePattern.In a r _ _) => [a, r] | _ => (match (__kayo_fn_annotated p) with | Option.none => [] | (Option.some s) => [s]))
@[expose] def __kayo_fn_profile_in (syms : (KayoMap String SymInfo)) (f : String) (ss : (List KoreSort)) : Outcome (Option ((List KoreSort) × KoreSort)) :=
  ((let __k_scrut_0 := (KayoMap.get syms f); (match __k_scrut_0 with | Option.none => (pure Option.none) | (Option.some (SymInfo.Sym ps args r)) => (if ((UInt64.ofNat (ps).length) == (UInt64.ofNat (ss).length)) then (do let __k_arg_7 ← (do let __k_t1_5 ← (do let __k_fl_1 ← (pure args); kayoFilterMapGather (β := KoreSort) __k_fl_1 (fun __fold_el_1 => (let a := __fold_el_1; (do let __k_item_4 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss a)); pure (Option.some __k_item_4))))); let __k_t2_6 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss r)); pure (__k_t1_5, __k_t2_6)); pure (Option.some __k_arg_7)) else (pure Option.none)))) : KayoBody Unit Unit Empty (Option ((List KoreSort) × KoreSort))).run (fun _ => .timeout)
@[expose] def __kayo_fn_app_head (p : KorePattern) : String :=
  (match p with | (KorePattern.App (KoreApp.App f _ _)) => f | _ => "")
@[expose] def __kayo_fn_children (p : KorePattern) : (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => ps | (KorePattern.Not _ x) => [x] | (KorePattern.And _ xs) => xs | (KorePattern.Or _ xs) => xs | (KorePattern.Implies _ x y) => [x, y] | (KorePattern.Iff _ x y) => [x, y] | (KorePattern.Exists _ _ x) => [x] | (KorePattern.Forall _ _ x) => [x] | (KorePattern.Mu _ x) => [x] | (KorePattern.Nu _ x) => [x] | (KorePattern.Ceil _ _ x) => [x] | (KorePattern.Floor _ _ x) => [x] | (KorePattern.Equals _ _ x y) => [x, y] | (KorePattern.In _ _ x y) => [x, y] | (KorePattern.Next _ x) => [x] | (KorePattern.Rewrites _ x y) => [x, y] | (KorePattern.LeftAssoc a) => [(KorePattern.App a)] | (KorePattern.RightAssoc a) => [(KorePattern.App a)] | _ => [])
@[expose] def __kayo_fn_result_of (sig : Sig) (p : KorePattern) : Outcome (Option KoreSort) :=
  ((KayoBody.lift (__kayo_fn_result_in (sig).symbols p)) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
@[expose] def __kayo_fn_has_sort (sig : Sig) (p : KorePattern) (s : KoreSort) : Outcome Bool :=
  ((do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_result_of sig p)); pure (__k_cmp_0 == (Option.some s))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_profile (sig : Sig) (f : String) (ss : (List KoreSort)) : Outcome (Option ((List KoreSort) × KoreSort)) :=
  ((KayoBody.lift (__kayo_fn_profile_in (sig).symbols f ss)) : KayoBody Unit Unit Empty (Option ((List KoreSort) × KoreSort))).run (fun _ => .timeout)
@[expose] section
inductive kayo_sort_okIn where
  | call_sort_ok (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort)
inductive kayo_sort_okOut where
  | ret_sort_ok : Bool → kayo_sort_okOut
abbrev __kayo_req_sort_ok {ε : Type} (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort) : KayoBody kayo_sort_okIn kayo_sort_okOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_sort_ok sorts params s)) fun
    | .ret_sort_ok v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_sort_ok (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort) : KayoBody kayo_sort_okIn kayo_sort_okOut Empty Bool :=
  (match s with | (KoreSort.Var n) => (pure (__kayo_fn_has params n)) | (KoreSort.App n xs) => (let __k_scrut_0 := (KayoMap.get sorts n); (match __k_scrut_0 with | Option.none => (pure false) | (Option.some (SortInfo.Sort ps _ _)) => (if ((UInt64.ofNat (ps).length) == (UInt64.ofNat (xs).length)) then (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc x => (if acc then ((__kayo_req_sort_ok sorts params x)) else pure false)) __k_fi_2) else pure false))))
def kayo_sort_ok_body : kayo_sort_okIn → KayoBody kayo_sort_okIn kayo_sort_okOut Empty kayo_sort_okOut
  | .call_sort_ok sorts params s => do let v ← __kayo_body_sort_ok sorts params s; pure (.ret_sort_ok v)
def kayo_sort_ok_step (r : kayo_sort_okIn → Outcome kayo_sort_okOut) (s : kayo_sort_okIn) := (kayo_sort_ok_body s).run r
theorem kayo_sort_ok_fuel_mono : FuelMono (runFuel kayo_sort_ok_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_sort_ok_body)
def __kayo_fn_sort_ok_fuel (fuel : Nat) (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort) : Outcome Bool := do
  match ← runFuel kayo_sort_ok_step fuel (.call_sort_ok sorts params s) with
  | .ret_sort_ok v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sort_ok := @__kayo_fn_sort_ok_fuel
def __kayo_fn_sort_ok (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort) : Outcome Bool := __kayo_fn_sort_ok_fuel defaultFuel sorts params s
end
@[expose] def __kayo_fn_unique (xs : (List String)) : Bool :=
  Id.run ((do let __k_lv_6 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ((KayoSet.empty : KayoSet String), true)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_4 := (__k_lv_2).1; let __k_p2_5 := (__k_lv_2).2; (let seen := __k_p1_4; (let ok := __k_p2_5; (let x := __fold_elem; (if (KayoSet.contains seen x) then (pure (seen, false)) else (pure ((KayoSet.insert seen x), ok))))))))) __k_fi_1); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let ok := __k_p2_8; (pure ok)))) : Id Bool)
@[expose] def __kayo_fn_decl_sorts (s : KoreSentence) : (List KoreSort) :=
  (match s with | (KoreSentence.SymbolDecl _ args r _) => (r :: args) | (KoreSentence.HookedSymbolDecl _ args r _) => (r :: args) | (KoreSentence.AliasDecl _ args r _ _ _) => (r :: args) | _ => [])
@[expose] def __kayo_fn_sentence_params (s : KoreSentence) : KayoRes (List String) :=
  (match s with | (KoreSentence.Import _ _) => (pure ([] : List String)) | (KoreSentence.SortDecl _ vs _) => (pure vs) | (KoreSentence.HookedSortDecl _ vs _) => (pure vs) | (KoreSentence.SymbolDecl (KoreHead.Head _ vs) _ _ _) => (pure vs) | (KoreSentence.HookedSymbolDecl (KoreHead.Head _ vs) _ _ _) => (pure vs) | (KoreSentence.AliasDecl (KoreHead.Head _ vs) _ _ _ _ _) => (pure vs) | (KoreSentence.Axiom vs _ _) => (pure vs) | (KoreSentence.Claim vs _ _) => (pure vs))
@[expose] section
inductive kayo_sort_declaredIn where
  | call_sort_declared (sorts : (KayoMap String SortInfo)) (s : KoreSort)
inductive kayo_sort_declaredOut where
  | ret_sort_declared : Bool → kayo_sort_declaredOut
abbrev __kayo_req_sort_declared {ε : Type} (sorts : (KayoMap String SortInfo)) (s : KoreSort) : KayoBody kayo_sort_declaredIn kayo_sort_declaredOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_sort_declared sorts s)) fun
    | .ret_sort_declared v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_sort_declared (sorts : (KayoMap String SortInfo)) (s : KoreSort) : KayoBody kayo_sort_declaredIn kayo_sort_declaredOut Empty Bool :=
  (match s with | (KoreSort.Var _) => (pure true) | (KoreSort.App n xs) => (if (KayoMap.contains sorts n) then (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_sort_declared sorts x)) else pure false)) __k_fi_1) else pure false))
def kayo_sort_declared_body : kayo_sort_declaredIn → KayoBody kayo_sort_declaredIn kayo_sort_declaredOut Empty kayo_sort_declaredOut
  | .call_sort_declared sorts s => do let v ← __kayo_body_sort_declared sorts s; pure (.ret_sort_declared v)
def kayo_sort_declared_step (r : kayo_sort_declaredIn → Outcome kayo_sort_declaredOut) (s : kayo_sort_declaredIn) := (kayo_sort_declared_body s).run r
theorem kayo_sort_declared_fuel_mono : FuelMono (runFuel kayo_sort_declared_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_sort_declared_body)
def __kayo_fn_sort_declared_fuel (fuel : Nat) (sorts : (KayoMap String SortInfo)) (s : KoreSort) : Outcome Bool := do
  match ← runFuel kayo_sort_declared_step fuel (.call_sort_declared sorts s) with
  | .ret_sort_declared v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sort_declared := @__kayo_fn_sort_declared_fuel
def __kayo_fn_sort_declared (sorts : (KayoMap String SortInfo)) (s : KoreSort) : Outcome Bool := __kayo_fn_sort_declared_fuel defaultFuel sorts s
end
@[expose] def __kayo_fn_sentence_patterns (s : KoreSentence) : (List KorePattern) :=
  (match s with | (KoreSentence.AliasDecl _ _ _ _ r _) => [r] | (KoreSentence.Axiom _ p _) => [p] | (KoreSentence.Claim _ p _) => [p] | _ => [])
@[expose] section
inductive kayo_references_goIn where
  | call_references_go (todo : (List KorePattern)) (acc : (List String))
inductive kayo_references_goOut where
  | ret_references_go : (List String) → kayo_references_goOut
abbrev __kayo_req_references_go {ε : Type} (todo : (List KorePattern)) (acc : (List String)) : KayoBody kayo_references_goIn kayo_references_goOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_references_go todo acc)) fun
    | .ret_references_go v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_references_go (todo : (List KorePattern)) (acc : (List String)) : KayoBody kayo_references_goIn kayo_references_goOut Empty (List String) :=
  (match todo with | [] => (pure acc) | (p :: rest) => (let next := ((__kayo_fn_children p) ++ rest); (match p with | (KorePattern.App (KoreApp.App f _ _)) => ((__kayo_req_references_go next (acc ++ [f]))) | _ => ((__kayo_req_references_go next acc)))))
def kayo_references_go_body : kayo_references_goIn → KayoBody kayo_references_goIn kayo_references_goOut Empty kayo_references_goOut
  | .call_references_go todo acc => do let v ← __kayo_body_references_go todo acc; pure (.ret_references_go v)
def kayo_references_go_step (r : kayo_references_goIn → Outcome kayo_references_goOut) (s : kayo_references_goIn) := (kayo_references_go_body s).run r
theorem kayo_references_go_fuel_mono : FuelMono (runFuel kayo_references_go_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_references_go_body)
def __kayo_fn_references_go_fuel (fuel : Nat) (todo : (List KorePattern)) (acc : (List String)) : Outcome (List String) := do
  match ← runFuel kayo_references_go_step fuel (.call_references_go todo acc) with
  | .ret_references_go v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_references_go := @__kayo_fn_references_go_fuel
def __kayo_fn_references_go (todo : (List KorePattern)) (acc : (List String)) : Outcome (List String) := __kayo_fn_references_go_fuel defaultFuel todo acc
end
@[expose] def __kayo_fn_references (p : KorePattern) : Outcome (List String) :=
  ((KayoBody.lift (__kayo_fn_references_go [p] ([] : List String))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_axioms (ss : (List KoreSentence)) : (List (KorePattern × (List KoreApp))) :=
  Id.run ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := (KorePattern × (List KoreApp))) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.Axiom _ p attrs) => (pure (Option.some (p, attrs))) | _ => (pure Option.none))))) : Id (List (KorePattern × (List KoreApp))))
@[expose] def __kayo_fn_module_name (m : KoreModule) : String :=
  (match m with | (KoreModule.Module n _ _) => n)
@[expose] def __kayo_fn_module_sentences (m : KoreModule) : (List KoreSentence) :=
  (match m with | (KoreModule.Module _ ss _) => ss)
@[expose] def __kayo_fn_imports_of (ss : (List KoreSentence)) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.Import n _) => (pure (Option.some n)) | _ => (pure Option.none))))) : Id (List String))
@[expose] def __kayo_fn_scope (mods : (List KoreModule)) (root : String) : (List KoreModule) :=
  Id.run ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure (mods).reverse); let __k_fi_1 ← (pure (KayoSet.insert (KayoSet.empty : KayoSet String) root)); __k_fl_0.foldlM (fun ns m => (match m with | (KoreModule.Module n ss _) => (if (KayoSet.contains ns n) then (do let __k_fl_2 ← (pure (__kayo_fn_imports_of ss)); let __k_fi_3 ← (pure ns); __k_fl_2.foldlM (fun acc i => (pure (KayoSet.insert acc i))) __k_fi_3) else (pure ns)))) __k_fi_1); (let needed := __k_lv_4; (do let __k_fl_5 ← (pure mods); kayoFilterMapGather (β := KoreModule) __k_fl_5 (fun __fold_el_1 => (let m := __fold_el_1; (pure (if (KayoSet.contains needed (__kayo_fn_module_name m)) then Option.some __fold_el_1 else Option.none))))))) : Id (List KoreModule))
def __kayo_fn_states_law (a : KoreApp) : KayoRes Bool :=
  (match a with | (KoreApp.App n [] _) => (pure true) | (KoreApp.App n _ _) => (pure (n != "symbol-overload")))
def __kayo_fn_stated (s : KoreSentence) : KayoRes KoreSentence :=
  (match s with | (KoreSentence.Axiom ps body attrs) => (do let __k_ca_4 ← (do let __k_fl_0 ← (pure attrs); kayoFilterMapGather (β := KoreApp) __k_fl_0 (fun __fold_el_1 => (let a := __fold_el_1; (do let __k_keep_3 ← (KayoLift.kLift (__kayo_fn_states_law a)); pure (if __k_keep_3 then Option.some __fold_el_1 else Option.none))))); pure (KoreSentence.Axiom ps body __k_ca_4)) | _ => (pure s))
@[expose] def __kayo_fn_scope_sentences (mods : (List KoreModule)) (root : String) : KayoRes (List KoreSentence) :=
  (do let __k_fl_0 ← (pure (__kayo_fn_scope mods root)); let __k_fi_1 ← (pure ([] : List KoreSentence)); __k_fl_0.foldlM (fun acc m => (do let __k_b_6 ← (do let __k_fl_2 ← (pure (__kayo_fn_module_sentences m)); kayoFilterMapGather (β := KoreSentence) __k_fl_2 (fun __fold_el_1 => (let s := __fold_el_1; (do let __k_item_5 ← (KayoLift.kLift (__kayo_fn_stated s)); pure (Option.some __k_item_5))))); pure (acc ++ __k_b_6))) __k_fi_1)
@[expose] def __kayo_fn_empty_sig : Sig :=
  Id.run ((pure ({ sorts := (KayoMap.empty : KayoMap String SortInfo), symbols := (KayoMap.empty : KayoMap String SymInfo) } : Sig)) : Id Sig)
@[expose] def __kayo_fn_declare (sig : Sig) (s : KoreSentence) : Sig :=
  Id.run ((match s with | (KoreSentence.SortDecl n vs attrs) => (pure ({ sig with sorts := (KayoMap.insert (sig).sorts n (SortInfo.Sort vs false attrs)) } : Sig)) | (KoreSentence.HookedSortDecl n vs attrs) => (pure ({ sig with sorts := (KayoMap.insert (sig).sorts n (SortInfo.Sort vs true attrs)) } : Sig)) | (KoreSentence.SymbolDecl (KoreHead.Head n vs) args r _) => (pure ({ sig with symbols := (KayoMap.insert (sig).symbols n (SymInfo.Sym vs args r)) } : Sig)) | (KoreSentence.HookedSymbolDecl (KoreHead.Head n vs) args r _) => (pure ({ sig with symbols := (KayoMap.insert (sig).symbols n (SymInfo.Sym vs args r)) } : Sig)) | (KoreSentence.AliasDecl (KoreHead.Head n vs) args r _ _ _) => (pure ({ sig with symbols := (KayoMap.insert (sig).symbols n (SymInfo.Sym vs args r)) } : Sig)) | _ => (pure sig)) : Id Sig)
@[expose] def __kayo_fn_merge_sig (base : Sig) (extra : Sig) : Sig :=
  Id.run ((do let __k_lv_6 ← (do let __k_fl_0 ← (pure ((extra).sorts).entries); let __k_fi_1 ← (pure (base).sorts); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let k := __k_p1_4; (let v := __k_p2_5; (pure (KayoMap.insert acc k v)))))))) __k_fi_1); (let sorts := __k_lv_6; (do let __k_lv_13 ← (do let __k_fl_7 ← (pure ((extra).symbols).entries); let __k_fi_8 ← (pure (base).symbols); __k_fl_7.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_10 ← (pure __fold_elem); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let k := __k_p1_11; (let v := __k_p2_12; (pure (KayoMap.insert acc k v)))))))) __k_fi_8); (let symbols := __k_lv_13; (pure ({ sorts := sorts, symbols := symbols } : Sig)))))) : Id Sig)
@[expose] def __kayo_fn_sig_table (mods : (List KoreModule)) : (KayoMap String Sig) :=
  Id.run ((do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String Sig)); __k_fl_0.foldlM (fun table m => (match m with | (KoreModule.Module n ss _) => (do let __k_lv_5 ← (do let __k_fl_2 ← (pure (__kayo_fn_imports_of ss)); let __k_fi_3 ← (pure (__kayo_fn_empty_sig )); __k_fl_2.foldlM (fun acc i => (let __k_scrut_4 := (KayoMap.get table i); (match __k_scrut_4 with | (Option.some isig) => (pure (__kayo_fn_merge_sig acc isig)) | Option.none => (pure acc)))) __k_fi_3); (let imported := __k_lv_5; (do let __k_v_8 ← (do let __k_fl_6 ← (pure ss); let __k_fi_7 ← (pure imported); __k_fl_6.foldlM (fun acc s => (pure (__kayo_fn_declare acc s))) __k_fi_7); pure (KayoMap.insert table n __k_v_8)))))) __k_fi_1) : Id (KayoMap String Sig))
@[expose] def __kayo_fn_sig_of_module (mods : (List KoreModule)) (root : String) : Sig :=
  Id.run ((pure (KayoMap.getOr (__kayo_fn_sig_table mods) root (__kayo_fn_empty_sig ))) : Id Sig)
@[expose] def __kayo_fn_theory_axioms (ss : (List KoreSentence)) : Outcome (List (KorePattern × (List KoreApp))) :=
  ((do let __k_fl_0 ← (pure (__kayo_fn_axioms ss)); kayoFilterMapGather (β := (KorePattern × (List KoreApp))) __k_fl_0 (fun __fold_el_1 => (do let __k_lv_2 ← (pure __fold_el_1); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let attrs := __k_p2_6; (do let __k_keep_4 ← (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_3)); pure (if __k_keep_4 then Option.some __fold_el_1 else Option.none))))))) : KayoBody Unit Unit Empty (List (KorePattern × (List KoreApp)))).run (fun _ => .timeout)
@[expose] def __kayo_fn_symbol_arity (sig : Sig) (f : String) : KayoRes (Option UInt64) :=
  (let __k_scrut_0 := (KayoMap.get (sig).symbols f); (match __k_scrut_0 with | Option.none => (pure Option.none) | (Option.some (SymInfo.Sym _ args _)) => (pure (Option.some (UInt64.ofNat (args).length)))))
@[expose] section
inductive kayo_params_okIn where
  | call_params_ok (params : (List String)) (s : KoreSort)
inductive kayo_params_okOut where
  | ret_params_ok : Bool → kayo_params_okOut
abbrev __kayo_req_params_ok {ε : Type} (params : (List String)) (s : KoreSort) : KayoBody kayo_params_okIn kayo_params_okOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_params_ok params s)) fun
    | .ret_params_ok v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_params_ok (params : (List String)) (s : KoreSort) : KayoBody kayo_params_okIn kayo_params_okOut Empty Bool :=
  (match s with | (KoreSort.Var n) => (pure (__kayo_fn_has params n)) | (KoreSort.App _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_params_ok params x)) else pure false)) __k_fi_1))
def kayo_params_ok_body : kayo_params_okIn → KayoBody kayo_params_okIn kayo_params_okOut Empty kayo_params_okOut
  | .call_params_ok params s => do let v ← __kayo_body_params_ok params s; pure (.ret_params_ok v)
def kayo_params_ok_step (r : kayo_params_okIn → Outcome kayo_params_okOut) (s : kayo_params_okIn) := (kayo_params_ok_body s).run r
theorem kayo_params_ok_fuel_mono : FuelMono (runFuel kayo_params_ok_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_params_ok_body)
def __kayo_fn_params_ok_fuel (fuel : Nat) (params : (List String)) (s : KoreSort) : Outcome Bool := do
  match ← runFuel kayo_params_ok_step fuel (.call_params_ok params s) with
  | .ret_params_ok v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_params_ok := @__kayo_fn_params_ok_fuel
def __kayo_fn_params_ok (params : (List String)) (s : KoreSort) : Outcome Bool := __kayo_fn_params_ok_fuel defaultFuel params s
end
@[expose] def __kayo_fn_scopes (mods : (List KoreModule)) : (List (Sig × (List KoreSentence))) :=
  Id.run ((let table := (__kayo_fn_sig_table mods); (do let __k_fl_1 ← (pure mods); kayoFilterMapGather (β := (Sig × (List KoreSentence))) __k_fl_1 (fun __fold_el_1 => (let m := __fold_el_1; (do let __k_item_4 ← (match m with | (KoreModule.Module n ss _) => (pure ((KayoMap.getOr table n (__kayo_fn_empty_sig )), ss))); pure (Option.some __k_item_4)))))) : Id (List (Sig × (List KoreSentence))))
@[expose] def __kayo_fn_sentence_name (s : KoreSentence) : (Option String) :=
  (match s with | (KoreSentence.SortDecl n _ _) => (Option.some n) | (KoreSentence.HookedSortDecl n _ _) => (Option.some n) | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ _) => (Option.some n) | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) _ _ _) => (Option.some n) | (KoreSentence.AliasDecl (KoreHead.Head n _) _ _ _ _ _) => (Option.some n) | _ => Option.none)
@[expose] def __kayo_fn_app_name (a : KoreApp) : String :=
  (match a with | (KoreApp.App f _ _) => f)

theorem lookup_sort_raw_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) :
    runFuel kayo_lookup_sort_step (__k + 1) (.call_lookup_sort ps xs n fallback) =
      tagOutcome kayo_lookup_sortOut.ret_lookup_sort (KayoProg.run (__kayo_body_lookup_sort ps xs n fallback) (runFuel kayo_lookup_sort_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lookup_sort ps xs n fallback) (runFuel kayo_lookup_sort_step __k) kayo_lookup_sortOut.ret_lookup_sort

theorem lookup_sort_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) :
    __kayo_fn_lookup_sort_fuel (__k + 1) ps xs n fallback = KayoProg.run (__kayo_body_lookup_sort ps xs n fallback) (runFuel kayo_lookup_sort_step __k) := by
  unfold __kayo_fn_lookup_sort_fuel
  rw [lookup_sort_raw_succ]
  cases KayoProg.run (__kayo_body_lookup_sort ps xs n fallback) (runFuel kayo_lookup_sort_step __k) <;> rfl

theorem lookup_sort_dispatch (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) :
    runFuel kayo_lookup_sort_step __k (.call_lookup_sort ps xs n fallback) = tagOutcome kayo_lookup_sortOut.ret_lookup_sort (__kayo_fn_lookup_sort_fuel __k ps xs n fallback) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lookup_sort_raw_succ, lookup_sort_succ]

theorem lookup_sort_request_eval {ε : Type} (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) :
    KayoProg.eval (__kayo_req_lookup_sort (ε := ε) ps xs n fallback) (runFuel kayo_lookup_sort_step __k) =
      match __kayo_fn_lookup_sort_fuel __k ps xs n fallback with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lookup_sort KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lookup_sort_dispatch]
  cases __kayo_fn_lookup_sort_fuel __k ps xs n fallback <;> rfl

theorem lookup_sort_request_run (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) :
    KayoProg.run (__kayo_req_lookup_sort (ε := Empty) ps xs n fallback) (runFuel kayo_lookup_sort_step __k) = __kayo_fn_lookup_sort_fuel __k ps xs n fallback := by
  unfold KayoProg.run
  rw [lookup_sort_request_eval]
  cases __kayo_fn_lookup_sort_fuel __k ps xs n fallback <;> rfl

theorem subst_sort_raw_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) :
    runFuel kayo_subst_sort_step (__k + 1) (.call_subst_sort ps xs s) =
      tagOutcome kayo_subst_sortOut.ret_subst_sort (KayoProg.run (__kayo_body_subst_sort ps xs s) (runFuel kayo_subst_sort_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_subst_sort ps xs s) (runFuel kayo_subst_sort_step __k) kayo_subst_sortOut.ret_subst_sort

theorem subst_sort_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) :
    __kayo_fn_subst_sort_fuel (__k + 1) ps xs s = KayoProg.run (__kayo_body_subst_sort ps xs s) (runFuel kayo_subst_sort_step __k) := by
  unfold __kayo_fn_subst_sort_fuel
  rw [subst_sort_raw_succ]
  cases KayoProg.run (__kayo_body_subst_sort ps xs s) (runFuel kayo_subst_sort_step __k) <;> rfl

theorem subst_sort_dispatch (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) :
    runFuel kayo_subst_sort_step __k (.call_subst_sort ps xs s) = tagOutcome kayo_subst_sortOut.ret_subst_sort (__kayo_fn_subst_sort_fuel __k ps xs s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [subst_sort_raw_succ, subst_sort_succ]

theorem subst_sort_request_eval {ε : Type} (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) :
    KayoProg.eval (__kayo_req_subst_sort (ε := ε) ps xs s) (runFuel kayo_subst_sort_step __k) =
      match __kayo_fn_subst_sort_fuel __k ps xs s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_subst_sort KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, subst_sort_dispatch]
  cases __kayo_fn_subst_sort_fuel __k ps xs s <;> rfl

theorem subst_sort_request_run (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) :
    KayoProg.run (__kayo_req_subst_sort (ε := Empty) ps xs s) (runFuel kayo_subst_sort_step __k) = __kayo_fn_subst_sort_fuel __k ps xs s := by
  unfold KayoProg.run
  rw [subst_sort_request_eval]
  cases __kayo_fn_subst_sort_fuel __k ps xs s <;> rfl

end KayoSpec
