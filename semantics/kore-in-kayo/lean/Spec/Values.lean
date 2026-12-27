module
public import Spec.Symbolic

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_dv_domain (th : Theory) (s : KoreSort) : (Option String) :=
  Id.run ((match s with | (KoreSort.App n []) => (pure (KayoMap.get (th).sort_hooks n)) | _ => (pure Option.none)) : Id (Option String))
@[expose] section
inductive kayo_heldIn where
  | call_held (th : Theory) (p : KorePattern)
inductive kayo_heldOut where
  | ret_held : Bool → kayo_heldOut
abbrev __kayo_req_held {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_heldIn kayo_heldOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_held th p)) fun
    | .ret_held v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_held (th : Theory) (p : KorePattern) : KayoBody kayo_heldIn kayo_heldOut Empty Bool :=
  (match p with | (KorePattern.Dv s raw) => (let __k_scrut_0 := (__kayo_fn_dv_domain th s); (match __k_scrut_0 with | (Option.some d) => (if (d == "INT.Int") then (do let __k_cmp_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_int_literal __k_arg_1)); pure (__k_cmp_2 == Option.none)) else (if (d == "BOOL.Bool") then (do let __k_cmp_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); pure (__kayo_fn_bool_literal __k_arg_3)); pure (__k_cmp_4 == Option.none)) else (if (d == "BYTES.Bytes") then (do let __k_nb_7 ← (do let __k_fl_5 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc c => (if acc then (pure (decide (c <= (255 : Int)))) else pure false)) __k_fi_6); pure (!__k_nb_7)) else (pure false)))) | Option.none => (pure false))) | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_8 ← (pure ps); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_held th x)))) __k_fi_9) | _ => (pure false))
def kayo_held_body : kayo_heldIn → KayoBody kayo_heldIn kayo_heldOut Empty kayo_heldOut
  | .call_held th p => do let v ← __kayo_body_held th p; pure (.ret_held v)
def kayo_held_step (r : kayo_heldIn → Outcome kayo_heldOut) (s : kayo_heldIn) := (kayo_held_body s).run r
theorem kayo_held_fuel_mono : FuelMono (runFuel kayo_held_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_held_body)
def __kayo_fn_held_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_held_step fuel (.call_held th p) with
  | .ret_held v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_held := @__kayo_fn_held_fuel
def __kayo_fn_held (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_held_fuel defaultFuel th p
end
@[expose] def __kayo_fn_dv_quoted (t : String) : String :=
  Id.run ((pure (KayoConcat.kConcat (KayoConcat.kConcat "\"" t) "\"")) : Id String)
@[expose] section
inductive kayo_coll_itemsIn where
  | call_coll_items (c : Coll) (p : KorePattern)
inductive kayo_coll_itemsOut where
  | ret_coll_items : (Option (List KorePattern)) → kayo_coll_itemsOut
abbrev __kayo_req_coll_items {ε : Type} (c : Coll) (p : KorePattern) : KayoBody kayo_coll_itemsIn kayo_coll_itemsOut ε (Option (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_coll_items c p)) fun
    | .ret_coll_items v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_coll_items (c : Coll) (p : KorePattern) : KayoBody kayo_coll_itemsIn kayo_coll_itemsOut Empty (Option (List KorePattern)) :=
  (let __k_scrut_0 := (c, p); (match __k_scrut_0 with | ((Coll.Coll _ u e k), (KorePattern.App (KoreApp.App f _ args))) => (do let __k_if_1 ← (if (f == u) then (pure ((UInt64.ofNat (args).length) == (0 : UInt64))) else pure false); if __k_if_1 then (pure (Option.some ([] : List KorePattern))) else (if (f == e) then (pure (Option.some [p])) else (if (f == k) then (match args with | (x :: [y]) => (do let __k_scrut_4 ← (do let __k_t1_2 ← ((__kayo_req_coll_items c x)); let __k_t2_3 ← ((__kayo_req_coll_items c y)); pure (__k_t1_2, __k_t2_3)); (match __k_scrut_4 with | ((Option.some xs), (Option.some ys)) => (pure (Option.some (xs ++ ys))) | _ => (pure Option.none))) | _ => (pure Option.none)) else (pure Option.none)))) | _ => (pure Option.none)))
def kayo_coll_items_body : kayo_coll_itemsIn → KayoBody kayo_coll_itemsIn kayo_coll_itemsOut Empty kayo_coll_itemsOut
  | .call_coll_items c p => do let v ← __kayo_body_coll_items c p; pure (.ret_coll_items v)
def kayo_coll_items_step (r : kayo_coll_itemsIn → Outcome kayo_coll_itemsOut) (s : kayo_coll_itemsIn) := (kayo_coll_items_body s).run r
theorem kayo_coll_items_fuel_mono : FuelMono (runFuel kayo_coll_items_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_coll_items_body)
def __kayo_fn_coll_items_fuel (fuel : Nat) (c : Coll) (p : KorePattern) : Outcome (Option (List KorePattern)) := do
  match ← runFuel kayo_coll_items_step fuel (.call_coll_items c p) with
  | .ret_coll_items v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_coll_items := @__kayo_fn_coll_items_fuel
def __kayo_fn_coll_items (c : Coll) (p : KorePattern) : Outcome (Option (List KorePattern)) := __kayo_fn_coll_items_fuel defaultFuel c p
end
@[expose] def __kayo_fn_is_coll_ctor (key : String) : Bool :=
  Id.run ((do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (key == "LIST.unit") then pure true else (pure (key == "LIST.element"))); if __k_sc_0 then pure true else (pure (key == "LIST.concat"))); if __k_sc_1 then pure true else (pure (key == "SET.unit"))); if __k_sc_2 then pure true else (pure (key == "SET.element"))); if __k_sc_3 then pure true else (pure (key == "SET.concat"))); if __k_sc_4 then pure true else (pure (key == "MAP.unit"))); if __k_sc_5 then pure true else (pure (key == "MAP.element"))); if __k_sc_6 then pure true else (pure (key == "MAP.concat"))); if __k_sc_7 then pure true else (pure (key == "RANGEMAP.unit"))); if __k_sc_8 then pure true else (pure (key == "RANGEMAP.elementRng"))); if __k_sc_9 then pure true else (pure (key == "RANGEMAP.concat"))) : Id Bool)
def __kayo_fn_default_ctor (th : Theory) (g : String) : Bool :=
  Id.run ((if (KayoSet.contains (th).cast_scope g) then pure true else (if ((KayoMap.get (th).readings "constructor-attribute-meaning") == (Option.some "constructors-unless-equated")) then (pure (KayoSet.contains (th).ctors g)) else pure false)) : Id Bool)
@[expose] def __kayo_fn_has_kore_sort (xs : (List KoreSort)) (s : KoreSort) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (pure (x == s)))) __k_fi_1) : Id Bool)
@[expose] section
inductive kayo_sort_reach_goIn where
  | call_sort_reach_go (edges : (List (KoreSort × KoreSort))) (down : Bool) (frontier : (List KoreSort)) (seen : (List KoreSort)) (fuel : Int)
inductive kayo_sort_reach_goOut where
  | ret_sort_reach_go : (List KoreSort) → kayo_sort_reach_goOut
abbrev __kayo_req_sort_reach_go {ε : Type} (edges : (List (KoreSort × KoreSort))) (down : Bool) (frontier : (List KoreSort)) (seen : (List KoreSort)) (fuel : Int) : KayoBody kayo_sort_reach_goIn kayo_sort_reach_goOut ε (List KoreSort) :=
  KayoBody.bind (KayoBody.request (.call_sort_reach_go edges down frontier seen fuel)) fun
    | .ret_sort_reach_go v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_sort_reach_go (edges : (List (KoreSort × KoreSort))) (down : Bool) (frontier : (List KoreSort)) (seen : (List KoreSort)) (fuel : Int) : KayoBody kayo_sort_reach_goIn kayo_sort_reach_goOut Empty (List KoreSort) :=
  (if (decide (fuel <= (0 : Int))) then (pure seen) else (match frontier with | [] => (pure seen) | (x :: rest) => (if (decide ((Int.ofNat (UInt64.ofNat (seen).length).toNat) > SORT_BOUND)) then (pure seen) else (do let __k_lv_8 ← (do let __k_fl_0 ← (pure edges); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let a := __k_p1_6; (let b := __k_p2_7; (do let __k_lv_4 ← (if down then (KayoBody.lift (__kayo_fn_edge_image b a x)) else (KayoBody.lift (__kayo_fn_edge_image a b x))); (let img := __k_lv_4; (match img with | (Option.some next) => (do let __k_if_5 ← (if (__kayo_fn_has_kore_sort seen next) then pure true else (pure (__kayo_fn_has_kore_sort acc next))); if __k_if_5 then (pure acc) else (pure (acc ++ [next]))) | Option.none => (pure acc)))))))))) __k_fi_1); (let fresh := __k_lv_8; (do let __k_arg_9 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : Int))); (__kayo_req_sort_reach_go edges down (rest ++ fresh) (seen ++ fresh) __k_arg_9)))))))
def kayo_sort_reach_go_body : kayo_sort_reach_goIn → KayoBody kayo_sort_reach_goIn kayo_sort_reach_goOut Empty kayo_sort_reach_goOut
  | .call_sort_reach_go edges down frontier seen fuel => do let v ← __kayo_body_sort_reach_go edges down frontier seen fuel; pure (.ret_sort_reach_go v)
def kayo_sort_reach_go_step (r : kayo_sort_reach_goIn → Outcome kayo_sort_reach_goOut) (s : kayo_sort_reach_goIn) := (kayo_sort_reach_go_body s).run r
theorem kayo_sort_reach_go_fuel_mono : FuelMono (runFuel kayo_sort_reach_go_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_sort_reach_go_body)
def __kayo_fn_sort_reach_go_fuel (fuel' : Nat) (edges : (List (KoreSort × KoreSort))) (down : Bool) (frontier : (List KoreSort)) (seen : (List KoreSort)) (fuel : Int) : Outcome (List KoreSort) := do
  match ← runFuel kayo_sort_reach_go_step fuel' (.call_sort_reach_go edges down frontier seen fuel) with
  | .ret_sort_reach_go v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sort_reach_go := @__kayo_fn_sort_reach_go_fuel
def __kayo_fn_sort_reach_go (edges : (List (KoreSort × KoreSort))) (down : Bool) (frontier : (List KoreSort)) (seen : (List KoreSort)) (fuel : Int) : Outcome (List KoreSort) := __kayo_fn_sort_reach_go_fuel defaultFuel edges down frontier seen fuel
end
@[expose] def __kayo_fn_sort_reach (edges : (List (KoreSort × KoreSort))) (down : Bool) (start : KoreSort) : Outcome (List KoreSort) :=
  ((KayoBody.lift (__kayo_fn_sort_reach_go edges down [start] [start] SORT_BOUND)) : KayoBody Unit Unit Empty (List KoreSort)).run (fun _ => .timeout)
@[expose] def __kayo_fn_sorts_below (th : Theory) (s : KoreSort) : Outcome (List KoreSort) :=
  ((KayoBody.lift (__kayo_fn_sort_reach (th).subsorts true s)) : KayoBody Unit Unit Empty (List KoreSort)).run (fun _ => .timeout)
def __kayo_fn_strictly_below (th : Theory) (s : KoreSort) (t : KoreSort) : Outcome Bool :=
  ((if (s != t) then (do let __k_sc_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_sorts_below th t)); pure (__kayo_fn_has_kore_sort __k_arg_0 s)); if __k_sc_1 then pure true else (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_sort_reach (th).subsorts false s)); pure (__kayo_fn_has_kore_sort __k_arg_2 t))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_unique_cast (th : Theory) : Bool :=
  Id.run ((if ((th).cast == (Option.some "inj")) then (let __k_scrut_0 := (KayoMap.get (th).syms "inj"); (match __k_scrut_0 with | (Option.some (SymInfo.Sym (a :: [b]) [(KoreSort.Var x)] (KoreSort.Var y))) => (do let __k_sc_1 ← (if (x == a) then (pure (y == b)) else pure false); if __k_sc_1 then (pure (a != b)) else pure false) | _ => (pure false))) else pure false) : Id Bool)
@[expose] def __kayo_fn_inj_link (th : Theory) (a : KoreSort) (b : KoreSort) : Outcome Bool :=
  ((if (__kayo_fn_unique_cast th) then (KayoBody.lift (__kayo_fn_strictly_below th a b)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_linked_cast (th : Theory) (f : String) (ss : (List KoreSort)) : Outcome Bool :=
  ((if (f == "inj") then (match ss with | (a :: [b]) => (KayoBody.lift (__kayo_fn_inj_link th a b)) | _ => (pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_direct_injection (th : Theory) (ss : (List KoreSort)) : Outcome Bool :=
  ((KayoBody.lift (__kayo_fn_linked_cast th "inj" ss)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_in_sort_cycle (th : Theory) (fs : (List KoreSort)) : Outcome Bool :=
  ((match fs with | (s :: [t]) => (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_sorts_below th s)); pure (__kayo_fn_has_kore_sort __k_arg_0 t)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_all_overlapIn where
  | call_all_overlap (xs : (List KoreSort)) (ys : (List KoreSort))
  | call_sorts_overlap (a : KoreSort) (b : KoreSort)
inductive kayo_all_overlapOut where
  | ret_all_overlap : Bool → kayo_all_overlapOut
  | ret_sorts_overlap : Bool → kayo_all_overlapOut
abbrev __kayo_req_all_overlap {ε : Type} (xs : (List KoreSort)) (ys : (List KoreSort)) : KayoBody kayo_all_overlapIn kayo_all_overlapOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_all_overlap xs ys)) fun
    | .ret_all_overlap v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_sorts_overlap {ε : Type} (a : KoreSort) (b : KoreSort) : KayoBody kayo_all_overlapIn kayo_all_overlapOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_sorts_overlap a b)) fun
    | .ret_sorts_overlap v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_all_overlap (xs : (List KoreSort)) (ys : (List KoreSort)) : KayoBody kayo_all_overlapIn kayo_all_overlapOut Empty Bool :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ([], []) => (pure true) | ((x :: xr), (y :: yr)) => (do let __k_sc_1 ← ((__kayo_req_sorts_overlap x y)); if __k_sc_1 then ((__kayo_req_all_overlap xr yr)) else pure false) | _ => (pure false)))
def __kayo_body_sorts_overlap (a : KoreSort) (b : KoreSort) : KayoBody kayo_all_overlapIn kayo_all_overlapOut Empty Bool :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KoreSort.App f xs), (KoreSort.App g ys)) => (if (f == g) then ((__kayo_req_all_overlap xs ys)) else pure false) | _ => (pure true)))
def kayo_all_overlap_body : kayo_all_overlapIn → KayoBody kayo_all_overlapIn kayo_all_overlapOut Empty kayo_all_overlapOut
  | .call_all_overlap xs ys => do let v ← __kayo_body_all_overlap xs ys; pure (.ret_all_overlap v)
  | .call_sorts_overlap a b => do let v ← __kayo_body_sorts_overlap a b; pure (.ret_sorts_overlap v)
def kayo_all_overlap_step (r : kayo_all_overlapIn → Outcome kayo_all_overlapOut) (s : kayo_all_overlapIn) := (kayo_all_overlap_body s).run r
theorem kayo_all_overlap_fuel_mono : FuelMono (runFuel kayo_all_overlap_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_all_overlap_body)
theorem kayo_all_overlap_step_eq (__r : kayo_all_overlapIn → Outcome kayo_all_overlapOut) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    kayo_all_overlap_step __r (.call_all_overlap xs ys) =
      KayoProg.run (do let v ← __kayo_body_all_overlap xs ys; pure (.ret_all_overlap v)) __r := rfl
abbrev kayo_sorts_overlapIn := kayo_all_overlapIn
abbrev kayo_sorts_overlapOut := kayo_all_overlapOut
abbrev kayo_sorts_overlap_step := kayo_all_overlap_step
theorem kayo_sorts_overlap_fuel_mono : FuelMono (runFuel kayo_sorts_overlap_step) := kayo_all_overlap_fuel_mono
theorem kayo_sorts_overlap_step_eq (__r : kayo_all_overlapIn → Outcome kayo_all_overlapOut) (a : KoreSort) (b : KoreSort) :
    kayo_sorts_overlap_step __r (.call_sorts_overlap a b) =
      KayoProg.run (do let v ← __kayo_body_sorts_overlap a b; pure (.ret_sorts_overlap v)) __r := rfl
def __kayo_fn_all_overlap_fuel (fuel : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) : Outcome Bool := do
  match ← runFuel kayo_all_overlap_step fuel (.call_all_overlap xs ys) with
  | .ret_all_overlap v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_all_overlap := @__kayo_fn_all_overlap_fuel
def __kayo_fn_all_overlap (xs : (List KoreSort)) (ys : (List KoreSort)) : Outcome Bool := __kayo_fn_all_overlap_fuel defaultFuel xs ys
def __kayo_fn_sorts_overlap_fuel (fuel : Nat) (a : KoreSort) (b : KoreSort) : Outcome Bool := do
  match ← runFuel kayo_all_overlap_step fuel (.call_sorts_overlap a b) with
  | .ret_sorts_overlap v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sorts_overlap := @__kayo_fn_sorts_overlap_fuel
def __kayo_fn_sorts_overlap (a : KoreSort) (b : KoreSort) : Outcome Bool := __kayo_fn_sorts_overlap_fuel defaultFuel a b
end
def __kayo_fn_may_share (x : KoreSort) (ys : (List KoreSort)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ys); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc y => (if acc then pure true else (KayoBody.lift (__kayo_fn_sorts_overlap x y)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_open_below (th : Theory) (xs : (List KoreSort)) : Outcome (List KoreSort) :=
  ((do let __k_fl_0 ← (pure (th).subsorts); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_10 := (__k_lv_3).1; let __k_p2_11 := (__k_lv_3).2; (let lo := __k_p1_10; (let hi := __k_p2_11; (do let __k_if_9 ← (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun hit x => (if hit then pure true else (do let __k_sc_7 ← (do let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_edge_image hi lo x)); pure (__k_cmp_6 == Option.none)); if __k_sc_7 then (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_edge_image hi hi x)); pure (__k_cmp_8 != Option.none)) else pure false))) __k_fi_5); if __k_if_9 then (pure (acc ++ [lo])) else (pure acc)))))))) __k_fi_1) : KayoBody Unit Unit Empty (List KoreSort)).run (fun _ => .timeout)
def __kayo_fn_heads_separate (th : Theory) (f : String) (fs : (List KoreSort)) (g : String) (gs : (List KoreSort)) : Outcome Bool :=
  ((do let __k_sc_0 ← (if (f == "inj") then (KayoBody.lift (__kayo_fn_direct_injection th fs)) else pure false); if __k_sc_0 then (if (g == "inj") then (let __k_scrut_1 := (fs, gs); (match __k_scrut_1 with | ((s :: [t]), (u :: [v])) => (do let __k_sc_3 ← (do let __k_sc_2 ← (if (t == v) then (pure (s != u)) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_direct_injection th gs)) else pure false); if __k_sc_3 then (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_sorts_below th u)); (let lower := __k_lv_4; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_sorts_below th s)); (let mine := __k_lv_5; (do let __k_sc_9 ← (do let __k_nb_8 ← (do let __k_fl_6 ← (pure mine); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc x => (if acc then pure true else (pure (__kayo_fn_has_kore_sort lower x)))) __k_fi_7); pure (!__k_nb_8)); if __k_sc_9 then (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_open_below th mine)); (let a := __k_lv_10; (do let __k_lv_11 ← (KayoBody.lift (__kayo_fn_open_below th lower)); (let b := __k_lv_11; (do let __k_sc_15 ← (do let __k_nb_14 ← (do let __k_fl_12 ← (pure a); let __k_fi_13 ← (pure false); __k_fl_12.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_may_share x (lower ++ b))))) __k_fi_13); pure (!__k_nb_14)); if __k_sc_15 then (do let __k_nb_18 ← (do let __k_fl_16 ← (pure b); let __k_fi_17 ← (pure false); __k_fl_16.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_may_share x mine)))) __k_fi_17); pure (!__k_nb_18)) else pure false))))) else pure false))))) else pure false) | _ => (pure false))) else (if (__kayo_fn_default_ctor th g) then (do let __k_nb_19 ← (KayoBody.lift (__kayo_fn_in_sort_cycle th fs)); pure (!__k_nb_19)) else pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_cast_apartIn where
  | call_cast_apart (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern))
inductive kayo_cast_apartOut where
  | ret_cast_apart : Bool → kayo_cast_apartOut
abbrev __kayo_req_cast_apart {ε : Type} (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern)) : KayoBody kayo_cast_apartIn kayo_cast_apartOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_cast_apart th fs gs ys)) fun
    | .ret_cast_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cast_apart (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern)) : KayoBody kayo_cast_apartIn kayo_cast_apartOut Empty Bool :=
  (let __k_scrut_0 := (fs, (gs, ys)); (match __k_scrut_0 with | ((a :: [t]), ((v :: [t2]), [(KorePattern.App (KoreApp.App g hs _))])) => (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (t == t2) then (pure (a != v)) else pure false); if __k_sc_1 then (pure (v != t)) else pure false); if __k_sc_2 then (pure (a != t)) else pure false); if __k_sc_3 then (KayoBody.lift (__kayo_fn_inj_link th a v)) else pure false); if __k_sc_4 then (KayoBody.lift (__kayo_fn_inj_link th v t)) else pure false); if __k_sc_5 then (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_heads_separate th "inj" [a, v] g hs)); if __k_sc_6 then pure true else (do let __k_e_10 ← (do let __k_a_8 ← (do let __k_a_7 ← (KayoBody.lift (__kayo_fn_head_key "inj" [a, v])); pure (KayoConcat.kConcat __k_a_7 "|")); let __k_b_9 ← (KayoBody.lift (__kayo_fn_head_key g hs)); pure (KayoConcat.kConcat __k_a_8 __k_b_9)); pure (KayoSet.contains (th).apart __k_e_10))) else pure false) | _ => (pure false)))
def kayo_cast_apart_body : kayo_cast_apartIn → KayoBody kayo_cast_apartIn kayo_cast_apartOut Empty kayo_cast_apartOut
  | .call_cast_apart th fs gs ys => do let v ← __kayo_body_cast_apart th fs gs ys; pure (.ret_cast_apart v)
def kayo_cast_apart_step (r : kayo_cast_apartIn → Outcome kayo_cast_apartOut) (s : kayo_cast_apartIn) := (kayo_cast_apart_body s).run r
theorem kayo_cast_apart_fuel_mono : FuelMono (runFuel kayo_cast_apart_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cast_apart_body)
def __kayo_fn_cast_apart_fuel (fuel : Nat) (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_cast_apart_step fuel (.call_cast_apart th fs gs ys) with
  | .ret_cast_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cast_apart := @__kayo_fn_cast_apart_fuel
def __kayo_fn_cast_apart (th : Theory) (fs : (List KoreSort)) (gs : (List KoreSort)) (ys : (List KorePattern)) : Outcome Bool := __kayo_fn_cast_apart_fuel defaultFuel th fs gs ys
end
@[expose] def __kayo_fn_coll_of (th : Theory) (f : String) : (Option Coll) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym [] _ (KoreSort.App r []))) => (pure (KayoMap.get (th).colls r)) | _ => (pure Option.none))) : Id (Option Coll))
def __kayo_fn_scoped_head (th : Theory) (xs : (List KorePattern)) : Bool :=
  Id.run ((match xs with | [(KorePattern.App (KoreApp.App f _ _))] => (pure (KayoSet.contains (th).cast_scope f)) | _ => (pure false)) : Id Bool)
def __kayo_fn_crossed_casts (th : Theory) (fs : (List KoreSort)) (xs : (List KorePattern)) (gs : (List KoreSort)) (ys : (List KorePattern)) : Outcome Bool :=
  ((let __k_scrut_0 := (fs, gs); (match __k_scrut_0 with | ((s :: [t]), (u :: [v])) => (do let __k_sc_7 ← (do let __k_sc_5 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (t == v) then (pure (s != u)) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_direct_injection th fs)) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_direct_injection th gs)) else pure false); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_strictly_below th s u)); pure (!__k_nb_4)) else pure false); if __k_sc_5 then (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_strictly_below th u s)); pure (!__k_nb_6)) else pure false); if __k_sc_7 then (if (__kayo_fn_scoped_head th xs) then pure true else (pure (__kayo_fn_scoped_head th ys))) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_built_overIn where
  | call_built_over (th : Theory) (a : KorePattern) (b : KorePattern)
inductive kayo_built_overOut where
  | ret_built_over : Bool → kayo_built_overOut
abbrev __kayo_req_built_over {ε : Type} (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_built_overIn kayo_built_overOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_built_over th a b)) fun
    | .ret_built_over v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_built_over (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_built_overIn kayo_built_overOut Empty Bool :=
  (match b with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_2 ← (do let __k_sc_0 ← (if (__kayo_fn_ctors_rigid th) then (pure (KayoSet.contains (th).ctors f)) else pure false); if __k_sc_0 then pure true else (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); if __k_sc_1 then (pure ((KayoMap.get (th).readings "constructor-cycle-through-injection") == (Option.some "injection-inclusion"))) else pure false)); if __k_sc_2 then (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc p => (do let __k_sc_5 ← (if acc then pure true else (pure (p == a))); if __k_sc_5 then pure true else ((__kayo_req_built_over th a p)))) __k_fi_4) else pure false) | _ => (pure false))
def kayo_built_over_body : kayo_built_overIn → KayoBody kayo_built_overIn kayo_built_overOut Empty kayo_built_overOut
  | .call_built_over th a b => do let v ← __kayo_body_built_over th a b; pure (.ret_built_over v)
def kayo_built_over_step (r : kayo_built_overIn → Outcome kayo_built_overOut) (s : kayo_built_overIn) := (kayo_built_over_body s).run r
theorem kayo_built_over_fuel_mono : FuelMono (runFuel kayo_built_over_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_built_over_body)
def __kayo_fn_built_over_fuel (fuel : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_built_over_step fuel (.call_built_over th a b) with
  | .ret_built_over v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_built_over := @__kayo_fn_built_over_fuel
def __kayo_fn_built_over (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Bool := __kayo_fn_built_over_fuel defaultFuel th a b
end
def __kayo_fn_cycle_apart (th : Theory) (f : String) (a : KorePattern) (b : KorePattern) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (KayoSet.contains (th).funcs f) then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_sc_0 then (pure ((KayoMap.get (th).readings "constructor-terms-finite") == (Option.some "generated"))) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_built_over th a b)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_array_ctor (th : Theory) (f : String) : Bool :=
  Id.run ((if (KayoSet.contains (th).ctors f) then (let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym [] ((KoreSort.App l []) :: ((KoreSort.App n []) :: [k])) (KoreSort.App r []))) => (do let __k_sc_2 ← (do let __k_sc_1 ← (if (r == "SortArray") then (pure (k == (KoreSort.App "SortKItem" ([] : List KoreSort)))) else pure false); if __k_sc_1 then (pure ((KayoMap.get (th).sort_hooks l) == (Option.some "LIST.List"))) else pure false); if __k_sc_2 then (pure ((KayoMap.get (th).sort_hooks n) == (Option.some "INT.Int"))) else pure false) | _ => (pure false))) else pure false) : Id Bool)
def __kayo_fn_array_first (th : Theory) (xs : (List KorePattern)) : Outcome (Option KorePattern) :=
  ((match xs with | ((KorePattern.App (KoreApp.App g gs la)) :: (_ :: [d])) => (let __k_scrut_0 := (__kayo_fn_coll_of th g); (match __k_scrut_0 with | (Option.some c) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_coll_items c (KorePattern.App (KoreApp.App g gs la)))); (match __k_scrut_1 with | (Option.some []) => (pure (Option.some d)) | (Option.some ((KorePattern.App (KoreApp.App _ _ [x])) :: _)) => (pure (Option.some x)) | _ => (pure Option.none))) | Option.none => (pure Option.none))) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
@[expose] def __kayo_fn_token_values (th : Theory) (s : KoreSort) : Bool :=
  Id.run ((match s with | (KoreSort.App n _) => (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.SortDecl m _ attrs) => (if (m == n) then (pure (__kayo_fn_bare attrs "hasDomainValues")) else pure false) | (KoreSentence.HookedSortDecl m _ _) => (pure (m == n)) | _ => (pure false)))) __k_fi_1) | (KoreSort.Var _) => (pure false)) : Id Bool)
def __kayo_fn_domain_apart (th : Theory) (s : KoreSort) (x : String) (y : String) : Outcome Bool :=
  ((let __k_scrut_0 := (__kayo_fn_dv_domain th s); (match __k_scrut_0 with | (Option.some d) => (if (d == "INT.Int") then (do let __k_scrut_5 ← (do let __k_t1_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_lit_body x)); KayoBody.lift (__kayo_fn_int_literal __k_arg_1)); let __k_t2_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_lit_body y)); KayoBody.lift (__kayo_fn_int_literal __k_arg_3)); pure (__k_t1_2, __k_t2_4)); (match __k_scrut_5 with | ((Option.some m), (Option.some n)) => (pure (m != n)) | _ => (pure false))) else (if (d == "BOOL.Bool") then (do let __k_scrut_10 ← (do let __k_t1_7 ← (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_lit_body x)); pure (__kayo_fn_bool_literal __k_arg_6)); let __k_t2_9 ← (do let __k_arg_8 ← (KayoLift.kLift (__kayo_fn_lit_body y)); pure (__kayo_fn_bool_literal __k_arg_8)); pure (__k_t1_7, __k_t2_9)); (match __k_scrut_10 with | ((Option.some m), (Option.some n)) => (pure (m != n)) | _ => (pure false))) else (if (d == "STRING.String") then (do let __k_cmp_11 ← (KayoBody.lift (__kayo_fn_lit_codes x)); let __k_cmp_12 ← (KayoBody.lift (__kayo_fn_lit_codes y)); pure (__k_cmp_11 != __k_cmp_12)) else (if (d == "KVAR.KVar") then (do let __k_cmp_13 ← (KayoBody.lift (__kayo_fn_lit_codes x)); let __k_cmp_14 ← (KayoBody.lift (__kayo_fn_lit_codes y)); pure (__k_cmp_13 != __k_cmp_14)) else (if (d == "BYTES.Bytes") then (do let __k_lv_15 ← (KayoBody.lift (__kayo_fn_lit_codes x)); (let cx := __k_lv_15; (do let __k_lv_16 ← (KayoBody.lift (__kayo_fn_lit_codes y)); (let cy := __k_lv_16; (do let __k_sc_19 ← (if (cx != cy) then (do let __k_fl_17 ← (pure cx); let __k_fi_18 ← (pure true); __k_fl_17.foldlM (fun acc c => (if acc then (pure (decide (c <= (255 : Int)))) else pure false)) __k_fi_18) else pure false); if __k_sc_19 then (do let __k_fl_20 ← (pure cy); let __k_fi_21 ← (pure true); __k_fl_20.foldlM (fun acc c => (if acc then (pure (decide (c <= (255 : Int)))) else pure false)) __k_fi_21) else pure false))))) else (pure false)))))) | Option.none => (let r := (KayoMap.getOr (th).readings "hookless-token-literal" ""); (do let __k_sc_24 ← (do let __k_sc_23 ← (if (r == "distinct-elements") then pure true else (pure (r == "distinct-texts"))); if __k_sc_23 then (pure (__kayo_fn_token_values th s)) else pure false); if __k_sc_24 then (do let __k_cmp_25 ← (KayoBody.lift (__kayo_fn_lit_codes x)); let __k_cmp_26 ← (KayoBody.lift (__kayo_fn_lit_codes y)); pure (__k_cmp_25 != __k_cmp_26)) else pure false)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_family_apart (th : Theory) (m : String) : Bool :=
  Id.run ((let r := (KayoMap.get (th).readings "overload-uncovered-arguments"); (do let __k_lv_2 ← (do let __k_sc_1 ← (if (r == (Option.some "meet-closed-family")) then (pure (KayoSet.contains ((th).ovl).closed m)) else pure false); if __k_sc_1 then (pure (KayoSet.contains ((th).ovl).clean m)) else pure false); (let closed_hit := __k_lv_2; (do let __k_lv_7 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (if (r == (Option.some "distinct")) then pure true else (if (r == (Option.some "#probe")) then (pure (!(KayoSet.contains ((th).ovl).closed m))) else pure false)); if __k_sc_3 then (pure (((th).ovl).links == (KayoSet.empty : KayoSet String))) else pure false); if __k_sc_4 then (pure (KayoSet.contains ((th).ovl).marked m)) else pure false); if __k_sc_5 then (let __k_scrut_6 := (KayoMap.get (th).syms m); (match __k_scrut_6 with | (Option.some (SymInfo.Sym [] _ _)) => (pure true) | (Option.some (SymInfo.Sym [p] _ (KoreSort.Var q))) => (pure (p == q)) | _ => (pure false))) else pure false); (let distinct_hit := __k_lv_7; (do let __k_sc_8 ← (if closed_hit then pure true else (pure distinct_hit)); if __k_sc_8 then (pure (!(KayoSet.contains ((th).ovl).lawful m))) else pure false)))))) : Id Bool)
def __kayo_fn_outside_family (th : Theory) (m : String) (g : String) (gs : (List KoreSort)) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (KayoSet.contains ((th).ovl).members m) then (pure (!(KayoSet.contains ((th).ovl).named g))) else pure false); if __k_sc_0 then (pure (__kayo_fn_family_apart th m)) else pure false); if __k_sc_1 then (do let __k_sc_4 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_linked_cast th g gs)); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_in_sort_cycle th gs)); pure (!__k_nb_3)) else pure false); if __k_sc_4 then pure true else (do let __k_sc_5 ← (if (__kayo_fn_ctors_rigid th) then (pure (KayoSet.contains (th).ctors g)) else pure false); if __k_sc_5 then (pure (!(KayoSet.contains (th).equated g))) else pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_covered_equal (th : Theory) : Bool :=
  Id.run ((pure ((KayoMap.get (th).readings "overload-covered-arguments") == (Option.some "overload-equal"))) : Id Bool)
def __kayo_fn_one_way_member (th : Theory) (q : String) : Bool :=
  Id.run ((if (KayoSet.contains (th).injective q) then pure true else (if (__kayo_fn_ctors_rigid th) then (pure (KayoSet.contains (th).ctors q)) else pure false)) : Id Bool)
@[expose] section
inductive kayo_has_partIn where
  | call_has_part (y : KorePattern) (t : KorePattern)
inductive kayo_has_partOut where
  | ret_has_part : Bool → kayo_has_partOut
abbrev __kayo_req_has_part {ε : Type} (y : KorePattern) (t : KorePattern) : KayoBody kayo_has_partIn kayo_has_partOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_has_part y t)) fun
    | .ret_has_part v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_has_part (y : KorePattern) (t : KorePattern) : KayoBody kayo_has_partIn kayo_has_partOut Empty Bool :=
  (if (t == y) then pure true else (match t with | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_has_part y x)))) __k_fi_1) | _ => (pure false)))
def kayo_has_part_body : kayo_has_partIn → KayoBody kayo_has_partIn kayo_has_partOut Empty kayo_has_partOut
  | .call_has_part y t => do let v ← __kayo_body_has_part y t; pure (.ret_has_part v)
def kayo_has_part_step (r : kayo_has_partIn → Outcome kayo_has_partOut) (s : kayo_has_partIn) := (kayo_has_part_body s).run r
theorem kayo_has_part_fuel_mono : FuelMono (runFuel kayo_has_part_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_has_part_body)
def __kayo_fn_has_part_fuel (fuel : Nat) (y : KorePattern) (t : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_has_part_step fuel (.call_has_part y t) with
  | .ret_has_part v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_has_part := @__kayo_fn_has_part_fuel
def __kayo_fn_has_part (y : KorePattern) (t : KorePattern) : Outcome Bool := __kayo_fn_has_part_fuel defaultFuel y t
end
def __kayo_fn_free_member (th : Theory) (f : String) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (__kayo_fn_family_apart th f) then (if (((th).ovl).links == (KayoSet.empty : KayoSet String)) then pure true else (pure (__kayo_fn_covered_equal th))) else pure false); if __k_sc_0 then (if (!(KayoMap.contains (th).uncounted f)) then pure true else (pure ((__kayo_fn_reading th "constructor-term-value-count") == (Option.some "one-value")))) else pure false) : Id Bool)
def __kayo_fn_law_cell (th : Theory) (f : String) : Bool :=
  Id.run ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (KayoSet.contains (th).equated f) then pure true else (pure (KayoSet.contains (th).equated_ctors f))); if __k_sc_0 then pure true else (pure (KayoSet.contains (th).law_heads f))); if __k_sc_1 then pure true else (pure (KayoMap.contains (th).units f))); if __k_sc_2 then pure true else (do let __k_fl_3 ← (pure ((th).units).entries); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let u := __k_p2_8; (if acc then pure true else (pure (u == f)))))))) __k_fi_4)) : Id Bool)
def __kayo_fn_looped (th : Theory) (s : KoreSort) : Outcome Bool :=
  ((do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_in_sort_cycle th [s, s])); if __k_sc_0 then (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_sorts_below th s)); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else (if (x != s) then (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_sorts_below th x)); pure (__kayo_fn_has_kore_sort __k_arg_3 s)) else pure false))) __k_fi_2) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_members_at (th : Theory) (s : KoreSort) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure ((th).syms).entries); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (do let __k_lv_2 ← (pure __fold_el_1); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let m := __k_p1_5; (let info := __k_p2_6; (match info with | (SymInfo.Sym _ _ r) => (do let __k_if_4 ← (do let __k_sc_3 ← (if (KayoSet.contains ((th).ovl).marked m) then (pure (!(KayoSet.contains (th).funcs m))) else pure false); if __k_sc_3 then (if (r == s) then pure true else (match r with | (KoreSort.Var _) => (pure true) | (KoreSort.App _ _) => (pure false))) else pure false); if __k_if_4 then (pure (Option.some m)) else (pure Option.none))))))))) : Id (List String))
def __kayo_fn_ctor_marks (th : Theory) (s : KoreSort) : ((List String) × Bool) :=
  Id.run ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure (([] : List String), false)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let own := __k_p1_5; (let «open» := __k_p2_6; (let x := __fold_elem; (match x with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ r attrs) => (if (!(__kayo_fn_has_attr attrs "constructor")) then (pure (own, «open»)) else (if (r == s) then (pure ((own ++ [n]), «open»)) else (do let __k_t2_4 ← (if «open» then pure true else (match r with | (KoreSort.Var _) => (pure true) | (KoreSort.App _ _) => (pure false))); pure (own, __k_t2_4)))) | _ => (pure (own, «open»))))))))) __k_fi_1) : Id ((List String) × Bool))
def __kayo_fn_varied_law (th : Theory) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.SymbolDecl _ _ (KoreSort.Var _) attrs) => (if (__kayo_fn_has_attr attrs "constructor") then (do let __k_sc_3 ← (do let __k_sc_2 ← (if (__kayo_fn_has_attr attrs "comm") then pure true else (pure (__kayo_fn_has_attr attrs "assoc"))); if __k_sc_2 then pure true else (pure (__kayo_fn_has_attr attrs "idem"))); if __k_sc_3 then pure true else (pure (__kayo_fn_has_attr attrs "unit"))) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_parted_pair (th : Theory) (f : String) (g : String) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_head_key f ([] : List KoreSort))); (let a := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_head_key g ([] : List KoreSort))); (let b := __k_lv_1; (if (KayoSet.contains (th).apart (KayoConcat.kConcat (KayoConcat.kConcat a "|") b)) then pure true else (pure (KayoSet.contains (th).apart (KayoConcat.kConcat (KayoConcat.kConcat b "|") a)))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_written_member (th : Theory) (f : String) (s : KoreSort) : Outcome Bool :=
  ((do let __k_lv_0 ← (pure (__kayo_fn_ctor_marks th s)); (let __k_p1_7 := (__k_lv_0).1; let __k_p2_8 := (__k_lv_0).2; (let marks := __k_p1_7; (let «open» := __k_p2_8; (do let __k_sc_4 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (KayoSet.contains (th).injective f) then pure true else (pure (!(__kayo_fn_has marks f)))); if __k_sc_1 then (pure (!«open»)) else pure false); if __k_sc_2 then (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_sorts_below th s)); pure (__k_cmp_3 == [s])) else pure false); if __k_sc_4 then (do let __k_fl_5 ← (pure (marks ++ (__kayo_fn_members_at th s))); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc g => (if acc then (if (g == f) then pure true else (KayoBody.lift (__kayo_fn_parted_pair th f g))) else pure false)) __k_fi_6) else pure false))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_part_sort_clean (th : Theory) (s : KoreSort) : Outcome Bool :=
  ((do let __k_lv_0 ← (pure (__kayo_fn_ctor_marks th s)); (let __k_p1_7 := (__k_lv_0).1; let __k_p2_8 := (__k_lv_0).2; (let marks := __k_p1_7; (do let __k_sc_6 ← (do let __k_sc_3 ← (if (!(__kayo_fn_varied_law th)) then (do let __k_fl_1 ← (pure marks); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc g => (if acc then (pure (!(__kayo_fn_law_cell th g))) else pure false)) __k_fi_2) else pure false); if __k_sc_3 then (do let __k_fl_4 ← (pure (__kayo_fn_members_at th s)); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun acc g => (if acc then (if (__kayo_fn_free_member th g) then pure true else (KayoBody.lift (__kayo_fn_written_member th g s))) else pure false)) __k_fi_5) else pure false); if __k_sc_6 then (pure (!(__kayo_fn_token_values th s))) else pure false)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_part_builder (th : Theory) (f : String) : Outcome Bool :=
  ((let __k_scrut_0 := (__kayo_fn_plain_result (th).syms f); (match __k_scrut_0 with | (Option.some s) => (do let __k_lv_2 ← (if (__kayo_fn_has (__kayo_fn_members_at th s) f) then (if (__kayo_fn_free_member th f) then pure true else (if (KayoSet.contains (th).injective f) then (KayoBody.lift (__kayo_fn_written_member th f s)) else pure false)) else (do let __k_sc_1 ← (if (__kayo_fn_ctors_rigid th) then (pure (KayoSet.contains (th).ctors f)) else pure false); if __k_sc_1 then (pure (!(__kayo_fn_law_cell th f))) else pure false)); (let own := __k_lv_2; (do let __k_sc_4 ← (do let __k_sc_3 ← (if own then (pure ((KayoMap.get (th).readings "constructor-attribute-meaning") == (Option.some "constructors-unless-equated"))) else pure false); if __k_sc_3 then (KayoBody.lift (__kayo_fn_part_sort_clean th s)) else pure false); if __k_sc_4 then (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_sorts_below th s)); pure (__k_cmp_5 == [s])); if __k_sc_6 then pure true else (pure (__kayo_fn_free_member th f))); if __k_sc_7 then pure true else (do let __k_sc_9 ← (if (__kayo_fn_unique_cast th) then (do let __k_nb_8 ← (KayoBody.lift (__kayo_fn_looped th s)); pure (!__k_nb_8)) else pure false); if __k_sc_9 then (pure (KayoSet.contains (th).cast_scope f)) else pure false)) else pure false))) | Option.none => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_part_selected (th : Theory) (s : KoreSort) : Bool :=
  Id.run ((do let __k_lv_0 ← (pure (__kayo_fn_ctor_marks th s)); (let __k_p1_4 := (__k_lv_0).1; let __k_p2_5 := (__k_lv_0).2; (let marks := __k_p1_4; (let «open» := __k_p2_5; (do let __k_sc_1 ← (if (!«open») then (pure (s != (KoreSort.App "SortK" ([] : List KoreSort)))) else pure false); if __k_sc_1 then (do let __k_fl_2 ← (pure marks); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc g => (if acc then (if (KayoSet.contains (th).cast_scope g) then pure true else (pure (__kayo_fn_free_member th g))) else pure false)) __k_fi_3) else pure false))))) : Id Bool)
def __kayo_fn_part_target (th : Theory) (s : KoreSort) : Outcome Bool :=
  ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_looped th s)); pure (!__k_nb_0)); if __k_sc_1 then (KayoBody.lift (__kayo_fn_part_sort_clean th s)) else pure false); if __k_sc_2 then (pure (__kayo_fn_part_selected th s)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_part_between (th : Theory) (a : KoreSort) (m : KoreSort) (b : KoreSort) : Outcome Bool :=
  ((do let __k_if_0 ← (KayoBody.lift (__kayo_fn_strictly_below th a m)); if __k_if_0 then (KayoBody.lift (__kayo_fn_part_target th m)) else (do let __k_if_6 ← (do let __k_sc_1 ← (if (m == a) then pure true else (KayoBody.lift (__kayo_fn_strictly_below th m a))); if __k_sc_1 then pure true else (do let __k_nb_5 ← (do let __k_fl_2 ← (KayoBody.lift (__kayo_fn_sorts_below th a)); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_sorts_below th m)); pure (__kayo_fn_has_kore_sort __k_arg_4 x)))) __k_fi_3); pure (!__k_nb_5))); if __k_if_6 then (pure true) else (do let __k_lv_7 ← (pure (__kayo_fn_ctor_marks th m)); (let __k_p1_11 := (__k_lv_7).1; let __k_p2_12 := (__k_lv_7).2; (let marks := __k_p1_11; (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (KayoBody.lift (__kayo_fn_part_target th m)); if __k_sc_8 then (pure (b != (KoreSort.App "SortK" ([] : List KoreSort)))) else pure false); if __k_sc_9 then (pure (marks != ([] : List String))) else pure false); if __k_sc_10 then (pure ((__kayo_fn_members_at th m) == ([] : List String))) else pure false)))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_part_cast (th : Theory) (f : String) (fs : (List KoreSort)) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); if __k_sc_0 then (pure ((KayoMap.get (th).readings "constructor-cycle-through-injection") == (Option.some "injection-inclusion"))) else pure false); if __k_sc_1 then (match fs with | (a :: [b]) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_part_target th b)); if __k_sc_2 then (do let __k_fl_3 ← (pure (th).subsorts); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_13 := (__k_lv_6).1; let __k_p2_14 := (__k_lv_6).2; (let low := __k_p1_13; (let m := __k_p2_14; (do let __k_sc_10 ← (do let __k_sc_8 ← (if acc then (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_open_sort low)); pure (!__k_nb_7)) else pure false); if __k_sc_8 then (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_open_sort m)); pure (!__k_nb_9)) else pure false); if __k_sc_10 then (do let __k_sc_12 ← (if (m == b) then pure true else (do let __k_nb_11 ← (KayoBody.lift (__kayo_fn_strictly_below th m b)); pure (!__k_nb_11))); if __k_sc_12 then pure true else (KayoBody.lift (__kayo_fn_part_between th a m b))) else pure false))))))) __k_fi_4) else pure false) | _ => (pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_part_belowIn where
  | call_part_below (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool)
inductive kayo_part_belowOut where
  | ret_part_below : Bool → kayo_part_belowOut
abbrev __kayo_req_part_below {ε : Type} (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool) : KayoBody kayo_part_belowIn kayo_part_belowOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_part_below th y t built)) fun
    | .ret_part_below v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_part_below (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool) : KayoBody kayo_part_belowIn kayo_part_belowOut Empty Bool :=
  (match t with | (KorePattern.ElemVar _) => (if built then (pure (t == y)) else pure false) | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_has_part y t)); if __k_sc_0 then (do let __k_if_1 ← (if (fs == ([] : List KoreSort)) then (KayoBody.lift (__kayo_fn_part_builder th f)) else pure false); if __k_if_1 then (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_part_below th y x true)))) __k_fi_3) else (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_part_cast th f fs)); if __k_if_4 then (do let __k_fl_5 ← (pure ps); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_part_below th y x built)))) __k_fi_6) else (pure false))) else pure false) | _ => (pure false))
def kayo_part_below_body : kayo_part_belowIn → KayoBody kayo_part_belowIn kayo_part_belowOut Empty kayo_part_belowOut
  | .call_part_below th y t built => do let v ← __kayo_body_part_below th y t built; pure (.ret_part_below v)
def kayo_part_below_step (r : kayo_part_belowIn → Outcome kayo_part_belowOut) (s : kayo_part_belowIn) := (kayo_part_below_body s).run r
theorem kayo_part_below_fuel_mono : FuelMono (runFuel kayo_part_below_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_part_below_body)
def __kayo_fn_part_below_fuel (fuel : Nat) (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool) : Outcome Bool := do
  match ← runFuel kayo_part_below_step fuel (.call_part_below th y t built) with
  | .ret_part_below v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_part_below := @__kayo_fn_part_below_fuel
def __kayo_fn_part_below (th : Theory) (y : KorePattern) (t : KorePattern) (built : Bool) : Outcome Bool := __kayo_fn_part_below_fuel defaultFuel th y t built
end
def __kayo_fn_proper_part (th : Theory) (y : KorePattern) (t : KorePattern) : Outcome Bool :=
  ((if ((KayoMap.get (th).readings "constructor-terms-finite") == (Option.some "generated")) then (KayoBody.lift (__kayo_fn_part_below th y t false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_apartIn where
  | call_apart (th : Theory) (a : KorePattern) (b : KorePattern)
  | call_colls_apart (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern)
  | call_decomposes (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern))
  | call_element_apart (th : Theory) (x : KorePattern) (y : KorePattern)
  | call_fixed_apart (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern))
  | call_idem_apart (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern)
  | call_overload_apart (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern))
  | call_pairwise_apart (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern))
  | call_pairwise_element_apart (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern))
  | call_raised_apart (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern))
inductive kayo_apartOut where
  | ret_apart : Bool → kayo_apartOut
  | ret_colls_apart : Bool → kayo_apartOut
  | ret_decomposes : Bool → kayo_apartOut
  | ret_element_apart : Bool → kayo_apartOut
  | ret_fixed_apart : Bool → kayo_apartOut
  | ret_idem_apart : Bool → kayo_apartOut
  | ret_overload_apart : Bool → kayo_apartOut
  | ret_pairwise_apart : Bool → kayo_apartOut
  | ret_pairwise_element_apart : Bool → kayo_apartOut
  | ret_raised_apart : Bool → kayo_apartOut
abbrev __kayo_req_apart {ε : Type} (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_apartIn kayo_apartOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_apart th a b)) fun
    | .ret_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_colls_apart {ε : Type} (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) : KayoBody kayo_apartIn kayo_apartOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_colls_apart th c a b)) fun
    | .ret_colls_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_decomposes {ε : Type} (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_decomposes th f xs ys)) fun
    | .ret_decomposes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_element_apart {ε : Type} (th : Theory) (x : KorePattern) (y : KorePattern) : KayoBody kayo_apartIn kayo_apartOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_element_apart th x y)) fun
    | .ret_element_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_fixed_apart {ε : Type} (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_fixed_apart th f xs ys)) fun
    | .ret_fixed_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_idem_apart {ε : Type} (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) : KayoBody kayo_apartIn kayo_apartOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_idem_apart th f xs b)) fun
    | .ret_idem_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_overload_apart {ε : Type} (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_overload_apart th f fs xs g gs ys)) fun
    | .ret_overload_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_pairwise_apart {ε : Type} (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_pairwise_apart th xs ys)) fun
    | .ret_pairwise_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_pairwise_element_apart {ε : Type} (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_pairwise_element_apart th xs ys)) fun
    | .ret_pairwise_element_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_raised_apart {ε : Type} (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_raised_apart th q f xs g ys)) fun
    | .ret_raised_apart v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_apart (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_apartIn kayo_apartOut Empty Bool :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KorePattern.Dv s x), (KorePattern.Dv t y)) => (if (s == t) then (KayoBody.lift (__kayo_fn_domain_apart th s x y)) else pure false) | ((KorePattern.App (KoreApp.App f fs xs)), (KorePattern.App (KoreApp.App g gs ys))) => (let __k_scrut_1 := (__kayo_fn_coll_of th f); (match __k_scrut_1 with | (Option.some c) => (if ((__kayo_fn_coll_of th g) == (Option.some c)) then ((__kayo_req_colls_apart th c a b)) else pure false) | Option.none => (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_head_key f fs)); (let hf := __k_lv_2; (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_head_key g gs)); (let hg := __k_lv_3; (do let __k_lv_5 ← (do let __k_sc_4 ← (if (__kayo_fn_ctors_rigid th) then (pure (KayoSet.contains (th).ctors f)) else pure false); if __k_sc_4 then (pure (KayoSet.contains (th).ctors g)) else pure false); (let rigid := __k_lv_5; (if (hf == hg) then (do let __k_sc_6 ← ((__kayo_req_fixed_apart th hf xs ys)); if __k_sc_6 then pure true else (do let __k_sc_11 ← (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); if __k_sc_7 then pure true else (pure (KayoSet.contains (th).injective hf))); if __k_sc_8 then pure true else (if rigid then (pure (!(KayoSet.contains ((th).ovl).fn_heads f))) else pure false)); if __k_sc_9 then (pure (!(KayoSet.contains ((th).ovl).lawful f))) else pure false); if __k_sc_10 then ((__kayo_req_decomposes th f xs ys)) else pure false); if __k_sc_11 then ((__kayo_req_pairwise_apart th xs ys)) else pure false)) else (do let __k_if_12 ← (if (__kayo_fn_touches (th).ovl f) then pure true else (pure (__kayo_fn_touches (th).ovl g))); if __k_if_12 then (if (KayoSet.contains (th).apart (KayoConcat.kConcat (KayoConcat.kConcat hf "|") hg)) then pure true else ((__kayo_req_overload_apart th f fs xs g gs ys))) else (do let __k_sc_22 ← (do let __k_sc_21 ← (do let __k_sc_20 ← (do let __k_sc_19 ← (do let __k_sc_17 ← (do let __k_sc_16 ← (do let __k_sc_15 ← (do let __k_sc_14 ← (do let __k_sc_13 ← (if rigid then pure true else (pure (KayoSet.contains (th).apart (KayoConcat.kConcat (KayoConcat.kConcat hf "|") hg)))); if __k_sc_13 then pure true else (KayoBody.lift (__kayo_fn_heads_separate th f fs g gs))); if __k_sc_14 then pure true else (KayoBody.lift (__kayo_fn_heads_separate th g gs f fs))); if __k_sc_15 then pure true else (KayoBody.lift (__kayo_fn_cast_apart th fs gs ys))); if __k_sc_16 then pure true else (KayoBody.lift (__kayo_fn_cast_apart th gs fs xs))); if __k_sc_17 then pure true else (do let __k_sc_18 ← (if (f == "inj") then (pure (g == "inj")) else pure false); if __k_sc_18 then (KayoBody.lift (__kayo_fn_crossed_casts th fs xs gs ys)) else pure false)); if __k_sc_19 then pure true else ((__kayo_req_idem_apart th f xs b))); if __k_sc_20 then pure true else ((__kayo_req_idem_apart th g ys a))); if __k_sc_21 then pure true else (KayoBody.lift (__kayo_fn_cycle_apart th f a b))); if __k_sc_22 then pure true else (KayoBody.lift (__kayo_fn_cycle_apart th g b a))))))))))))) | ((KorePattern.ElemVar (KoreElemVar.ElemVar n _)), (KorePattern.App _)) => (if (__kayo_fn_marked_name n) then (KayoBody.lift (__kayo_fn_proper_part th a b)) else pure false) | ((KorePattern.App _), (KorePattern.ElemVar (KoreElemVar.ElemVar n _))) => (if (__kayo_fn_marked_name n) then (KayoBody.lift (__kayo_fn_proper_part th b a)) else pure false) | _ => (pure false)))
def __kayo_body_colls_apart (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) : KayoBody kayo_apartIn kayo_apartOut Empty Bool :=
  (do let __k_scrut_2 ← (do let __k_t1_0 ← (KayoBody.lift (__kayo_fn_coll_items c a)); let __k_t2_1 ← (KayoBody.lift (__kayo_fn_coll_items c b)); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_2 with | ((Option.some xs), (Option.some ys)) => (match c with | (Coll.Coll fam _ _ _) => (if (fam == "RANGEMAP") then (pure false) else (if ((UInt64.ofNat (xs).length) != (UInt64.ofNat (ys).length)) then (pure true) else (if (fam == "LIST") then ((__kayo_req_pairwise_element_apart th xs ys)) else (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else (do let __k_fl_5 ← (pure ys); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun all y => (if all then ((__kayo_req_element_apart th x y)) else pure false)) __k_fi_6))) __k_fi_4))))) | _ => (pure false)))
def __kayo_body_decomposes (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut Empty Bool :=
  (if (!(__kayo_fn_array_ctor th f)) then (pure true) else (let __k_scrut_0 := (KayoMap.get (th).readings "array-value-identity"); (match __k_scrut_0 with | (Option.some r) => (if (r == "representations") then (pure true) else (if (r == "rest") then (do let __k_scrut_3 ← (do let __k_t1_1 ← (KayoBody.lift (__kayo_fn_array_first th xs)); let __k_t2_2 ← (KayoBody.lift (__kayo_fn_array_first th ys)); pure (__k_t1_1, __k_t2_2)); (match __k_scrut_3 with | ((Option.some a), (Option.some b)) => ((__kayo_req_apart th a b)) | _ => (pure false))) else (pure false))) | Option.none => (pure false))))
def __kayo_body_element_apart (th : Theory) (x : KorePattern) (y : KorePattern) : KayoBody kayo_apartIn kayo_apartOut Empty Bool :=
  (let __k_scrut_0 := (x, y); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App f _ xs)), (KorePattern.App (KoreApp.App g _ ys))) => (if (f == g) then ((__kayo_req_pairwise_apart th xs ys)) else pure false) | _ => (pure false)))
def __kayo_body_fixed_apart (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut Empty Bool :=
  (if (KayoSet.contains ((th).anywhere).fixed f) then (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ([(KorePattern.App (KoreApp.App a [] []))], [(KorePattern.App (KoreApp.App b [] []))]) => (do let __k_sc_1 ← (if (KayoSet.contains (th).apart (__kayo_fn_apart_key_m8overload f a)) then (pure (KayoSet.contains (th).apart (__kayo_fn_apart_key_m8overload f b))) else pure false); if __k_sc_1 then ((__kayo_req_pairwise_apart th xs ys)) else pure false) | _ => (pure false))) else pure false)
def __kayo_body_idem_apart (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) : KayoBody kayo_apartIn kayo_apartOut Empty Bool :=
  (match xs with | (x :: [y]) => (do let __k_sc_1 ← (do let __k_sc_0 ← (if (x == y) then (pure (KayoSet.contains (th).idems f)) else pure false); if __k_sc_0 then (pure ((KayoMap.get (th).readings "constructor-term-value-count") == (Option.some "one-value"))) else pure false); if __k_sc_1 then ((__kayo_req_apart th x b)) else pure false) | _ => (pure false))
def __kayo_body_overload_apart (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut Empty Bool :=
  (do let __k_if_0 ← (if (KayoSet.contains ((th).ovl).members f) then (pure (KayoSet.contains ((th).ovl).members g)) else pure false); if __k_if_0 then (if (__kayo_fn_linked (th).ovl f g) then (if (!(__kayo_fn_linked (th).ovl g f)) then ((__kayo_req_raised_apart th f f xs g ys)) else pure false) else (if (__kayo_fn_linked (th).ovl g f) then ((__kayo_req_raised_apart th g f xs g ys)) else (let __k_scrut_1 := (__kayo_fn_common_parent (th).ovl f g); (match __k_scrut_1 with | (Option.some q) => ((__kayo_req_raised_apart th q f xs g ys)) | Option.none => (pure false))))) else (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_outside_family th f g gs)); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_outside_family th g f fs))))
def __kayo_body_pairwise_apart (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut Empty Bool :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ((x :: xr), (y :: yr)) => (do let __k_sc_1 ← ((__kayo_req_apart th x y)); if __k_sc_1 then pure true else ((__kayo_req_pairwise_apart th xr yr))) | _ => (pure false)))
def __kayo_body_pairwise_element_apart (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut Empty Bool :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ((x :: xr), (y :: yr)) => (do let __k_sc_1 ← ((__kayo_req_element_apart th x y)); if __k_sc_1 then pure true else ((__kayo_req_pairwise_element_apart th xr yr))) | _ => (pure false)))
def __kayo_body_raised_apart (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) : KayoBody kayo_apartIn kayo_apartOut Empty Bool :=
  (do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_covered_equal th) then (pure (__kayo_fn_family_apart th q)) else pure false); if __k_sc_0 then (pure (__kayo_fn_one_way_member th q)) else pure false); if __k_sc_1 then (let top := (__kayo_fn_sorts_of (th).syms q); (do let __k_arg_3 ← (if (f == q) then (pure xs) else (KayoBody.lift (__kayo_fn_raised (__kayo_fn_sorts_of (th).syms f) top xs))); let __k_arg_4 ← (if (g == q) then (pure ys) else (KayoBody.lift (__kayo_fn_raised (__kayo_fn_sorts_of (th).syms g) top ys))); (__kayo_req_pairwise_apart th __k_arg_3 __k_arg_4))) else pure false)
def kayo_apart_body : kayo_apartIn → KayoBody kayo_apartIn kayo_apartOut Empty kayo_apartOut
  | .call_apart th a b => do let v ← __kayo_body_apart th a b; pure (.ret_apart v)
  | .call_colls_apart th c a b => do let v ← __kayo_body_colls_apart th c a b; pure (.ret_colls_apart v)
  | .call_decomposes th f xs ys => do let v ← __kayo_body_decomposes th f xs ys; pure (.ret_decomposes v)
  | .call_element_apart th x y => do let v ← __kayo_body_element_apart th x y; pure (.ret_element_apart v)
  | .call_fixed_apart th f xs ys => do let v ← __kayo_body_fixed_apart th f xs ys; pure (.ret_fixed_apart v)
  | .call_idem_apart th f xs b => do let v ← __kayo_body_idem_apart th f xs b; pure (.ret_idem_apart v)
  | .call_overload_apart th f fs xs g gs ys => do let v ← __kayo_body_overload_apart th f fs xs g gs ys; pure (.ret_overload_apart v)
  | .call_pairwise_apart th xs ys => do let v ← __kayo_body_pairwise_apart th xs ys; pure (.ret_pairwise_apart v)
  | .call_pairwise_element_apart th xs ys => do let v ← __kayo_body_pairwise_element_apart th xs ys; pure (.ret_pairwise_element_apart v)
  | .call_raised_apart th q f xs g ys => do let v ← __kayo_body_raised_apart th q f xs g ys; pure (.ret_raised_apart v)
def kayo_apart_step (r : kayo_apartIn → Outcome kayo_apartOut) (s : kayo_apartIn) := (kayo_apart_body s).run r
theorem kayo_apart_fuel_mono : FuelMono (runFuel kayo_apart_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_apart_body)
theorem kayo_apart_step_eq (__r : kayo_apartIn → Outcome kayo_apartOut) (th : Theory) (a : KorePattern) (b : KorePattern) :
    kayo_apart_step __r (.call_apart th a b) =
      KayoProg.run (do let v ← __kayo_body_apart th a b; pure (.ret_apart v)) __r := rfl
abbrev kayo_colls_apartIn := kayo_apartIn
abbrev kayo_colls_apartOut := kayo_apartOut
abbrev kayo_colls_apart_step := kayo_apart_step
theorem kayo_colls_apart_fuel_mono : FuelMono (runFuel kayo_colls_apart_step) := kayo_apart_fuel_mono
theorem kayo_colls_apart_step_eq (__r : kayo_apartIn → Outcome kayo_apartOut) (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) :
    kayo_colls_apart_step __r (.call_colls_apart th c a b) =
      KayoProg.run (do let v ← __kayo_body_colls_apart th c a b; pure (.ret_colls_apart v)) __r := rfl
abbrev kayo_decomposesIn := kayo_apartIn
abbrev kayo_decomposesOut := kayo_apartOut
abbrev kayo_decomposes_step := kayo_apart_step
theorem kayo_decomposes_fuel_mono : FuelMono (runFuel kayo_decomposes_step) := kayo_apart_fuel_mono
theorem kayo_decomposes_step_eq (__r : kayo_apartIn → Outcome kayo_apartOut) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    kayo_decomposes_step __r (.call_decomposes th f xs ys) =
      KayoProg.run (do let v ← __kayo_body_decomposes th f xs ys; pure (.ret_decomposes v)) __r := rfl
abbrev kayo_element_apartIn := kayo_apartIn
abbrev kayo_element_apartOut := kayo_apartOut
abbrev kayo_element_apart_step := kayo_apart_step
theorem kayo_element_apart_fuel_mono : FuelMono (runFuel kayo_element_apart_step) := kayo_apart_fuel_mono
theorem kayo_element_apart_step_eq (__r : kayo_apartIn → Outcome kayo_apartOut) (th : Theory) (x : KorePattern) (y : KorePattern) :
    kayo_element_apart_step __r (.call_element_apart th x y) =
      KayoProg.run (do let v ← __kayo_body_element_apart th x y; pure (.ret_element_apart v)) __r := rfl
abbrev kayo_fixed_apartIn := kayo_apartIn
abbrev kayo_fixed_apartOut := kayo_apartOut
abbrev kayo_fixed_apart_step := kayo_apart_step
theorem kayo_fixed_apart_fuel_mono : FuelMono (runFuel kayo_fixed_apart_step) := kayo_apart_fuel_mono
theorem kayo_fixed_apart_step_eq (__r : kayo_apartIn → Outcome kayo_apartOut) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    kayo_fixed_apart_step __r (.call_fixed_apart th f xs ys) =
      KayoProg.run (do let v ← __kayo_body_fixed_apart th f xs ys; pure (.ret_fixed_apart v)) __r := rfl
abbrev kayo_idem_apartIn := kayo_apartIn
abbrev kayo_idem_apartOut := kayo_apartOut
abbrev kayo_idem_apart_step := kayo_apart_step
theorem kayo_idem_apart_fuel_mono : FuelMono (runFuel kayo_idem_apart_step) := kayo_apart_fuel_mono
theorem kayo_idem_apart_step_eq (__r : kayo_apartIn → Outcome kayo_apartOut) (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) :
    kayo_idem_apart_step __r (.call_idem_apart th f xs b) =
      KayoProg.run (do let v ← __kayo_body_idem_apart th f xs b; pure (.ret_idem_apart v)) __r := rfl
abbrev kayo_overload_apartIn := kayo_apartIn
abbrev kayo_overload_apartOut := kayo_apartOut
abbrev kayo_overload_apart_step := kayo_apart_step
theorem kayo_overload_apart_fuel_mono : FuelMono (runFuel kayo_overload_apart_step) := kayo_apart_fuel_mono
theorem kayo_overload_apart_step_eq (__r : kayo_apartIn → Outcome kayo_apartOut) (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) :
    kayo_overload_apart_step __r (.call_overload_apart th f fs xs g gs ys) =
      KayoProg.run (do let v ← __kayo_body_overload_apart th f fs xs g gs ys; pure (.ret_overload_apart v)) __r := rfl
abbrev kayo_pairwise_apartIn := kayo_apartIn
abbrev kayo_pairwise_apartOut := kayo_apartOut
abbrev kayo_pairwise_apart_step := kayo_apart_step
theorem kayo_pairwise_apart_fuel_mono : FuelMono (runFuel kayo_pairwise_apart_step) := kayo_apart_fuel_mono
theorem kayo_pairwise_apart_step_eq (__r : kayo_apartIn → Outcome kayo_apartOut) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    kayo_pairwise_apart_step __r (.call_pairwise_apart th xs ys) =
      KayoProg.run (do let v ← __kayo_body_pairwise_apart th xs ys; pure (.ret_pairwise_apart v)) __r := rfl
abbrev kayo_pairwise_element_apartIn := kayo_apartIn
abbrev kayo_pairwise_element_apartOut := kayo_apartOut
abbrev kayo_pairwise_element_apart_step := kayo_apart_step
theorem kayo_pairwise_element_apart_fuel_mono : FuelMono (runFuel kayo_pairwise_element_apart_step) := kayo_apart_fuel_mono
theorem kayo_pairwise_element_apart_step_eq (__r : kayo_apartIn → Outcome kayo_apartOut) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    kayo_pairwise_element_apart_step __r (.call_pairwise_element_apart th xs ys) =
      KayoProg.run (do let v ← __kayo_body_pairwise_element_apart th xs ys; pure (.ret_pairwise_element_apart v)) __r := rfl
abbrev kayo_raised_apartIn := kayo_apartIn
abbrev kayo_raised_apartOut := kayo_apartOut
abbrev kayo_raised_apart_step := kayo_apart_step
theorem kayo_raised_apart_fuel_mono : FuelMono (runFuel kayo_raised_apart_step) := kayo_apart_fuel_mono
theorem kayo_raised_apart_step_eq (__r : kayo_apartIn → Outcome kayo_apartOut) (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) :
    kayo_raised_apart_step __r (.call_raised_apart th q f xs g ys) =
      KayoProg.run (do let v ← __kayo_body_raised_apart th q f xs g ys; pure (.ret_raised_apart v)) __r := rfl
def __kayo_fn_apart_fuel (fuel : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_apart_step fuel (.call_apart th a b) with
  | .ret_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_apart := @__kayo_fn_apart_fuel
def __kayo_fn_apart (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Bool := __kayo_fn_apart_fuel defaultFuel th a b
def __kayo_fn_colls_apart_fuel (fuel : Nat) (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_apart_step fuel (.call_colls_apart th c a b) with
  | .ret_colls_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_colls_apart := @__kayo_fn_colls_apart_fuel
def __kayo_fn_colls_apart (th : Theory) (c : Coll) (a : KorePattern) (b : KorePattern) : Outcome Bool := __kayo_fn_colls_apart_fuel defaultFuel th c a b
def __kayo_fn_decomposes_fuel (fuel : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_apart_step fuel (.call_decomposes th f xs ys) with
  | .ret_decomposes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_decomposes := @__kayo_fn_decomposes_fuel
def __kayo_fn_decomposes (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := __kayo_fn_decomposes_fuel defaultFuel th f xs ys
def __kayo_fn_element_apart_fuel (fuel : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_apart_step fuel (.call_element_apart th x y) with
  | .ret_element_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_element_apart := @__kayo_fn_element_apart_fuel
def __kayo_fn_element_apart (th : Theory) (x : KorePattern) (y : KorePattern) : Outcome Bool := __kayo_fn_element_apart_fuel defaultFuel th x y
def __kayo_fn_fixed_apart_fuel (fuel : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_apart_step fuel (.call_fixed_apart th f xs ys) with
  | .ret_fixed_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fixed_apart := @__kayo_fn_fixed_apart_fuel
def __kayo_fn_fixed_apart (th : Theory) (f : String) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := __kayo_fn_fixed_apart_fuel defaultFuel th f xs ys
def __kayo_fn_idem_apart_fuel (fuel : Nat) (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_apart_step fuel (.call_idem_apart th f xs b) with
  | .ret_idem_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_idem_apart := @__kayo_fn_idem_apart_fuel
def __kayo_fn_idem_apart (th : Theory) (f : String) (xs : (List KorePattern)) (b : KorePattern) : Outcome Bool := __kayo_fn_idem_apart_fuel defaultFuel th f xs b
def __kayo_fn_overload_apart_fuel (fuel : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_apart_step fuel (.call_overload_apart th f fs xs g gs ys) with
  | .ret_overload_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_overload_apart := @__kayo_fn_overload_apart_fuel
def __kayo_fn_overload_apart (th : Theory) (f : String) (fs : (List KoreSort)) (xs : (List KorePattern)) (g : String) (gs : (List KoreSort)) (ys : (List KorePattern)) : Outcome Bool := __kayo_fn_overload_apart_fuel defaultFuel th f fs xs g gs ys
def __kayo_fn_pairwise_apart_fuel (fuel : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_apart_step fuel (.call_pairwise_apart th xs ys) with
  | .ret_pairwise_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pairwise_apart := @__kayo_fn_pairwise_apart_fuel
def __kayo_fn_pairwise_apart (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := __kayo_fn_pairwise_apart_fuel defaultFuel th xs ys
def __kayo_fn_pairwise_element_apart_fuel (fuel : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_apart_step fuel (.call_pairwise_element_apart th xs ys) with
  | .ret_pairwise_element_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pairwise_element_apart := @__kayo_fn_pairwise_element_apart_fuel
def __kayo_fn_pairwise_element_apart (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := __kayo_fn_pairwise_element_apart_fuel defaultFuel th xs ys
def __kayo_fn_raised_apart_fuel (fuel : Nat) (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_apart_step fuel (.call_raised_apart th q f xs g ys) with
  | .ret_raised_apart v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_raised_apart := @__kayo_fn_raised_apart_fuel
def __kayo_fn_raised_apart (th : Theory) (q : String) (f : String) (xs : (List KorePattern)) (g : String) (ys : (List KorePattern)) : Outcome Bool := __kayo_fn_raised_apart_fuel defaultFuel th q f xs g ys
end
@[expose] def __kayo_fn_canon_dv (th : Theory) (s : KoreSort) (raw : String) : Outcome String :=
  ((let __k_scrut_0 := (__kayo_fn_dv_domain th s); (match __k_scrut_0 with | (Option.some d) => (if (d == "INT.Int") then (do let __k_scrut_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_int_literal __k_arg_1)); (match __k_scrut_2 with | (Option.some n) => (pure (__kayo_fn_dv_quoted (toString (n : Int)))) | Option.none => (pure raw))) else (if (d == "BOOL.Bool") then (do let __k_scrut_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); pure (__kayo_fn_bool_literal __k_arg_3)); (match __k_scrut_4 with | (Option.some b) => (pure (__kayo_fn_dv_quoted (__kayo_fn_bool_text b))) | Option.none => (pure raw))) else (pure raw))) | Option.none => (pure raw))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] section
inductive kayo_canonIn where
  | call_canon (th : Theory) (p : KorePattern)
inductive kayo_canonOut where
  | ret_canon : KorePattern → kayo_canonOut
abbrev __kayo_req_canon {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_canonIn kayo_canonOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_canon th p)) fun
    | .ret_canon v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_canon (th : Theory) (p : KorePattern) : KayoBody kayo_canonIn kayo_canonOut Empty KorePattern :=
  (match p with | (KorePattern.Dv s raw) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_canon_dv th s raw)); pure (KorePattern.Dv s __k_ca_0)) | _ => (do let __k_arg_5 ← (do let __k_fl_1 ← (pure (__kayo_fn_direct_children p)); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_4 ← ((__kayo_req_canon th x)); pure (Option.some __k_item_4))))); pure (__kayo_fn_with_children p __k_arg_5)))
def kayo_canon_body : kayo_canonIn → KayoBody kayo_canonIn kayo_canonOut Empty kayo_canonOut
  | .call_canon th p => do let v ← __kayo_body_canon th p; pure (.ret_canon v)
def kayo_canon_step (r : kayo_canonIn → Outcome kayo_canonOut) (s : kayo_canonIn) := (kayo_canon_body s).run r
theorem kayo_canon_fuel_mono : FuelMono (runFuel kayo_canon_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_canon_body)
def __kayo_fn_canon_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_canon_step fuel (.call_canon th p) with
  | .ret_canon v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_canon := @__kayo_fn_canon_fuel
def __kayo_fn_canon (th : Theory) (p : KorePattern) : Outcome KorePattern := __kayo_fn_canon_fuel defaultFuel th p
end
def __kayo_fn_commuting_hook (h : String) : Bool :=
  (__kayo_fn_has ["INT.add", "INT.mul", "INT.and", "INT.or", "INT.xor", "INT.min", "INT.max", "INT.eq", "INT.ne"] h)
def __kayo_fn_inner_law (th : Theory) (f : String) (p : KorePattern) : Outcome Bool :=
  ((do let __k_scrut_1 ← (do let __k_t1_0 ← (KayoBody.lift (__kayo_fn_result_in (th).syms p)); pure (__k_t1_0, (__kayo_fn_sorts_of (th).syms f))); (match __k_scrut_1 with | ((Option.some s), (a :: _)) => (pure (s == a)) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_one_valueIn where
  | call_one_value (th : Theory) (p : KorePattern)
inductive kayo_one_valueOut where
  | ret_one_value : Bool → kayo_one_valueOut
abbrev __kayo_req_one_value {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_one_valueIn kayo_one_valueOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_one_value th p)) fun
    | .ret_one_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_one_value (th : Theory) (p : KorePattern) : KayoBody kayo_one_valueIn kayo_one_valueOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); if __k_sc_0 then pure true else (pure (KayoSet.contains (th).total f))); if __k_sc_1 then pure true else (if (!(KayoSet.contains (th).funcs f)) then (pure ((__kayo_fn_reading th "constructor-term-value-count") == (Option.some "one-value"))) else pure false)); if __k_sc_2 then (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun acc x => (if acc then ((__kayo_req_one_value th x)) else pure false)) __k_fi_4) else pure false) | (KorePattern.Dv _ _) => (pure true) | (KorePattern.ElemVar (KoreElemVar.ElemVar n _)) => (pure (__kayo_fn_marked_name n)) | _ => (pure false))
def kayo_one_value_body : kayo_one_valueIn → KayoBody kayo_one_valueIn kayo_one_valueOut Empty kayo_one_valueOut
  | .call_one_value th p => do let v ← __kayo_body_one_value th p; pure (.ret_one_value v)
def kayo_one_value_step (r : kayo_one_valueIn → Outcome kayo_one_valueOut) (s : kayo_one_valueIn) := (kayo_one_value_body s).run r
theorem kayo_one_value_fuel_mono : FuelMono (runFuel kayo_one_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_one_value_body)
def __kayo_fn_one_value_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_one_value_step fuel (.call_one_value th p) with
  | .ret_one_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_one_value := @__kayo_fn_one_value_fuel
def __kayo_fn_one_value (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_one_value_fuel defaultFuel th p
end
@[expose] def __kayo_fn_int_cmp (a : Int) (b : Int) : Int :=
  (if (decide (a < b)) then (((0 : Int) : Int) - (1 : Int)) else (if (decide (a > b)) then (1 : Int) else (0 : Int)))
@[expose] def __kayo_checked_int_cmp (a : Int) (b : Int) : KayoRes Int :=
  (if (decide (a < b)) then (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) else (if (decide (a > b)) then (pure (1 : Int)) else (pure (0 : Int))))
@[expose] section
inductive kayo_codes_cmpIn where
  | call_codes_cmp (a : (List Int)) (b : (List Int))
inductive kayo_codes_cmpOut where
  | ret_codes_cmp : Int → kayo_codes_cmpOut
abbrev __kayo_req_codes_cmp {ε : Type} (a : (List Int)) (b : (List Int)) : KayoBody kayo_codes_cmpIn kayo_codes_cmpOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_codes_cmp a b)) fun
    | .ret_codes_cmp v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_codes_cmp (a : (List Int)) (b : (List Int)) : KayoBody kayo_codes_cmpIn kayo_codes_cmpOut Empty Int :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ([], []) => (pure (0 : Int)) | ([], _) => (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) | (_, []) => (pure (1 : Int)) | ((x :: xs), (y :: ys)) => (if (x == y) then ((__kayo_req_codes_cmp xs ys)) else (KayoLift.kLift (__kayo_checked_int_cmp x y)))))
def kayo_codes_cmp_body : kayo_codes_cmpIn → KayoBody kayo_codes_cmpIn kayo_codes_cmpOut Empty kayo_codes_cmpOut
  | .call_codes_cmp a b => do let v ← __kayo_body_codes_cmp a b; pure (.ret_codes_cmp v)
def kayo_codes_cmp_step (r : kayo_codes_cmpIn → Outcome kayo_codes_cmpOut) (s : kayo_codes_cmpIn) := (kayo_codes_cmp_body s).run r
theorem kayo_codes_cmp_fuel_mono : FuelMono (runFuel kayo_codes_cmp_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_codes_cmp_body)
def __kayo_fn_codes_cmp_fuel (fuel : Nat) (a : (List Int)) (b : (List Int)) : Outcome Int := do
  match ← runFuel kayo_codes_cmp_step fuel (.call_codes_cmp a b) with
  | .ret_codes_cmp v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_codes_cmp := @__kayo_fn_codes_cmp_fuel
def __kayo_fn_codes_cmp (a : (List Int)) (b : (List Int)) : Outcome Int := __kayo_fn_codes_cmp_fuel defaultFuel a b
end
@[expose] def __kayo_fn_then (c : Int) (next : Int) : Int :=
  (if (c != (0 : Int)) then c else next)
@[expose] def __kayo_fn_str_cmp (a : String) (b : String) : Outcome Int :=
  ((if (a == b) then (pure (0 : Int)) else (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_str_lt a b)); if __k_if_0 then (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) else (pure (1 : Int)))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] section
inductive kayo_sort_cmpIn where
  | call_sort_cmp (a : KoreSort) (b : KoreSort)
  | call_sorts_cmp (xs : (List KoreSort)) (ys : (List KoreSort))
inductive kayo_sort_cmpOut where
  | ret_sort_cmp : Int → kayo_sort_cmpOut
  | ret_sorts_cmp : Int → kayo_sort_cmpOut
abbrev __kayo_req_sort_cmp {ε : Type} (a : KoreSort) (b : KoreSort) : KayoBody kayo_sort_cmpIn kayo_sort_cmpOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_sort_cmp a b)) fun
    | .ret_sort_cmp v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_sorts_cmp {ε : Type} (xs : (List KoreSort)) (ys : (List KoreSort)) : KayoBody kayo_sort_cmpIn kayo_sort_cmpOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_sorts_cmp xs ys)) fun
    | .ret_sorts_cmp v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_sort_cmp (a : KoreSort) (b : KoreSort) : KayoBody kayo_sort_cmpIn kayo_sort_cmpOut Empty Int :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KoreSort.Var x), (KoreSort.Var y)) => (KayoBody.lift (__kayo_fn_str_cmp x y)) | ((KoreSort.Var _), (KoreSort.App _ _)) => (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) | ((KoreSort.App _ _), (KoreSort.Var _)) => (pure (1 : Int)) | ((KoreSort.App x xs), (KoreSort.App y ys)) => (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_str_cmp x y)); let __k_arg_2 ← ((__kayo_req_sorts_cmp xs ys)); pure (__kayo_fn_then __k_arg_1 __k_arg_2))))
def __kayo_body_sorts_cmp (xs : (List KoreSort)) (ys : (List KoreSort)) : KayoBody kayo_sort_cmpIn kayo_sort_cmpOut Empty Int :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ([], []) => (pure (0 : Int)) | ([], _) => (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) | (_, []) => (pure (1 : Int)) | ((x :: xr), (y :: yr)) => (do let __k_arg_1 ← ((__kayo_req_sort_cmp x y)); let __k_arg_2 ← ((__kayo_req_sorts_cmp xr yr)); pure (__kayo_fn_then __k_arg_1 __k_arg_2))))
def kayo_sort_cmp_body : kayo_sort_cmpIn → KayoBody kayo_sort_cmpIn kayo_sort_cmpOut Empty kayo_sort_cmpOut
  | .call_sort_cmp a b => do let v ← __kayo_body_sort_cmp a b; pure (.ret_sort_cmp v)
  | .call_sorts_cmp xs ys => do let v ← __kayo_body_sorts_cmp xs ys; pure (.ret_sorts_cmp v)
def kayo_sort_cmp_step (r : kayo_sort_cmpIn → Outcome kayo_sort_cmpOut) (s : kayo_sort_cmpIn) := (kayo_sort_cmp_body s).run r
theorem kayo_sort_cmp_fuel_mono : FuelMono (runFuel kayo_sort_cmp_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_sort_cmp_body)
theorem kayo_sort_cmp_step_eq (__r : kayo_sort_cmpIn → Outcome kayo_sort_cmpOut) (a : KoreSort) (b : KoreSort) :
    kayo_sort_cmp_step __r (.call_sort_cmp a b) =
      KayoProg.run (do let v ← __kayo_body_sort_cmp a b; pure (.ret_sort_cmp v)) __r := rfl
abbrev kayo_sorts_cmpIn := kayo_sort_cmpIn
abbrev kayo_sorts_cmpOut := kayo_sort_cmpOut
abbrev kayo_sorts_cmp_step := kayo_sort_cmp_step
theorem kayo_sorts_cmp_fuel_mono : FuelMono (runFuel kayo_sorts_cmp_step) := kayo_sort_cmp_fuel_mono
theorem kayo_sorts_cmp_step_eq (__r : kayo_sort_cmpIn → Outcome kayo_sort_cmpOut) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    kayo_sorts_cmp_step __r (.call_sorts_cmp xs ys) =
      KayoProg.run (do let v ← __kayo_body_sorts_cmp xs ys; pure (.ret_sorts_cmp v)) __r := rfl
def __kayo_fn_sort_cmp_fuel (fuel : Nat) (a : KoreSort) (b : KoreSort) : Outcome Int := do
  match ← runFuel kayo_sort_cmp_step fuel (.call_sort_cmp a b) with
  | .ret_sort_cmp v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sort_cmp := @__kayo_fn_sort_cmp_fuel
def __kayo_fn_sort_cmp (a : KoreSort) (b : KoreSort) : Outcome Int := __kayo_fn_sort_cmp_fuel defaultFuel a b
def __kayo_fn_sorts_cmp_fuel (fuel : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) : Outcome Int := do
  match ← runFuel kayo_sort_cmp_step fuel (.call_sorts_cmp xs ys) with
  | .ret_sorts_cmp v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sorts_cmp := @__kayo_fn_sorts_cmp_fuel
def __kayo_fn_sorts_cmp (xs : (List KoreSort)) (ys : (List KoreSort)) : Outcome Int := __kayo_fn_sorts_cmp_fuel defaultFuel xs ys
end
def __kayo_fn_var_cmp (n : String) (s : KoreSort) (m : String) (t : KoreSort) : Outcome Int :=
  ((do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_str_cmp n m)); let __k_arg_1 ← (KayoBody.lift (__kayo_fn_sort_cmp s t)); pure (__kayo_fn_then __k_arg_0 __k_arg_1)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_fields_cmp (a : KorePattern) (b : KorePattern) : Outcome Int :=
  ((let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App f ss _)), (KorePattern.App (KoreApp.App g ts _))) => (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_str_cmp f g)); let __k_arg_2 ← (KayoBody.lift (__kayo_fn_sorts_cmp ss ts)); pure (__kayo_fn_then __k_arg_1 __k_arg_2)) | ((KorePattern.StrLit x), (KorePattern.StrLit y)) => (KayoBody.lift (__kayo_fn_str_cmp x y)) | ((KorePattern.ElemVar (KoreElemVar.ElemVar n s)), (KorePattern.ElemVar (KoreElemVar.ElemVar m t))) => (KayoBody.lift (__kayo_fn_var_cmp n s m t)) | ((KorePattern.SetVar (KoreSetVar.SetVar n s)), (KorePattern.SetVar (KoreSetVar.SetVar m t))) => (KayoBody.lift (__kayo_fn_var_cmp n s m t)) | ((KorePattern.Dv s x), (KorePattern.Dv t y)) => (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_sort_cmp s t)); let __k_arg_6 ← (if (x == y) then (pure (0 : Int)) else (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_lit_codes x)); let __k_arg_5 ← (KayoBody.lift (__kayo_fn_lit_codes y)); KayoBody.lift (__kayo_fn_codes_cmp __k_arg_4 __k_arg_5))); pure (__kayo_fn_then __k_arg_3 __k_arg_6)) | ((KorePattern.Exists s (KoreElemVar.ElemVar n u) _), (KorePattern.Exists t (KoreElemVar.ElemVar m v) _)) => (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_sort_cmp s t)); let __k_arg_8 ← (KayoBody.lift (__kayo_fn_var_cmp n u m v)); pure (__kayo_fn_then __k_arg_7 __k_arg_8)) | ((KorePattern.Forall s (KoreElemVar.ElemVar n u) _), (KorePattern.Forall t (KoreElemVar.ElemVar m v) _)) => (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_sort_cmp s t)); let __k_arg_10 ← (KayoBody.lift (__kayo_fn_var_cmp n u m v)); pure (__kayo_fn_then __k_arg_9 __k_arg_10)) | ((KorePattern.Mu (KoreSetVar.SetVar n u) _), (KorePattern.Mu (KoreSetVar.SetVar m v) _)) => (KayoBody.lift (__kayo_fn_var_cmp n u m v)) | ((KorePattern.Nu (KoreSetVar.SetVar n u) _), (KorePattern.Nu (KoreSetVar.SetVar m v) _)) => (KayoBody.lift (__kayo_fn_var_cmp n u m v)) | _ => (KayoBody.lift (__kayo_fn_sorts_cmp (__kayo_fn_local_sorts a) (__kayo_fn_local_sorts b))))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_rank (p : KorePattern) : Int :=
  (match p with | (KorePattern.StrLit _) => (0 : Int) | (KorePattern.ElemVar _) => (1 : Int) | (KorePattern.SetVar _) => (2 : Int) | (KorePattern.App _) => (3 : Int) | (KorePattern.Top _) => (4 : Int) | (KorePattern.Bottom _) => (5 : Int) | (KorePattern.And _ _) => (6 : Int) | (KorePattern.Or _ _) => (7 : Int) | (KorePattern.Not _ _) => (8 : Int) | (KorePattern.Next _ _) => (9 : Int) | (KorePattern.Implies _ _ _) => (10 : Int) | (KorePattern.Iff _ _ _) => (11 : Int) | (KorePattern.Rewrites _ _ _) => (12 : Int) | (KorePattern.Exists _ _ _) => (13 : Int) | (KorePattern.Forall _ _ _) => (14 : Int) | (KorePattern.Mu _ _) => (15 : Int) | (KorePattern.Nu _ _) => (16 : Int) | (KorePattern.Ceil _ _ _) => (17 : Int) | (KorePattern.Floor _ _ _) => (18 : Int) | (KorePattern.Equals _ _ _ _) => (19 : Int) | (KorePattern.In _ _ _ _) => (20 : Int) | (KorePattern.Dv _ _) => (21 : Int) | _ => (22 : Int))
@[expose] section
inductive kayo_kids_cmpIn where
  | call_kids_cmp (xs : (List KorePattern)) (ys : (List KorePattern))
  | call_pat_cmp (a : KorePattern) (b : KorePattern)
inductive kayo_kids_cmpOut where
  | ret_kids_cmp : Int → kayo_kids_cmpOut
  | ret_pat_cmp : Int → kayo_kids_cmpOut
abbrev __kayo_req_kids_cmp {ε : Type} (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_kids_cmpIn kayo_kids_cmpOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_kids_cmp xs ys)) fun
    | .ret_kids_cmp v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_pat_cmp {ε : Type} (a : KorePattern) (b : KorePattern) : KayoBody kayo_kids_cmpIn kayo_kids_cmpOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_pat_cmp a b)) fun
    | .ret_pat_cmp v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_kids_cmp (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_kids_cmpIn kayo_kids_cmpOut Empty Int :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ([], []) => (pure (0 : Int)) | ([], _) => (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) | (_, []) => (pure (1 : Int)) | ((x :: xr), (y :: yr)) => (do let __k_arg_1 ← ((__kayo_req_pat_cmp x y)); let __k_arg_2 ← ((__kayo_req_kids_cmp xr yr)); pure (__kayo_fn_then __k_arg_1 __k_arg_2))))
def __kayo_body_pat_cmp (a : KorePattern) (b : KorePattern) : KayoBody kayo_kids_cmpIn kayo_kids_cmpOut Empty Int :=
  (let ka := (__kayo_fn_direct_children a); (let kb := (__kayo_fn_direct_children b); (do let __k_arg_2 ← (KayoLift.kLift (__kayo_checked_int_cmp (__kayo_fn_rank a) (__kayo_fn_rank b))); let __k_arg_7 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_fields_cmp a b)); let __k_arg_6 ← (do let __k_arg_4 ← ((__kayo_req_kids_cmp ka kb)); let __k_arg_5 ← (KayoLift.kLift (__kayo_checked_int_cmp (Int.ofNat (UInt64.ofNat (ka).length).toNat) (Int.ofNat (UInt64.ofNat (kb).length).toNat))); pure (__kayo_fn_then __k_arg_4 __k_arg_5)); pure (__kayo_fn_then __k_arg_3 __k_arg_6)); pure (__kayo_fn_then __k_arg_2 __k_arg_7))))
def kayo_kids_cmp_body : kayo_kids_cmpIn → KayoBody kayo_kids_cmpIn kayo_kids_cmpOut Empty kayo_kids_cmpOut
  | .call_kids_cmp xs ys => do let v ← __kayo_body_kids_cmp xs ys; pure (.ret_kids_cmp v)
  | .call_pat_cmp a b => do let v ← __kayo_body_pat_cmp a b; pure (.ret_pat_cmp v)
def kayo_kids_cmp_step (r : kayo_kids_cmpIn → Outcome kayo_kids_cmpOut) (s : kayo_kids_cmpIn) := (kayo_kids_cmp_body s).run r
theorem kayo_kids_cmp_fuel_mono : FuelMono (runFuel kayo_kids_cmp_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_kids_cmp_body)
theorem kayo_kids_cmp_step_eq (__r : kayo_kids_cmpIn → Outcome kayo_kids_cmpOut) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    kayo_kids_cmp_step __r (.call_kids_cmp xs ys) =
      KayoProg.run (do let v ← __kayo_body_kids_cmp xs ys; pure (.ret_kids_cmp v)) __r := rfl
abbrev kayo_pat_cmpIn := kayo_kids_cmpIn
abbrev kayo_pat_cmpOut := kayo_kids_cmpOut
abbrev kayo_pat_cmp_step := kayo_kids_cmp_step
theorem kayo_pat_cmp_fuel_mono : FuelMono (runFuel kayo_pat_cmp_step) := kayo_kids_cmp_fuel_mono
theorem kayo_pat_cmp_step_eq (__r : kayo_kids_cmpIn → Outcome kayo_kids_cmpOut) (a : KorePattern) (b : KorePattern) :
    kayo_pat_cmp_step __r (.call_pat_cmp a b) =
      KayoProg.run (do let v ← __kayo_body_pat_cmp a b; pure (.ret_pat_cmp v)) __r := rfl
def __kayo_fn_kids_cmp_fuel (fuel : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Int := do
  match ← runFuel kayo_kids_cmp_step fuel (.call_kids_cmp xs ys) with
  | .ret_kids_cmp v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_kids_cmp := @__kayo_fn_kids_cmp_fuel
def __kayo_fn_kids_cmp (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Int := __kayo_fn_kids_cmp_fuel defaultFuel xs ys
def __kayo_fn_pat_cmp_fuel (fuel : Nat) (a : KorePattern) (b : KorePattern) : Outcome Int := do
  match ← runFuel kayo_kids_cmp_step fuel (.call_pat_cmp a b) with
  | .ret_pat_cmp v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pat_cmp := @__kayo_fn_pat_cmp_fuel
def __kayo_fn_pat_cmp (a : KorePattern) (b : KorePattern) : Outcome Int := __kayo_fn_pat_cmp_fuel defaultFuel a b
end
@[expose] def __kayo_fn_pat_lt (a : KorePattern) (b : KorePattern) : Outcome Bool :=
  ((do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_pat_cmp a b)); pure (decide (__k_cmp_0 < (0 : Int)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_insert_ordered (x : KorePattern) (xs : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_lv_9 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (([] : List KorePattern), (([] : List KorePattern), false))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let b := __k_p1_5; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (let a := __k_p1_7; (let done := __k_p2_8; (let y := __fold_elem; (do let __k_if_4 ← (if done then pure true else (KayoBody.lift (__kayo_fn_pat_lt x y))); if __k_if_4 then (pure (b, ((a ++ [y]), true))) else (pure ((b ++ [y]), (a, false)))))))))))) __k_fi_1); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let before := __k_p1_10; (let __k_p1_12 := (__k_p2_11).1; let __k_p2_13 := (__k_p2_11).2; (let after := __k_p1_12; (let placed := __k_p2_13; (if placed then (pure ((before ++ [x]) ++ after)) else (pure (before ++ [x]))))))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
@[expose] def __kayo_fn_sort_pats (xs : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc x => (KayoBody.lift (__kayo_fn_insert_ordered x acc))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
@[expose] section
inductive kayo_commutedIn where
  | call_commuted (th : Theory) (p : KorePattern)
inductive kayo_commutedOut where
  | ret_commuted : KorePattern → kayo_commutedOut
abbrev __kayo_req_commuted {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_commutedIn kayo_commutedOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_commuted th p)) fun
    | .ret_commuted v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_commuted (th : Theory) (p : KorePattern) : KayoBody kayo_commutedIn kayo_commutedOut Empty KorePattern :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_lv_4 ← (do let __k_fl_0 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_3 ← ((__kayo_req_commuted th x)); pure (Option.some __k_item_3))))); (let xs := __k_lv_4; (match xs with | (x :: [y]) => (do let __k_if_9 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (if (x == y) then (pure (KayoSet.contains (th).idems f)) else pure false); if __k_sc_5 then (KayoBody.lift (__kayo_fn_one_value th x)) else pure false); if __k_sc_6 then (do let __k_sc_7 ← (if (!(th).explicit) then pure true else (pure ((KayoMap.get (th).readings "functional-attribute-meaning") == (Option.some "functional-axiom")))); if __k_sc_7 then pure true else (match x with | (KorePattern.App (KoreApp.App h _ _)) => (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_one_value_names (th).sentences)); pure (__kayo_fn_has __k_arg_8 h)) | _ => (pure true))) else pure false); if __k_if_9 then (pure x) else (do let __k_ca_16 ← (do let __k_ca_15 ← (do let __k_if_14 ← (do let __k_sc_11 ← (do let __k_sc_10 ← (if (KayoSet.contains (th).comm_heads f) then (KayoBody.lift (__kayo_fn_one_value th p)) else pure false); if __k_sc_10 then (KayoBody.lift (__kayo_fn_inner_law th f p)) else pure false); if __k_sc_11 then pure true else (if (__kayo_fn_commuting_hook (KayoMap.getOr (th).hooks f "")) then (do let __k_fl_12 ← (pure (__kayo_fn_sorts_of (th).syms f)); let __k_fi_13 ← (pure true); __k_fl_12.foldlM (fun acc s => (if acc then (pure ((__kayo_fn_dv_domain th s) == (Option.some "INT.Int"))) else pure false)) __k_fi_13) else pure false)); if __k_if_14 then (KayoBody.lift (__kayo_fn_sort_pats xs)) else (pure xs)); pure (KoreApp.App f ss __k_ca_15)); pure (KorePattern.App __k_ca_16))) | _ => (do let __k_ca_23 ← (do let __k_ca_22 ← (do let __k_if_21 ← (do let __k_sc_18 ← (do let __k_sc_17 ← (if (KayoSet.contains (th).comm_heads f) then (KayoBody.lift (__kayo_fn_one_value th p)) else pure false); if __k_sc_17 then (KayoBody.lift (__kayo_fn_inner_law th f p)) else pure false); if __k_sc_18 then pure true else (if (__kayo_fn_commuting_hook (KayoMap.getOr (th).hooks f "")) then (do let __k_fl_19 ← (pure (__kayo_fn_sorts_of (th).syms f)); let __k_fi_20 ← (pure true); __k_fl_19.foldlM (fun acc s => (if acc then (pure ((__kayo_fn_dv_domain th s) == (Option.some "INT.Int"))) else pure false)) __k_fi_20) else pure false)); if __k_if_21 then (KayoBody.lift (__kayo_fn_sort_pats xs)) else (pure xs)); pure (KoreApp.App f ss __k_ca_22)); pure (KorePattern.App __k_ca_23))))) | _ => (KayoBody.lift (__kayo_fn_canon th p)))
def kayo_commuted_body : kayo_commutedIn → KayoBody kayo_commutedIn kayo_commutedOut Empty kayo_commutedOut
  | .call_commuted th p => do let v ← __kayo_body_commuted th p; pure (.ret_commuted v)
def kayo_commuted_step (r : kayo_commutedIn → Outcome kayo_commutedOut) (s : kayo_commutedIn) := (kayo_commuted_body s).run r
theorem kayo_commuted_fuel_mono : FuelMono (runFuel kayo_commuted_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_commuted_body)
def __kayo_fn_commuted_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_commuted_step fuel (.call_commuted th p) with
  | .ret_commuted v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_commuted := @__kayo_fn_commuted_fuel
def __kayo_fn_commuted (th : Theory) (p : KorePattern) : Outcome KorePattern := __kayo_fn_commuted_fuel defaultFuel th p
end
@[expose] section
inductive kayo_open_valuedIn where
  | call_open_valued (th : Theory) (p : KorePattern)
inductive kayo_open_valuedOut where
  | ret_open_valued : Bool → kayo_open_valuedOut
abbrev __kayo_req_open_valued {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_open_valuedIn kayo_open_valuedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_open_valued th p)) fun
    | .ret_open_valued v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_open_valued (th : Theory) (p : KorePattern) : KayoBody kayo_open_valuedIn kayo_open_valuedOut Empty Bool :=
  (match p with | (KorePattern.ElemVar _) => (pure true) | (KorePattern.Dv _ _) => (pure true) | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); if __k_sc_0 then pure true else (pure (KayoSet.contains (th).total f))); if __k_sc_1 then pure true else (if (!(KayoSet.contains (th).funcs f)) then (pure ((__kayo_fn_reading th "constructor-term-value-count") == (Option.some "one-value"))) else pure false)); if __k_sc_2 then (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun acc x => (if acc then ((__kayo_req_open_valued th x)) else pure false)) __k_fi_4) else pure false) | _ => (pure false))
def kayo_open_valued_body : kayo_open_valuedIn → KayoBody kayo_open_valuedIn kayo_open_valuedOut Empty kayo_open_valuedOut
  | .call_open_valued th p => do let v ← __kayo_body_open_valued th p; pure (.ret_open_valued v)
def kayo_open_valued_step (r : kayo_open_valuedIn → Outcome kayo_open_valuedOut) (s : kayo_open_valuedIn) := (kayo_open_valued_body s).run r
theorem kayo_open_valued_fuel_mono : FuelMono (runFuel kayo_open_valued_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_open_valued_body)
def __kayo_fn_open_valued_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_open_valued_step fuel (.call_open_valued th p) with
  | .ret_open_valued v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_open_valued := @__kayo_fn_open_valued_fuel
def __kayo_fn_open_valued (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_open_valued_fuel defaultFuel th p
end
@[expose] section
inductive kayo_risenIn where
  | call_risen (th : Theory) (p : KorePattern)
inductive kayo_risenOut where
  | ret_risen : KorePattern → kayo_risenOut
abbrev __kayo_req_risen {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_risenIn kayo_risenOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_risen th p)) fun
    | .ret_risen v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_risen (th : Theory) (p : KorePattern) : KayoBody kayo_risenIn kayo_risenOut Empty KorePattern :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_lv_4 ← (do let __k_fl_0 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_3 ← ((__kayo_req_risen th x)); pure (Option.some __k_item_3))))); (let xs := __k_lv_4; (let __k_scrut_5 := (KayoMap.getOr ((th).ovl).parents f ([] : List String)); (match __k_scrut_5 with | [q] => (if ((KayoMap.getOr ((th).ovl).parents q ([] : List String)) == ([] : List String)) then (do let __k_ca_7 ← (do let __k_ca_6 ← (KayoBody.lift (__kayo_fn_raised (__kayo_fn_sorts_of (th).syms f) (__kayo_fn_sorts_of (th).syms q) xs)); pure (KoreApp.App q ([] : List KoreSort) __k_ca_6)); pure (KorePattern.App __k_ca_7)) else (pure (KorePattern.App (KoreApp.App f ss xs)))) | _ => (pure (KorePattern.App (KoreApp.App f ss xs))))))) | _ => (pure p))
def kayo_risen_body : kayo_risenIn → KayoBody kayo_risenIn kayo_risenOut Empty kayo_risenOut
  | .call_risen th p => do let v ← __kayo_body_risen th p; pure (.ret_risen v)
def kayo_risen_step (r : kayo_risenIn → Outcome kayo_risenOut) (s : kayo_risenIn) := (kayo_risen_body s).run r
theorem kayo_risen_fuel_mono : FuelMono (runFuel kayo_risen_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_risen_body)
def __kayo_fn_risen_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_risen_step fuel (.call_risen th p) with
  | .ret_risen v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_risen := @__kayo_fn_risen_fuel
def __kayo_fn_risen (th : Theory) (p : KorePattern) : Outcome KorePattern := __kayo_fn_risen_fuel defaultFuel th p
end
def __kayo_fn_unit_singleton_sort (th : Theory) (s : KoreSort) : Outcome Bool :=
  ((let ctor_mode := (KayoMap.get (th).readings "constructor-attribute-meaning"); (let generated := ((KayoMap.get (th).readings "constructor-terms-finite") == (Option.some "generated")); (do let __k_sc_2 ← (if generated then (if (ctor_mode == (Option.some "constructors-unless-equated")) then pure true else (pure (ctor_mode == (Option.some "constructors-for-sort")))) else pure false); if __k_sc_2 then (match s with | (KoreSort.App sn []) => (do let __k_sc_14 ← (do let __k_sc_10 ← (if (!(__kayo_fn_token_values th s)) then (do let __k_nb_9 ← (do let __k_fl_3 ← (pure (th).subsorts); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let hi := __k_p2_8; (if b then pure true else (pure (hi == s)))))))) __k_fi_4); pure (!__k_nb_9)) else pure false); if __k_sc_10 then (do let __k_nb_13 ← (do let __k_fl_11 ← (pure (th).sentences); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun b x => (if b then pure true else (match x with | (KoreSentence.SymbolDecl _ _ (KoreSort.Var _) attrs) => (pure (__kayo_fn_bare attrs "constructor")) | _ => (pure false)))) __k_fi_12); pure (!__k_nb_13)) else pure false); if __k_sc_14 then (do let __k_lv_20 ← (do let __k_fl_15 ← (pure (th).sentences); kayoFilterMapGather (β := (String × ((List KoreSort) × (List KoreApp)))) __k_fl_15 (fun __fold_el_1 => (let y := __fold_el_1; (match y with | (KoreSentence.SymbolDecl (KoreHead.Head f []) args r dattrs) => (do let __k_if_19 ← (do let __k_sc_18 ← (if (r == s) then (pure (!(KayoSet.contains (th).funcs f))) else pure false); if __k_sc_18 then (pure (!(__kayo_fn_bare dattrs "sortInjection"))) else pure false); if __k_if_19 then (pure (Option.some (f, (args, dattrs)))) else (pure Option.none)) | _ => (pure Option.none))))); (let decls := __k_lv_20; (do let __k_lv_29 ← (if (decls != ([] : List (String × ((List KoreSort) × (List KoreApp))))) then (do let __k_fl_21 ← (pure decls); let __k_fi_22 ← (pure true); __k_fl_21.foldlM (fun __fold_acc __fold_elem => (let ok := __fold_acc; (do let __k_lv_24 ← (pure __fold_elem); (let __k_p1_25 := (__k_lv_24).1; let __k_p2_26 := (__k_lv_24).2; (let __k_p1_27 := (__k_p2_26).1; let __k_p2_28 := (__k_p2_26).2; (let dattrs := __k_p2_28; (if ok then (pure (__kayo_fn_bare dattrs "constructor")) else pure false))))))) __k_fi_22) else pure false); (let all_ctors := __k_lv_29; (do let __k_lv_37 ← (do let __k_fl_30 ← (pure decls); kayoFilterMapGather (β := (String × ((List KoreSort) × (List KoreApp)))) __k_fl_30 (fun __fold_el_4 => (do let __k_lv_32 ← (pure __fold_el_4); (let __k_p1_33 := (__k_lv_32).1; let __k_p2_34 := (__k_lv_32).2; (let __k_p1_35 := (__k_p2_34).1; let __k_p2_36 := (__k_p2_34).2; (let args := __k_p1_35; (pure (if (args == ([] : List KoreSort)) then Option.some __fold_el_4 else Option.none)))))))); (let nullaries := __k_lv_37; (do let __k_lv_45 ← (do let __k_fl_38 ← (pure decls); kayoFilterMapGather (β := (String × ((List KoreSort) × (List KoreApp)))) __k_fl_38 (fun __fold_el_6 => (do let __k_lv_40 ← (pure __fold_el_6); (let __k_p1_41 := (__k_lv_40).1; let __k_p2_42 := (__k_lv_40).2; (let __k_p1_43 := (__k_p2_42).1; let __k_p2_44 := (__k_p2_42).2; (let args := __k_p1_43; (pure (if (args != ([] : List KoreSort)) then Option.some __fold_el_6 else Option.none)))))))); (let others := __k_lv_45; (let __k_scrut_46 := (all_ctors, (nullaries, others)); (match __k_scrut_46 with | (true, ([(e, ([], _))], (_ :: _))) => (do let __k_sc_47 ← (KayoBody.lift (__kayo_fn_one_value th (KorePattern.App (KoreApp.App e ([] : List KoreSort) ([] : List KorePattern))))); if __k_sc_47 then (do let __k_fl_48 ← (pure others); let __k_fi_49 ← (pure true); __k_fl_48.foldlM (fun __fold_acc __fold_elem => (let ok := __fold_acc; (do let __k_lv_51 ← (pure __fold_elem); (let __k_p1_53 := (__k_lv_51).1; let __k_p2_54 := (__k_lv_51).2; (let c := __k_p1_53; (let __k_p1_55 := (__k_p2_54).1; let __k_p2_56 := (__k_p2_54).2; (let args := __k_p1_55; (do let __k_sc_52 ← (if ok then (pure (args == [s, s])) else pure false); if __k_sc_52 then (pure ((KayoMap.get (th).units c) == (Option.some e))) else pure false)))))))) __k_fi_49) else pure false) | _ => (pure false))))))))))) else pure false) | _ => (pure false)) else pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_same_value (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome (Option Bool) :=
  ((do let __k_if_8 ← (do let __k_sc_2 ← (if (a == b) then pure true else (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_canon th a)); let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_canon th b)); pure (__k_cmp_0 == __k_cmp_1))); if __k_sc_2 then pure true else (do let __k_sc_3 ← (if ((th).ovl).on then (pure (__kayo_fn_covered_equal th)) else pure false); if __k_sc_3 then (do let __k_cmp_5 ← (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_risen th a)); KayoBody.lift (__kayo_fn_canon th __k_arg_4)); let __k_cmp_7 ← (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_risen th b)); KayoBody.lift (__kayo_fn_canon th __k_arg_6)); pure (__k_cmp_5 == __k_cmp_7)) else pure false)); if __k_if_8 then (pure (Option.some true)) else (do let __k_if_9 ← (KayoBody.lift (__kayo_fn_apart th a b)); if __k_if_9 then (pure (Option.some false)) else (do let __k_if_12 ← (do let __k_cmp_10 ← (KayoBody.lift (__kayo_fn_commuted th a)); let __k_cmp_11 ← (KayoBody.lift (__kayo_fn_commuted th b)); pure (__k_cmp_10 == __k_cmp_11)); if __k_if_12 then (pure (Option.some true)) else (do let __k_scrut_15 ← (do let __k_t1_13 ← (KayoBody.lift (__kayo_fn_result_in (th).syms a)); let __k_t2_14 ← (KayoBody.lift (__kayo_fn_result_in (th).syms b)); pure (__k_t1_13, __k_t2_14)); (match __k_scrut_15 with | ((Option.some sa), (Option.some sb)) => (do let __k_if_18 ← (do let __k_sc_17 ← (do let __k_sc_16 ← (if (sa == sb) then (KayoBody.lift (__kayo_fn_open_valued th a)) else pure false); if __k_sc_16 then (KayoBody.lift (__kayo_fn_open_valued th b)) else pure false); if __k_sc_17 then (KayoBody.lift (__kayo_fn_unit_singleton_sort th sa)) else pure false); if __k_if_18 then (pure (Option.some true)) else (pure Option.none)) | _ => (pure Option.none)))))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
@[expose] section
inductive kayo_is_valueIn where
  | call_is_value (th : Theory) (p : KorePattern)
inductive kayo_is_valueOut where
  | ret_is_value : Bool → kayo_is_valueOut
abbrev __kayo_req_is_value {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_is_valueIn kayo_is_valueOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_is_value th p)) fun
    | .ret_is_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_is_value (th : Theory) (p : KorePattern) : KayoBody kayo_is_valueIn kayo_is_valueOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_lv_1 ← (let __k_scrut_0 := (KayoMap.get (th).hooks f); (match __k_scrut_0 with | (Option.some h) => (pure (__kayo_fn_is_coll_ctor h)) | Option.none => (pure (!(KayoSet.contains (th).funcs f))))); (let ctor := __k_lv_1; (if ctor then (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then ((__kayo_req_is_value th x)) else pure false)) __k_fi_3) else pure false))) | (KorePattern.Dv _ _) => (pure true) | _ => (pure false))
def kayo_is_value_body : kayo_is_valueIn → KayoBody kayo_is_valueIn kayo_is_valueOut Empty kayo_is_valueOut
  | .call_is_value th p => do let v ← __kayo_body_is_value th p; pure (.ret_is_value v)
def kayo_is_value_step (r : kayo_is_valueIn → Outcome kayo_is_valueOut) (s : kayo_is_valueIn) := (kayo_is_value_body s).run r
theorem kayo_is_value_fuel_mono : FuelMono (runFuel kayo_is_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_is_value_body)
def __kayo_fn_is_value_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_is_value_step fuel (.call_is_value th p) with
  | .ret_is_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_is_value := @__kayo_fn_is_value_fuel
def __kayo_fn_is_value (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_is_value_fuel defaultFuel th p
end
@[expose] section
inductive kayo_surely_valuedIn where
  | call_surely_valued (th : Theory) (p : KorePattern)
inductive kayo_surely_valuedOut where
  | ret_surely_valued : Bool → kayo_surely_valuedOut
abbrev __kayo_req_surely_valued {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_surely_valuedIn kayo_surely_valuedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_surely_valued th p)) fun
    | .ret_surely_valued v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_surely_valued (th : Theory) (p : KorePattern) : KayoBody kayo_surely_valuedIn kayo_surely_valuedOut Empty Bool :=
  (match p with | (KorePattern.Dv s _) => (let __k_scrut_0 := (__kayo_fn_dv_domain th s); (match __k_scrut_0 with | (Option.some d) => (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (d == "INT.Int") then pure true else (pure (d == "BOOL.Bool"))); if __k_sc_1 then pure true else (pure (d == "STRING.String"))); if __k_sc_2 then pure true else (pure (d == "BYTES.Bytes"))); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_held th p)); pure (!__k_nb_4)) else pure false) | Option.none => (pure true))) | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_sc_7 ← (do let __k_sc_5 ← (KayoBody.lift (__kayo_fn_is_value th p)); if __k_sc_5 then (do let __k_nb_6 ← (if (f == "inj") then (match ss with | (a :: [b]) => (pure (a == b)) | _ => (pure true)) else pure false); pure (!__k_nb_6)) else pure false); if __k_sc_7 then (do let __k_fl_8 ← (pure ps); let __k_fi_9 ← (pure true); __k_fl_8.foldlM (fun acc x => (if acc then ((__kayo_req_surely_valued th x)) else pure false)) __k_fi_9) else pure false) | _ => (pure false))
def kayo_surely_valued_body : kayo_surely_valuedIn → KayoBody kayo_surely_valuedIn kayo_surely_valuedOut Empty kayo_surely_valuedOut
  | .call_surely_valued th p => do let v ← __kayo_body_surely_valued th p; pure (.ret_surely_valued v)
def kayo_surely_valued_step (r : kayo_surely_valuedIn → Outcome kayo_surely_valuedOut) (s : kayo_surely_valuedIn) := (kayo_surely_valued_body s).run r
theorem kayo_surely_valued_fuel_mono : FuelMono (runFuel kayo_surely_valued_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_surely_valued_body)
def __kayo_fn_surely_valued_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_surely_valued_step fuel (.call_surely_valued th p) with
  | .ret_surely_valued v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_surely_valued := @__kayo_fn_surely_valued_fuel
def __kayo_fn_surely_valued (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_surely_valued_fuel defaultFuel th p
end
@[expose] def __kayo_fn_one_way_head (th : Theory) (f : String) (fs : (List KoreSort)) : Outcome Bool :=
  ((do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_e_0 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (KayoSet.contains (th).injective __k_e_0)); if __k_sc_1 then pure true else (if (__kayo_fn_ctors_rigid th) then (pure (KayoSet.contains (th).ctors f)) else pure false)); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_linked_cast th f fs))); if __k_sc_3 then pure true else (let __k_scrut_4 := (KayoMap.get (th).hooks f); (match __k_scrut_4 with | (Option.some h) => (pure (__kayo_fn_is_coll_ctor h)) | Option.none => (pure false)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_holds_arrayIn where
  | call_holds_array (th : Theory) (p : KorePattern)
inductive kayo_holds_arrayOut where
  | ret_holds_array : Bool → kayo_holds_arrayOut
abbrev __kayo_req_holds_array {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_holds_arrayIn kayo_holds_arrayOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_holds_array th p)) fun
    | .ret_holds_array v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_holds_array (th : Theory) (p : KorePattern) : KayoBody kayo_holds_arrayIn kayo_holds_arrayOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ xs)) => (if (__kayo_fn_array_ctor th f) then pure true else (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_holds_array th x)))) __k_fi_1)) | _ => (pure false))
def kayo_holds_array_body : kayo_holds_arrayIn → KayoBody kayo_holds_arrayIn kayo_holds_arrayOut Empty kayo_holds_arrayOut
  | .call_holds_array th p => do let v ← __kayo_body_holds_array th p; pure (.ret_holds_array v)
def kayo_holds_array_step (r : kayo_holds_arrayIn → Outcome kayo_holds_arrayOut) (s : kayo_holds_arrayIn) := (kayo_holds_array_body s).run r
theorem kayo_holds_array_fuel_mono : FuelMono (runFuel kayo_holds_array_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_holds_array_body)
def __kayo_fn_holds_array_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_holds_array_step fuel (.call_holds_array th p) with
  | .ret_holds_array v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_array := @__kayo_fn_holds_array_fuel
def __kayo_fn_holds_array (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_holds_array_fuel defaultFuel th p
end
@[expose] def __kayo_fn_uncovered_unstated (th : Theory) : Bool :=
  Id.run ((let r := (KayoMap.get (th).readings "overload-uncovered-arguments"); (if (r == (Option.some "overload-equal-covered-only")) then pure true else (pure (r == (Option.some "as-written"))))) : Id Bool)
@[expose] def __kayo_fn_with_anywhere (th : Theory) : Theory :=
  Id.run ((if ((KayoMap.get (th).readings "kore-anywhere-apart") == (Option.some "congruence-apart")) then (do let __k_sf_2 ← (do let __k_fl_0 ← (pure ((th).anywhere).apart); let __k_fi_1 ← (pure (th).apart); __k_fl_0.foldlM (fun acc k => (pure (KayoSet.insert acc k))) __k_fi_1); pure ({ th with apart := __k_sf_2 } : Theory)) else (pure th)) : Id Theory)

end KayoSpec
