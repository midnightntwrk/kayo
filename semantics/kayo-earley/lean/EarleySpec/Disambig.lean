module
public import EarleySpec.DisambigDecls
public import EarleySpec.DisambigCmp
public import EarleySpec.DisambigCanon
public import EarleySpec.Types
public import EarleySpec.Ast

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
@[expose] def __kayo_fn_alt_is_better (pref1 : Int) (cost1 : Int) (pref2 : Int) (cost2 : Int) : Bool :=
  Id.run ((if (decide (pref1 > pref2)) then pure true else (if (pref1 == pref2) then (pure (decide (cost1 < cost2))) else pure false)) : Id Bool)
@[expose] def __kayo_fn_flip_assoc (assoc : Int) : Int :=
  (if (assoc == (1 : Int)) then (2 : Int) else (if (assoc == (2 : Int)) then (1 : Int) else assoc))
@[expose] def __kayo_fn_flip_slot_pos (slot_pos : Int) : Int :=
  (if (slot_pos == (1 : Int)) then (2 : Int) else (if (slot_pos == (2 : Int)) then (1 : Int) else slot_pos))
@[expose] def __kayo_fn_assoc_rejects_self (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (child_id : Int) : Bool :=
  Id.run ((if (parent_id != child_id) then (pure false) else (if (parent_assoc == (1 : Int)) then (pure (slot_pos == (2 : Int))) else (if ((__kayo_fn_flip_assoc parent_assoc) == (1 : Int)) then (pure (slot_pos == (__kayo_fn_flip_slot_pos (2 : Int)))) else (if (parent_assoc == (3 : Int)) then (if (slot_pos == (1 : Int)) then pure true else (pure (slot_pos == (2 : Int)))) else (pure false))))) : Id Bool)
@[expose] def __kayo_fn_capped_add (a : Int) (b : Int) : Int :=
  Id.run ((do let __k_if_1 ← (do let __k_sc_0 ← (if (decide (a >= (1000000000 : Int))) then pure true else (pure (decide (b >= (1000000000 : Int))))); if __k_sc_0 then pure true else (pure (decide (((a : Int) + b) >= (1000000000 : Int))))); if __k_if_1 then (pure (1000000000 : Int)) else (pure ((a : Int) + b))) : Id Int)
@[expose] def __kayo_checked_capped_add (a : Int) (b : Int) : KayoRes Int :=
  (do let __k_if_2 ← (do let __k_sc_0 ← (if (decide (a >= (1000000000 : Int))) then pure true else (pure (decide (b >= (1000000000 : Int))))); if __k_sc_0 then pure true else (do let __k_cmp_1 ← (KayoLift.kLift (KayoInt.kAdd a b)); pure (decide (__k_cmp_1 >= (1000000000 : Int))))); if __k_if_2 then (pure (1000000000 : Int)) else (KayoLift.kLift (KayoInt.kAdd a b)))
@[expose] def __kayo_fn_capped_mul (a : Int) (b : Int) : Int :=
  Id.run ((do let __k_if_0 ← (if (a == (0 : Int)) then pure true else (pure (b == (0 : Int)))); if __k_if_0 then (pure (0 : Int)) else (do let __k_if_2 ← (do let __k_sc_1 ← (if (decide (a >= (1000000000 : Int))) then pure true else (pure (decide (b >= (1000000000 : Int))))); if __k_sc_1 then pure true else (pure (decide (((a : Int) * b) >= (1000000000 : Int))))); if __k_if_2 then (pure (1000000000 : Int)) else (pure ((a : Int) * b)))) : Id Int)
@[expose] def __kayo_checked_capped_mul (a : Int) (b : Int) : KayoRes Int :=
  (do let __k_if_0 ← (if (a == (0 : Int)) then pure true else (pure (b == (0 : Int)))); if __k_if_0 then (pure (0 : Int)) else (do let __k_if_3 ← (do let __k_sc_1 ← (if (decide (a >= (1000000000 : Int))) then pure true else (pure (decide (b >= (1000000000 : Int))))); if __k_sc_1 then pure true else (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kMul a b)); pure (decide (__k_cmp_2 >= (1000000000 : Int))))); if __k_if_3 then (pure (1000000000 : Int)) else (KayoLift.kLift (KayoInt.kMul a b))))
def __kayo_fn_merge_blocked (a : (List Int)) (b : (List Int)) : (List Int) :=
  Id.run ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure a); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet Int)); __k_fl_0.foldlM (fun s x => (pure (KayoSet.insert s x))) __k_fi_1); (let seen := __k_lv_2; (do let __k_lv_9 ← (do let __k_fl_3 ← (pure b); let __k_fi_4 ← (pure (a, seen)); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_5 ← (pure __fold_acc); (let __k_p1_7 := (__k_lv_5).1; let __k_p2_8 := (__k_lv_5).2; (let acc := __k_p1_7; (let s := __k_p2_8; (let x := __fold_elem; (if (KayoSet.contains s x) then (pure (acc, s)) else (pure ((acc ++ [x]), (KayoSet.insert s x)))))))))) __k_fi_4); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let res := __k_p1_10; (pure res)))))) : Id (List Int))
@[expose] def __kayo_fn_slot_position (is_bracket : Bool) (idx : Int) (rhs_len : Int) : Int :=
  Id.run ((if is_bracket then (pure (0 : Int)) else (do let __k_if_0 ← (if (rhs_len == (1 : Int)) then (pure (idx == (0 : Int))) else pure false); if __k_if_0 then (pure (3 : Int)) else (do let __k_if_1 ← (if (decide (rhs_len > (1 : Int))) then (pure (idx == (0 : Int))) else pure false); if __k_if_1 then (pure (1 : Int)) else (do let __k_if_2 ← (if (decide (rhs_len > (1 : Int))) then (pure (idx == ((rhs_len : Int) - (1 : Int)))) else pure false); if __k_if_2 then (pure (2 : Int)) else (pure (0 : Int)))))) : Id Int)
@[expose] def __kayo_checked_slot_position (is_bracket : Bool) (idx : Int) (rhs_len : Int) : KayoRes Int :=
  (if is_bracket then (pure (0 : Int)) else (do let __k_if_0 ← (if (rhs_len == (1 : Int)) then (pure (idx == (0 : Int))) else pure false); if __k_if_0 then (pure (3 : Int)) else (do let __k_if_1 ← (if (decide (rhs_len > (1 : Int))) then (pure (idx == (0 : Int))) else pure false); if __k_if_1 then (pure (1 : Int)) else (do let __k_if_3 ← (if (decide (rhs_len > (1 : Int))) then (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kSub rhs_len (1 : Int))); pure (idx == __k_cmp_2)) else pure false); if __k_if_3 then (pure (2 : Int)) else (pure (0 : Int))))))
@[expose] def __kayo_fn_pref_rank (prefer : Bool) (avoid : Bool) : Int :=
  Id.run ((do let __k_if_0 ← (if prefer then (pure (!avoid)) else pure false); if __k_if_0 then (pure (1 : Int)) else (do let __k_if_1 ← (if avoid then (pure (!prefer)) else pure false); if __k_if_1 then (pure (((0 : Int) : Int) - (1 : Int))) else (pure (0 : Int)))) : Id Int)
@[expose] def __kayo_checked_pref_rank (prefer : Bool) (avoid : Bool) : KayoRes Int :=
  (do let __k_if_0 ← (if prefer then (pure (!avoid)) else pure false); if __k_if_0 then (pure (1 : Int)) else (do let __k_if_1 ← (if avoid then (pure (!prefer)) else pure false); if __k_if_1 then (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) else (pure (0 : Int))))
@[expose] def __kayo_fn_is_prod_rejected (prio_set : (KayoSet (Int × Int))) (left_set : (KayoSet (Int × Int))) (right_set : (KayoSet (Int × Int))) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (child_id : Int) : Bool :=
  Id.run ((if (slot_pos == (0 : Int)) then (pure false) else (if (KayoSet.contains prio_set (parent_id, child_id)) then (pure true) else (do let __k_if_1 ← (do let __k_sc_0 ← (if (slot_pos == (1 : Int)) then pure true else (pure (slot_pos == (3 : Int)))); if __k_sc_0 then (pure (KayoSet.contains left_set (parent_id, child_id))) else pure false); if __k_if_1 then (pure true) else (do let __k_if_3 ← (do let __k_sc_2 ← (if (slot_pos == (2 : Int)) then pure true else (pure (slot_pos == (3 : Int)))); if __k_sc_2 then (pure (KayoSet.contains right_set (parent_id, child_id))) else pure false); if __k_if_3 then (pure true) else (pure (__kayo_fn_assoc_rejects_self parent_id parent_assoc slot_pos child_id)))))) : Id Bool)
@[expose] section
inductive kayo_unwind_prefixIn where
  | call_unwind_prefix (nodes : (List ForestNode)) (node_id : Int) (rem : Int)
inductive kayo_unwind_prefixOut where
  | ret_unwind_prefix : (List (List Int)) → kayo_unwind_prefixOut
abbrev __kayo_req_unwind_prefix {ε : Type} (nodes : (List ForestNode)) (node_id : Int) (rem : Int) : KayoBody kayo_unwind_prefixIn kayo_unwind_prefixOut ε (List (List Int)) :=
  KayoBody.bind (KayoBody.request (.call_unwind_prefix nodes node_id rem)) fun
    | .ret_unwind_prefix v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unwind_prefix (nodes : (List ForestNode)) (node_id : Int) (rem : Int) : KayoBody kayo_unwind_prefixIn kayo_unwind_prefixOut Empty (List (List Int)) :=
  (if (decide (rem <= (0 : Int))) then (pure [([] : List Int)]) else (if (rem == (1 : Int)) then (pure [[node_id]]) else (do let __k_lv_3 ← (do let __k_d_2 ← (do let __k_ca_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); let __k_ca_1 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (ForestNode.Tok __k_ca_0 __k_ca_1)); pure (kayoListGetOr nodes (UInt64.ofInt node_id) __k_d_2)); (let node := __k_lv_3; (match node with | (ForestNode.Inter _ _ _ _ pairs) => (do let __k_fl_4 ← (pure pairs); let __k_fi_5 ← (pure ([] : List (List Int))); __k_fl_4.foldlM (fun acc pr => (do let __k_lv_7 ← (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kSub rem (1 : Int))); (__kayo_req_unwind_prefix nodes (pr).left __k_arg_6)); (let lefts := __k_lv_7; (do let __k_lv_11 ← (do let __k_fl_8 ← (pure lefts); let __k_fi_9 ← (pure ([] : List (List Int))); __k_fl_8.foldlM (fun __fold_acc_0 __fold_el_1 => (let xs := __fold_el_1; (pure (__fold_acc_0 ++ [(xs ++ [(pr).right])])))) __k_fi_9); (let extended := __k_lv_11; (pure (acc ++ extended))))))) __k_fi_5) | _ => (pure ([] : List (List Int))))))))
def kayo_unwind_prefix_body : kayo_unwind_prefixIn → KayoBody kayo_unwind_prefixIn kayo_unwind_prefixOut Empty kayo_unwind_prefixOut
  | .call_unwind_prefix nodes node_id rem => do let v ← __kayo_body_unwind_prefix nodes node_id rem; pure (.ret_unwind_prefix v)
def kayo_unwind_prefix_step (r : kayo_unwind_prefixIn → Outcome kayo_unwind_prefixOut) (s : kayo_unwind_prefixIn) := (kayo_unwind_prefix_body s).run r
theorem kayo_unwind_prefix_fuel_mono : FuelMono (runFuel kayo_unwind_prefix_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unwind_prefix_body)
def __kayo_fn_unwind_prefix_fuel (fuel : Nat) (nodes : (List ForestNode)) (node_id : Int) (rem : Int) : Outcome (List (List Int)) := do
  match ← runFuel kayo_unwind_prefix_step fuel (.call_unwind_prefix nodes node_id rem) with
  | .ret_unwind_prefix v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unwind_prefix := @__kayo_fn_unwind_prefix_fuel
def __kayo_fn_unwind_prefix (nodes : (List ForestNode)) (node_id : Int) (rem : Int) : Outcome (List (List Int)) := __kayo_fn_unwind_prefix_fuel defaultFuel nodes node_id rem
end
def __kayo_fn_unpack_packed (nodes : (List ForestNode)) (rhs_len : Int) (pk : Packed) : Outcome (List (List Int)) :=
  ((if (rhs_len == (0 : Int)) then (pure [([] : List Int)]) else (if (rhs_len == (1 : Int)) then (let __k_scrut_0 := (pk).right; (match __k_scrut_0 with | (Option.some r) => (pure [[r]]) | Option.none => (pure ([] : List (List Int))))) else (let __k_scrut_1 := ((pk).left, (pk).right); (match __k_scrut_1 with | ((Option.some l), (Option.some r)) => (do let __k_lv_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub rhs_len (1 : Int))); KayoBody.lift (__kayo_fn_unwind_prefix nodes l __k_arg_2)); (let lefts := __k_lv_3; (do let __k_fl_4 ← (pure lefts); let __k_fi_5 ← (pure ([] : List (List Int))); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let xs := __fold_el_1; (pure (__fold_acc_0 ++ [(xs ++ [r])])))) __k_fi_5))) | _ => (pure ([] : List (List Int))))))) : KayoBody Unit Unit Empty (List (List Int))).run (fun _ => .timeout)
def __kayo_fn_remove_id (xs : (List Int)) (id : Int) : (List Int) :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List Int)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (if (x != id) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1) : Id (List Int))
def __kayo_fn_select_best_alts (alts : (List AltEval)) : KayoRes (Int × ((Option ParseTree) × Int)) :=
  (match alts with | [] => (pure ((0 : Int), (Option.none, (0 : Int)))) | (first :: rest) => (do let __k_lv_6 ← (do let __k_fl_0 ← (pure rest); let __k_fi_1 ← (pure ((first).pref, (first).cost)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_4 := (__k_lv_2).1; let __k_p2_5 := (__k_lv_2).2; (let bp := __k_p1_4; (let bc := __k_p2_5; (let a := __fold_elem; (if (__kayo_fn_alt_is_better (a).pref (a).cost bp bc) then (pure ((a).pref, (a).cost)) else (pure (bp, bc))))))))) __k_fi_1); (let __k_p1_15 := (__k_lv_6).1; let __k_p2_16 := (__k_lv_6).2; (let best_pref := __k_p1_15; (let best_cost := __k_p2_16; (do let __k_lv_11 ← (do let __k_fl_7 ← (pure alts); let __k_fi_8 ← (pure ([] : List AltEval)); __k_fl_7.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_if_10 ← (if ((a).pref == best_pref) then (pure ((a).cost == best_cost)) else pure false); if __k_if_10 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_8); (let winners := __k_lv_11; (match winners with | [] => (pure ((0 : Int), (Option.none, (0 : Int)))) | (w0 :: w_rest) => (do let __k_lv_14 ← (do let __k_fl_12 ← (pure w_rest); let __k_fi_13 ← (pure (w0).count); __k_fl_12.foldlM (fun c w => (KayoLift.kLift (__kayo_checked_capped_add c (w).count))) __k_fi_13); (let total := __k_lv_14; (pure (total, ((Option.some (w0).tree), best_cost)))))))))))))
@[expose] section
inductive kayo_eval_child_listsIn where
  | call_eval_child_lists (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc)
  | call_eval_children (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc)
  | call_eval_node (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval))
  | call_eval_packeds (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc)
inductive kayo_eval_child_listsOut where
  | ret_eval_child_lists : PackedLoopAcc → kayo_eval_child_listsOut
  | ret_eval_children : ChildrenAcc → kayo_eval_child_listsOut
  | ret_eval_node : (NodeEval × (KayoMap (Int × (Int × Int)) NodeEval)) → kayo_eval_child_listsOut
  | ret_eval_packeds : PackedLoopAcc → kayo_eval_child_listsOut
abbrev __kayo_req_eval_child_lists {ε : Type} (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) : KayoBody kayo_eval_child_listsIn kayo_eval_child_listsOut ε PackedLoopAcc :=
  KayoBody.bind (KayoBody.request (.call_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc)) fun
    | .ret_eval_child_lists v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_children {ε : Type} (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) : KayoBody kayo_eval_child_listsIn kayo_eval_child_listsOut ε ChildrenAcc :=
  KayoBody.bind (KayoBody.request (.call_eval_children ctx prod rhs_len children idx visiting acc)) fun
    | .ret_eval_children v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_node {ε : Type} (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) : KayoBody kayo_eval_child_listsIn kayo_eval_child_listsOut ε (NodeEval × (KayoMap (Int × (Int × Int)) NodeEval)) :=
  KayoBody.bind (KayoBody.request (.call_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo)) fun
    | .ret_eval_node v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_packeds {ε : Type} (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) : KayoBody kayo_eval_child_listsIn kayo_eval_child_listsOut ε PackedLoopAcc :=
  KayoBody.bind (KayoBody.request (.call_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc)) fun
    | .ret_eval_packeds v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_eval_child_lists (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) : KayoBody kayo_eval_child_listsIn kayo_eval_child_listsOut Empty PackedLoopAcc :=
  (match child_lists with | [] => (pure acc) | (cs :: rest) => (do let __k_lv_0 ← ((__kayo_req_eval_children ctx prod rhs_len cs (0 : Int) visiting ({ alive := true, count := (1 : Int), cost := (0 : Int), trees := ([] : List ParseTree), blocked := ([] : List Int), memo := (acc).memo } : ChildrenAcc))); (let c_acc := __k_lv_0; (let blocked1 := (__kayo_fn_merge_blocked (acc).blocked (c_acc).blocked); (do let __k_lv_6 ← (do let __k_if_2 ← (if (c_acc).alive then (pure (decide ((c_acc).count > (0 : Int)))) else pure false); if __k_if_2 then (do let __k_e_5 ← (do let __k_sf_3 ← (KayoLift.kLift (__kayo_checked_pref_rank (prod).prefer (prod).avoid)); let __k_sf_4 ← (KayoLift.kLift (KayoInt.kAdd (prod).cost (c_acc).cost)); pure ({ pref := __k_sf_3, cost := __k_sf_4, count := (c_acc).count, tree := (ParseTree.Node (prod).id start «end» (c_acc).trees) } : AltEval)); pure ((acc).alts ++ [__k_e_5])) else (pure (acc).alts)); (let alts1 := __k_lv_6; ((__kayo_req_eval_child_lists ctx prod rhs_len start «end» rest visiting ({ alts := alts1, blocked := blocked1, memo := (c_acc).memo } : PackedLoopAcc)))))))))
def __kayo_body_eval_children (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) : KayoBody kayo_eval_child_listsIn kayo_eval_child_listsOut Empty ChildrenAcc :=
  (match children with | [] => (pure acc) | (cid :: rest) => (if (!(acc).alive) then (pure acc) else (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_slot_position (prod).bracket idx rhs_len)); (let sp := __k_lv_0; (do let __k_lv_1 ← ((__kayo_req_eval_node ctx cid (prod).id (prod).assoc sp visiting (acc).memo)); (let __k_p1_9 := (__k_lv_1).1; let __k_p2_10 := (__k_lv_1).2; (let ev := __k_p1_9; (let memo1 := __k_p2_10; (let blocked1 := (__kayo_fn_merge_blocked (acc).blocked (ev).blocked); (if ((ev).count == (0 : Int)) then (pure ({ alive := false, count := (0 : Int), cost := (acc).cost, trees := (acc).trees, blocked := blocked1, memo := memo1 } : ChildrenAcc)) else (do let __k_lv_4 ← (let __k_scrut_3 := (ev).tree; (match __k_scrut_3 with | (Option.some t) => (pure ((acc).trees ++ [t])) | Option.none => (pure (acc).trees))); (let trees1 := __k_lv_4; (do let __k_lv_7 ← (do let __k_sf_5 ← (KayoLift.kLift (__kayo_checked_capped_mul (acc).count (ev).count)); let __k_sf_6 ← (KayoLift.kLift (KayoInt.kAdd (acc).cost (ev).best_cost)); pure ({ alive := true, count := __k_sf_5, cost := __k_sf_6, trees := trees1, blocked := blocked1, memo := memo1 } : ChildrenAcc)); (let acc1 := __k_lv_7; (do let __k_arg_8 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : Int))); (__kayo_req_eval_children ctx prod rhs_len rest __k_arg_8 visiting acc1))))))))))))))))
def __kayo_body_eval_node (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) : KayoBody kayo_eval_child_listsIn kayo_eval_child_listsOut Empty (NodeEval × (KayoMap (Int × (Int × Int)) NodeEval)) :=
  (if (KayoSet.contains visiting node_id) then (pure (({ count := (0 : Int), tree := Option.none, best_cost := (0 : Int), blocked := [node_id] } : NodeEval), memo)) else (do let __k_lv_0 ← (if (slot_pos == (0 : Int)) then (pure (node_id, ((0 : Int), (0 : Int)))) else (pure (node_id, (parent_id, slot_pos)))); (let memo_key := __k_lv_0; (let __k_scrut_1 := (KayoMap.get memo memo_key); (match __k_scrut_1 with | (Option.some ev) => (pure (ev, memo)) | Option.none => (do let __k_lv_5 ← (do let __k_d_4 ← (do let __k_ca_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); let __k_ca_3 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (ForestNode.Tok __k_ca_2 __k_ca_3)); pure (kayoListGetOr (ctx).nodes (UInt64.ofInt node_id) __k_d_4)); (let node := __k_lv_5; (match node with | (ForestNode.Tok tk pos) => (pure (({ count := (1 : Int), tree := (Option.some (ParseTree.Leaf tk pos)), best_cost := (0 : Int), blocked := ([] : List Int) } : NodeEval), memo)) | (ForestNode.Sym _ start «end» packeds) => (let visiting1 := (KayoSet.insert visiting node_id); (do let __k_lv_7 ← ((__kayo_req_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting1 ({ alts := ([] : List AltEval), blocked := ([] : List Int), memo := memo } : PackedLoopAcc))); (let loop_res := __k_lv_7; (do let __k_lv_8 ← (KayoLift.kLift (__kayo_fn_select_best_alts (loop_res).alts)); (let __k_p1_12 := (__k_lv_8).1; let __k_p2_13 := (__k_lv_8).2; (let total_count := __k_p1_12; (let __k_p1_14 := (__k_p2_13).1; let __k_p2_15 := (__k_p2_13).2; (let best_tree := __k_p1_14; (let best_cost := __k_p2_15; (let blocked_out := (__kayo_fn_remove_id (loop_res).blocked node_id); (let res := ({ count := total_count, tree := best_tree, best_cost := best_cost, blocked := blocked_out } : NodeEval); (do let __k_lv_11 ← (if (blocked_out == ([] : List Int)) then (pure (KayoMap.insert (loop_res).memo memo_key res)) else (pure (loop_res).memo)); (let memo_out := __k_lv_11; (pure (res, memo_out))))))))))))))) | (ForestNode.Inter _ _ _ _ _) => (pure (({ count := (0 : Int), tree := Option.none, best_cost := (0 : Int), blocked := ([] : List Int) } : NodeEval), memo))))))))))
def __kayo_body_eval_packeds (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) : KayoBody kayo_eval_child_listsIn kayo_eval_child_listsOut Empty PackedLoopAcc :=
  (match packeds with | [] => (pure acc) | (pk :: rest) => (if (__kayo_fn_is_prod_rejected (ctx).prio_set (ctx).left_set (ctx).right_set parent_id parent_assoc slot_pos (pk).prod_id) then ((__kayo_req_eval_packeds ctx parent_id parent_assoc slot_pos start «end» rest visiting acc)) else (let __k_scrut_0 := (KayoMap.get (ctx).prods_by_id (pk).prod_id); (match __k_scrut_0 with | Option.none => ((__kayo_req_eval_packeds ctx parent_id parent_assoc slot_pos start «end» rest visiting acc)) | (Option.some prod) => (let rhs_len := (Int.ofNat (UInt64.ofNat ((prod).rhs).length).toNat); (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_unpack_packed (ctx).nodes rhs_len pk)); (let child_lists := __k_lv_2; (do let __k_lv_3 ← ((__kayo_req_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc)); (let acc1 := __k_lv_3; ((__kayo_req_eval_packeds ctx parent_id parent_assoc slot_pos start «end» rest visiting acc1)))))))))))
def kayo_eval_child_lists_body : kayo_eval_child_listsIn → KayoBody kayo_eval_child_listsIn kayo_eval_child_listsOut Empty kayo_eval_child_listsOut
  | .call_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc => do let v ← __kayo_body_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc; pure (.ret_eval_child_lists v)
  | .call_eval_children ctx prod rhs_len children idx visiting acc => do let v ← __kayo_body_eval_children ctx prod rhs_len children idx visiting acc; pure (.ret_eval_children v)
  | .call_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo => do let v ← __kayo_body_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo; pure (.ret_eval_node v)
  | .call_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc => do let v ← __kayo_body_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc; pure (.ret_eval_packeds v)
def kayo_eval_child_lists_step (r : kayo_eval_child_listsIn → Outcome kayo_eval_child_listsOut) (s : kayo_eval_child_listsIn) := (kayo_eval_child_lists_body s).run r
theorem kayo_eval_child_lists_fuel_mono : FuelMono (runFuel kayo_eval_child_lists_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_eval_child_lists_body)
theorem kayo_eval_child_lists_step_eq (__r : kayo_eval_child_listsIn → Outcome kayo_eval_child_listsOut) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    kayo_eval_child_lists_step __r (.call_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc) =
      KayoProg.run (do let v ← __kayo_body_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc; pure (.ret_eval_child_lists v)) __r := rfl
abbrev kayo_eval_childrenIn := kayo_eval_child_listsIn
abbrev kayo_eval_childrenOut := kayo_eval_child_listsOut
abbrev kayo_eval_children_step := kayo_eval_child_lists_step
theorem kayo_eval_children_fuel_mono : FuelMono (runFuel kayo_eval_children_step) := kayo_eval_child_lists_fuel_mono
theorem kayo_eval_children_step_eq (__r : kayo_eval_child_listsIn → Outcome kayo_eval_child_listsOut) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) :
    kayo_eval_children_step __r (.call_eval_children ctx prod rhs_len children idx visiting acc) =
      KayoProg.run (do let v ← __kayo_body_eval_children ctx prod rhs_len children idx visiting acc; pure (.ret_eval_children v)) __r := rfl
abbrev kayo_eval_nodeIn := kayo_eval_child_listsIn
abbrev kayo_eval_nodeOut := kayo_eval_child_listsOut
abbrev kayo_eval_node_step := kayo_eval_child_lists_step
theorem kayo_eval_node_fuel_mono : FuelMono (runFuel kayo_eval_node_step) := kayo_eval_child_lists_fuel_mono
theorem kayo_eval_node_step_eq (__r : kayo_eval_child_listsIn → Outcome kayo_eval_child_listsOut) (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) :
    kayo_eval_node_step __r (.call_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) =
      KayoProg.run (do let v ← __kayo_body_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo; pure (.ret_eval_node v)) __r := rfl
abbrev kayo_eval_packedsIn := kayo_eval_child_listsIn
abbrev kayo_eval_packedsOut := kayo_eval_child_listsOut
abbrev kayo_eval_packeds_step := kayo_eval_child_lists_step
theorem kayo_eval_packeds_fuel_mono : FuelMono (runFuel kayo_eval_packeds_step) := kayo_eval_child_lists_fuel_mono
theorem kayo_eval_packeds_step_eq (__r : kayo_eval_child_listsIn → Outcome kayo_eval_child_listsOut) (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    kayo_eval_packeds_step __r (.call_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) =
      KayoProg.run (do let v ← __kayo_body_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc; pure (.ret_eval_packeds v)) __r := rfl
def __kayo_fn_eval_child_lists_fuel (fuel : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) : Outcome PackedLoopAcc := do
  match ← runFuel kayo_eval_child_lists_step fuel (.call_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc) with
  | .ret_eval_child_lists v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_child_lists := @__kayo_fn_eval_child_lists_fuel
def __kayo_fn_eval_child_lists (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) : Outcome PackedLoopAcc := __kayo_fn_eval_child_lists_fuel defaultFuel ctx prod rhs_len start «end» child_lists visiting acc
def __kayo_fn_eval_children_fuel (fuel : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) : Outcome ChildrenAcc := do
  match ← runFuel kayo_eval_child_lists_step fuel (.call_eval_children ctx prod rhs_len children idx visiting acc) with
  | .ret_eval_children v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_children := @__kayo_fn_eval_children_fuel
def __kayo_fn_eval_children (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) : Outcome ChildrenAcc := __kayo_fn_eval_children_fuel defaultFuel ctx prod rhs_len children idx visiting acc
def __kayo_fn_eval_node_fuel (fuel : Nat) (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) : Outcome (NodeEval × (KayoMap (Int × (Int × Int)) NodeEval)) := do
  match ← runFuel kayo_eval_child_lists_step fuel (.call_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) with
  | .ret_eval_node v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_node := @__kayo_fn_eval_node_fuel
def __kayo_fn_eval_node (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) : Outcome (NodeEval × (KayoMap (Int × (Int × Int)) NodeEval)) := __kayo_fn_eval_node_fuel defaultFuel ctx node_id parent_id parent_assoc slot_pos visiting memo
def __kayo_fn_eval_packeds_fuel (fuel : Nat) (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) : Outcome PackedLoopAcc := do
  match ← runFuel kayo_eval_child_lists_step fuel (.call_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) with
  | .ret_eval_packeds v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_packeds := @__kayo_fn_eval_packeds_fuel
def __kayo_fn_eval_packeds (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) : Outcome PackedLoopAcc := __kayo_fn_eval_packeds_fuel defaultFuel ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc
end
def __kayo_fn_pairs_to_set (ps : (List (Int × Int))) : (KayoSet (Int × Int)) :=
  Id.run ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet (Int × Int))); __k_fl_0.foldlM (fun s p => (pure (KayoSet.insert s p))) __k_fi_1) : Id (KayoSet (Int × Int)))
@[expose] def __kayo_fn_earley_disambiguate (g : Grammar) (forest : ParseForest) : Outcome DisambigResult :=
  ((let __k_scrut_0 := (forest).root; (match __k_scrut_0 with | Option.none => (pure (DisambigResult.NoParse (forest).farthest_col)) | (Option.some root_id) => (do let __k_lv_4 ← (do let __k_sf_3 ← (do let __k_fl_1 ← (pure (g).prods); let __k_fi_2 ← (pure (KayoMap.empty : KayoMap Int Prod)); __k_fl_1.foldlM (fun m p => (pure (KayoMap.insert m (p).id p))) __k_fi_2); pure ({ nodes := (forest).nodes, prods_by_id := __k_sf_3, prio_set := (__kayo_fn_pairs_to_set (g).prio_reject), left_set := (__kayo_fn_pairs_to_set (g).left_reject), right_set := (__kayo_fn_pairs_to_set (g).right_reject) } : DisambigCtx)); (let ctx := __k_lv_4; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_eval_node ctx root_id (0 : Int) (0 : Int) (0 : Int) (KayoSet.empty : KayoSet Int) (KayoMap.empty : KayoMap (Int × (Int × Int)) NodeEval))); (let __k_p1_7 := (__k_lv_5).1; let __k_p2_8 := (__k_lv_5).2; (let ev := __k_p1_7; (if ((ev).count == (0 : Int)) then (pure (DisambigResult.NoParse (forest).farthest_col)) else (if ((ev).count == (1 : Int)) then (let __k_scrut_6 := (ev).tree; (match __k_scrut_6 with | (Option.some t) => (pure (DisambigResult.Unique t)) | Option.none => (pure (DisambigResult.NoParse (forest).farthest_col)))) else (pure (DisambigResult.Ambiguous (ev).count))))))))))) : KayoBody Unit Unit Empty DisambigResult).run (fun _ => .timeout)

end KayoSpec.EarleySpec
