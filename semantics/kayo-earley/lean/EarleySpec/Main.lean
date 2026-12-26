module
public import EarleySpec.MainDecls
public import EarleySpec.MainCmp
public import EarleySpec.MainCanon
public import EarleySpec.Types
public import EarleySpec.Ast
public import EarleySpec.Syntax
public import EarleySpec.Nullable
public import EarleySpec.Earley
public import EarleySpec.Disambig

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
def __kayo_fn_init_case_state : CaseState :=
  Id.run ((pure ({ has_start := false, start := (0 : Int), prods := ([] : List Prod), prod_ids := (KayoSet.empty : KayoSet Int), prio_reject := ([] : List (Int × Int)), left_reject := ([] : List (Int × Int)), right_reject := ([] : List (Int × Int)), out := "" } : CaseState)) : Id CaseState)
def __kayo_fn_insert_int_sorted_uniq (x : Int) (xs : (List Int)) : KayoRes (List Int) :=
  (match xs with | [] => (pure [x]) | (y :: rest) => (if (x == y) then (pure xs) else (if (decide (x < y)) then (pure ([x] ++ xs)) else (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_insert_int_sorted_uniq x rest)); pure ([y] ++ __k_b_0)))))
def __kayo_fn_collect_nullable_sorted (prods : (List Prod)) (nulls : (KayoSet Int)) : KayoRes (List Int) :=
  (do let __k_fl_0 ← (pure prods); let __k_fi_1 ← (pure ([] : List Int)); __k_fl_0.foldlM (fun acc p => (if (KayoSet.contains nulls (p).lhs) then (KayoLift.kLift (__kayo_fn_insert_int_sorted_uniq (p).lhs acc)) else (pure acc))) __k_fi_1)
@[expose] section
inductive kayo_parse_nat_loopIn where
  | call_parse_nat_loop (s : String) (idx : UInt64) (len : UInt64) (acc : Int)
inductive kayo_parse_nat_loopOut where
  | ret_parse_nat_loop : (Except String Int) → kayo_parse_nat_loopOut
abbrev __kayo_req_parse_nat_loop {ε : Type} (s : String) (idx : UInt64) (len : UInt64) (acc : Int) : KayoBody kayo_parse_nat_loopIn kayo_parse_nat_loopOut ε (Except String Int) :=
  KayoBody.bind (KayoBody.request (.call_parse_nat_loop s idx len acc)) fun
    | .ret_parse_nat_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_parse_nat_loop (s : String) (idx : UInt64) (len : UInt64) (acc : Int) : KayoBody kayo_parse_nat_loopIn kayo_parse_nat_loopOut Empty (Except String Int) :=
  (if (decide (idx >= len)) then (pure (Except.ok acc)) else (let __k_scrut_0 := (kayoStrByteAt s idx); (match __k_scrut_0 with | (Option.some b) => (do let __k_if_1 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_if_1 then (do let __k_lv_3 ← (do let __k_w0_2 ← (KayoLift.kLift (KayoInt.kSub (UInt64.ofNat b.toNat) (48 : UInt64))); pure (Int.ofNat __k_w0_2.toNat)); (let d := __k_lv_3; (if (decide (acc > (100000000 : Int))) then (pure (Except.error "int-overflow")) else (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); let __k_arg_6 ← (do let __k_a_5 ← (KayoLift.kLift (KayoInt.kMul acc (10 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_5 d)); (__kayo_req_parse_nat_loop s __k_arg_4 len __k_arg_6))))) else (pure (Except.error "invalid-int"))) | Option.none => (pure (Except.error "invalid-int")))))
def kayo_parse_nat_loop_body : kayo_parse_nat_loopIn → KayoBody kayo_parse_nat_loopIn kayo_parse_nat_loopOut Empty kayo_parse_nat_loopOut
  | .call_parse_nat_loop s idx len acc => do let v ← __kayo_body_parse_nat_loop s idx len acc; pure (.ret_parse_nat_loop v)
def kayo_parse_nat_loop_step (r : kayo_parse_nat_loopIn → Outcome kayo_parse_nat_loopOut) (s : kayo_parse_nat_loopIn) := (kayo_parse_nat_loop_body s).run r
theorem kayo_parse_nat_loop_fuel_mono : FuelMono (runFuel kayo_parse_nat_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parse_nat_loop_body)
def __kayo_fn_parse_nat_loop_fuel (fuel : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : Int) : Outcome (Except String Int) := do
  match ← runFuel kayo_parse_nat_loop_step fuel (.call_parse_nat_loop s idx len acc) with
  | .ret_parse_nat_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_parse_nat_loop := @__kayo_fn_parse_nat_loop_fuel
def __kayo_fn_parse_nat_loop (s : String) (idx : UInt64) (len : UInt64) (acc : Int) : Outcome (Except String Int) := __kayo_fn_parse_nat_loop_fuel defaultFuel s idx len acc
end
def __kayo_fn_parse_nat (s : String) : Outcome (Except String Int) :=
  ((let len := (UInt64.ofNat (s).utf8ByteSize); (if (len == (0 : UInt64)) then (pure (Except.error "invalid-int")) else (KayoBody.lift (__kayo_fn_parse_nat_loop s (0 : UInt64) len (0 : Int))))) : KayoBody Unit Unit Empty (Except String Int)).run (fun _ => .timeout)
def __kayo_fn_parse_attrs (attrs : (List ProdAttr)) (acc : AttrAcc) : Outcome (Except String AttrAcc) :=
  (KayoBody.finish ((match attrs with | [] => (pure (Except.ok acc)) | ((ProdAttr.Left ) :: rest) => (do let __k_if_0 ← (if ((acc).assoc != (0 : Int)) then (pure ((acc).assoc != (1 : Int))) else pure false); if __k_if_0 then (pure (Except.error "conflicting-assoc")) else (KayoBody.lift (__kayo_fn_parse_attrs rest ({ acc with assoc := (1 : Int) } : AttrAcc)))) | ((ProdAttr.Right ) :: rest) => (do let __k_if_1 ← (if ((acc).assoc != (0 : Int)) then (pure ((acc).assoc != (2 : Int))) else pure false); if __k_if_1 then (pure (Except.error "conflicting-assoc")) else (KayoBody.lift (__kayo_fn_parse_attrs rest ({ acc with assoc := (2 : Int) } : AttrAcc)))) | ((ProdAttr.NonAssoc ) :: rest) => (do let __k_if_2 ← (if ((acc).assoc != (0 : Int)) then (pure ((acc).assoc != (3 : Int))) else pure false); if __k_if_2 then (pure (Except.error "conflicting-assoc")) else (KayoBody.lift (__kayo_fn_parse_attrs rest ({ acc with assoc := (3 : Int) } : AttrAcc)))) | ((ProdAttr.Prefer ) :: rest) => (if (acc).avoid then (pure (Except.error "conflicting-pref")) else (KayoBody.lift (__kayo_fn_parse_attrs rest ({ acc with prefer := true } : AttrAcc)))) | ((ProdAttr.Avoid ) :: rest) => (if (acc).prefer then (pure (Except.error "conflicting-pref")) else (KayoBody.lift (__kayo_fn_parse_attrs rest ({ acc with avoid := true } : AttrAcc)))) | ((ProdAttr.Bracket ) :: rest) => (KayoBody.lift (__kayo_fn_parse_attrs rest ({ acc with bracket := true } : AttrAcc))) | ((ProdAttr.Cost cs) :: rest) => (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_parse_nat cs)); KayoBody.err __k_tr_3); (let c := __k_lv_4; (KayoBody.lift (__kayo_fn_parse_attrs rest ({ acc with cost := c } : AttrAcc)))))) : KayoBody Unit Unit String (Except String AttrAcc)) Except.error : KayoBody Unit Unit Empty (Except String AttrAcc)).run (fun _ => .timeout)
def __kayo_fn_parse_syms (xs : (List SymSpec)) (acc : (List SymKind)) : Outcome (Except String (List SymKind)) :=
  (KayoBody.finish ((match xs with | [] => (pure (Except.ok acc)) | ((SymSpec.Term ks) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_parse_nat ks)); KayoBody.err __k_tr_0); (let k := __k_lv_1; (KayoBody.lift (__kayo_fn_parse_syms rest (acc ++ [(SymKind.Term k)]))))) | ((SymSpec.NonTerm nts) :: rest) => (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_parse_nat nts)); KayoBody.err __k_tr_2); (let nt := __k_lv_3; (KayoBody.lift (__kayo_fn_parse_syms rest (acc ++ [(SymKind.NonTerm nt)])))))) : KayoBody Unit Unit String (Except String (List SymKind))) Except.error : KayoBody Unit Unit Empty (Except String (List SymKind))).run (fun _ => .timeout)
def __kayo_fn_parse_rhs (rhs : RhsSpec) : Outcome (Except String (List SymKind)) :=
  ((match rhs with | (RhsSpec.Eps ) => (pure (Except.ok ([] : List SymKind))) | (RhsSpec.Syms xs) => (KayoBody.lift (__kayo_fn_parse_syms xs ([] : List SymKind)))) : KayoBody Unit Unit Empty (Except String (List SymKind))).run (fun _ => .timeout)
def __kayo_fn_parse_tokens (ts : (List String)) (pos : Int) (acc : (List Token)) : Outcome (Except String (List Token)) :=
  (KayoBody.finish ((match ts with | [] => (pure (Except.ok acc)) | (ks :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_parse_nat ks)); KayoBody.err __k_tr_0); (let k := __k_lv_1; (do let __k_lv_3 ← (do let __k_sf_2 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : Int))); pure ({ kind := k, text := ks, start := pos, «end» := __k_sf_2 } : Token)); (let tok := __k_lv_3; (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : Int))); KayoBody.lift (__kayo_fn_parse_tokens rest __k_arg_4 (acc ++ [tok])))))))) : KayoBody Unit Unit String (Except String (List Token))) Except.error : KayoBody Unit Unit Empty (Except String (List Token))).run (fun _ => .timeout)
@[expose] section
inductive kayo_render_parse_treeIn where
  | call_render_parse_tree (t : ParseTree)
  | call_render_tree_list (ts : (List ParseTree))
inductive kayo_render_parse_treeOut where
  | ret_render_parse_tree : String → kayo_render_parse_treeOut
  | ret_render_tree_list : String → kayo_render_parse_treeOut
abbrev __kayo_req_render_parse_tree {ε : Type} (t : ParseTree) : KayoBody kayo_render_parse_treeIn kayo_render_parse_treeOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_parse_tree t)) fun
    | .ret_render_parse_tree v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_render_tree_list {ε : Type} (ts : (List ParseTree)) : KayoBody kayo_render_parse_treeIn kayo_render_parse_treeOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_tree_list ts)) fun
    | .ret_render_tree_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_render_parse_tree (t : ParseTree) : KayoBody kayo_render_parse_treeIn kayo_render_parse_treeOut Empty String :=
  (match t with | (ParseTree.Leaf k pos) => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "t" (toString (k : Int))) "@") (toString (pos : Int)))) | (ParseTree.Node pid s e cs) => (do let __k_a_1 ← (do let __k_b_0 ← ((__kayo_req_render_tree_list cs)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "p" (toString (pid : Int))) "[") (toString (s : Int))) "..") (toString (e : Int))) "](") __k_b_0)); pure (KayoConcat.kConcat __k_a_1 ")")))
def __kayo_body_render_tree_list (ts : (List ParseTree)) : KayoBody kayo_render_parse_treeIn kayo_render_parse_treeOut Empty String :=
  (match ts with | [] => (pure "") | (t :: rest) => (do let __k_fl_0 ← (pure rest); let __k_fi_1 ← ((__kayo_req_render_parse_tree t)); __k_fl_0.foldlM (fun acc x => (do let __k_b_2 ← ((__kayo_req_render_parse_tree x)); pure (KayoConcat.kConcat (KayoConcat.kConcat acc ",") __k_b_2))) __k_fi_1))
def kayo_render_parse_tree_body : kayo_render_parse_treeIn → KayoBody kayo_render_parse_treeIn kayo_render_parse_treeOut Empty kayo_render_parse_treeOut
  | .call_render_parse_tree t => do let v ← __kayo_body_render_parse_tree t; pure (.ret_render_parse_tree v)
  | .call_render_tree_list ts => do let v ← __kayo_body_render_tree_list ts; pure (.ret_render_tree_list v)
def kayo_render_parse_tree_step (r : kayo_render_parse_treeIn → Outcome kayo_render_parse_treeOut) (s : kayo_render_parse_treeIn) := (kayo_render_parse_tree_body s).run r
theorem kayo_render_parse_tree_fuel_mono : FuelMono (runFuel kayo_render_parse_tree_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_render_parse_tree_body)
theorem kayo_render_parse_tree_step_eq (__r : kayo_render_parse_treeIn → Outcome kayo_render_parse_treeOut) (t : ParseTree) :
    kayo_render_parse_tree_step __r (.call_render_parse_tree t) =
      KayoProg.run (do let v ← __kayo_body_render_parse_tree t; pure (.ret_render_parse_tree v)) __r := rfl
abbrev kayo_render_tree_listIn := kayo_render_parse_treeIn
abbrev kayo_render_tree_listOut := kayo_render_parse_treeOut
abbrev kayo_render_tree_list_step := kayo_render_parse_tree_step
theorem kayo_render_tree_list_fuel_mono : FuelMono (runFuel kayo_render_tree_list_step) := kayo_render_parse_tree_fuel_mono
theorem kayo_render_tree_list_step_eq (__r : kayo_render_parse_treeIn → Outcome kayo_render_parse_treeOut) (ts : (List ParseTree)) :
    kayo_render_tree_list_step __r (.call_render_tree_list ts) =
      KayoProg.run (do let v ← __kayo_body_render_tree_list ts; pure (.ret_render_tree_list v)) __r := rfl
def __kayo_fn_render_parse_tree_fuel (fuel : Nat) (t : ParseTree) : Outcome String := do
  match ← runFuel kayo_render_parse_tree_step fuel (.call_render_parse_tree t) with
  | .ret_render_parse_tree v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_parse_tree := @__kayo_fn_render_parse_tree_fuel
def __kayo_fn_render_parse_tree (t : ParseTree) : Outcome String := __kayo_fn_render_parse_tree_fuel defaultFuel t
def __kayo_fn_render_tree_list_fuel (fuel : Nat) (ts : (List ParseTree)) : Outcome String := do
  match ← runFuel kayo_render_parse_tree_step fuel (.call_render_tree_list ts) with
  | .ret_render_tree_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_tree_list := @__kayo_fn_render_tree_list_fuel
def __kayo_fn_render_tree_list (ts : (List ParseTree)) : Outcome String := __kayo_fn_render_tree_list_fuel defaultFuel ts
end
@[expose] def __kayo_fn_render_disambig_result (r : DisambigResult) : Outcome String :=
  ((match r with | (DisambigResult.Unique t) => (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_render_parse_tree t)); pure (KayoConcat.kConcat "ok:" __k_b_0)) | (DisambigResult.Ambiguous n) => (pure (KayoConcat.kConcat "amb:" (toString (n : Int)))) | (DisambigResult.NoParse col) => (pure (KayoConcat.kConcat "noparse:" (toString (col : Int))))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_render_int_list (xs : (List Int)) : KayoRes String :=
  (match xs with | [] => (pure "") | (x :: rest) => (do let __k_fl_0 ← (pure rest); let __k_fi_1 ← (pure (toString (x : Int))); __k_fl_0.foldlM (fun acc y => (pure (KayoConcat.kConcat (KayoConcat.kConcat acc ",") (toString (y : Int))))) __k_fi_1))
def __kayo_fn_state_grammar (st : CaseState) : Grammar :=
  Id.run ((pure ({ start := (st).start, prods := (st).prods, prio_reject := (st).prio_reject, left_reject := (st).left_reject, right_reject := (st).right_reject } : Grammar)) : Id Grammar)
def __kayo_fn_run_stmts (ss : (List EarleyStmt)) (st : CaseState) (execute : Bool) : Outcome (Except String String) :=
  (KayoBody.finish ((match ss with | [] => (pure (Except.ok (st).out)) | ((EarleyStmt.Start nts) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_parse_nat nts)); KayoBody.err __k_tr_0); (let nt := __k_lv_1; (KayoBody.lift (__kayo_fn_run_stmts rest ({ st with has_start := true, start := nt } : CaseState) execute)))) | ((EarleyStmt.ProdDecl ids lhss rhs_spec attr_specs) :: rest) => (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_parse_nat ids)); KayoBody.err __k_tr_2); (let id := __k_lv_3; (if (KayoSet.contains (st).prod_ids id) then (pure (Except.error "duplicate-prod-id")) else (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_parse_nat lhss)); KayoBody.err __k_tr_4); (let lhs := __k_lv_5; (do let __k_lv_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_parse_rhs rhs_spec)); KayoBody.err __k_tr_6); (let rhs := __k_lv_7; (do let __k_lv_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_parse_attrs attr_specs ({ assoc := (0 : Int), prefer := false, avoid := false, bracket := false, cost := (0 : Int) } : AttrAcc))); KayoBody.err __k_tr_8); (let attrs := __k_lv_9; (let p := ({ id := id, lhs := lhs, rhs := rhs, assoc := (attrs).assoc, prefer := (attrs).prefer, avoid := (attrs).avoid, bracket := (attrs).bracket, cost := (attrs).cost } : Prod); (KayoBody.lift (__kayo_fn_run_stmts rest ({ st with prods := ((st).prods ++ [p]), prod_ids := (KayoSet.insert (st).prod_ids id) } : CaseState) execute)))))))))))) | ((EarleyStmt.Prio ps cs) :: rest) => (do let __k_lv_12 ← (do let __k_tr_11 ← (KayoBody.lift (__kayo_fn_parse_nat ps)); KayoBody.err __k_tr_11); (let p := __k_lv_12; (do let __k_lv_14 ← (do let __k_tr_13 ← (KayoBody.lift (__kayo_fn_parse_nat cs)); KayoBody.err __k_tr_13); (let c := __k_lv_14; (do let __k_if_15 ← (if (!(KayoSet.contains (st).prod_ids p)) then pure true else (pure (!(KayoSet.contains (st).prod_ids c)))); if __k_if_15 then (pure (Except.error "unknown-prod-id")) else (KayoBody.lift (__kayo_fn_run_stmts rest ({ st with prio_reject := ((st).prio_reject ++ [(p, c)]) } : CaseState) execute))))))) | ((EarleyStmt.LeftRej ps cs) :: rest) => (do let __k_lv_17 ← (do let __k_tr_16 ← (KayoBody.lift (__kayo_fn_parse_nat ps)); KayoBody.err __k_tr_16); (let p := __k_lv_17; (do let __k_lv_19 ← (do let __k_tr_18 ← (KayoBody.lift (__kayo_fn_parse_nat cs)); KayoBody.err __k_tr_18); (let c := __k_lv_19; (do let __k_if_20 ← (if (!(KayoSet.contains (st).prod_ids p)) then pure true else (pure (!(KayoSet.contains (st).prod_ids c)))); if __k_if_20 then (pure (Except.error "unknown-prod-id")) else (KayoBody.lift (__kayo_fn_run_stmts rest ({ st with left_reject := ((st).left_reject ++ [(p, c)]) } : CaseState) execute))))))) | ((EarleyStmt.RightRej ps cs) :: rest) => (do let __k_lv_22 ← (do let __k_tr_21 ← (KayoBody.lift (__kayo_fn_parse_nat ps)); KayoBody.err __k_tr_21); (let p := __k_lv_22; (do let __k_lv_24 ← (do let __k_tr_23 ← (KayoBody.lift (__kayo_fn_parse_nat cs)); KayoBody.err __k_tr_23); (let c := __k_lv_24; (do let __k_if_25 ← (if (!(KayoSet.contains (st).prod_ids p)) then pure true else (pure (!(KayoSet.contains (st).prod_ids c)))); if __k_if_25 then (pure (Except.error "unknown-prod-id")) else (KayoBody.lift (__kayo_fn_run_stmts rest ({ st with right_reject := ((st).right_reject ++ [(p, c)]) } : CaseState) execute))))))) | ((EarleyStmt.Nullable ) :: rest) => (if (!execute) then (KayoBody.lift (__kayo_fn_run_stmts rest st execute)) else (do let __k_lv_26 ← (KayoBody.lift (__kayo_fn_compute_nullable (st).prods)); (let nulls := __k_lv_26; (do let __k_lv_27 ← (KayoLift.kLift (__kayo_fn_collect_nullable_sorted (st).prods nulls)); (let sorted := __k_lv_27; (do let __k_lv_30 ← (do let __k_a_29 ← (do let __k_b_28 ← (KayoLift.kLift (__kayo_fn_render_int_list sorted)); pure (KayoConcat.kConcat "null:[" __k_b_28)); pure (KayoConcat.kConcat __k_a_29 "];")); (let seg := __k_lv_30; (KayoBody.lift (__kayo_fn_run_stmts rest ({ st with out := (KayoConcat.kConcat (st).out seg) } : CaseState) execute))))))))) | ((EarleyStmt.Parse ts) :: rest) => (if (!(st).has_start) then (pure (Except.error "missing-start")) else (do let __k_lv_32 ← (do let __k_tr_31 ← (KayoBody.lift (__kayo_fn_parse_tokens ts (0 : Int) ([] : List Token))); KayoBody.err __k_tr_31); (let toks := __k_lv_32; (if (!execute) then (KayoBody.lift (__kayo_fn_run_stmts rest st execute)) else (let g := (__kayo_fn_state_grammar st); (do let __k_lv_34 ← (KayoBody.lift (__kayo_fn_earley_parse g toks)); (let forest := __k_lv_34; (do let __k_lv_35 ← (KayoBody.lift (__kayo_fn_earley_disambiguate g forest)); (let res := __k_lv_35; (do let __k_lv_37 ← (do let __k_a_36 ← (KayoBody.lift (__kayo_fn_render_disambig_result res)); pure (KayoConcat.kConcat __k_a_36 ";")); (let seg := __k_lv_37; (KayoBody.lift (__kayo_fn_run_stmts rest ({ st with out := (KayoConcat.kConcat (st).out seg) } : CaseState) execute))))))))))))) | ((EarleyStmt.Sppf ts) :: rest) => (if (!(st).has_start) then (pure (Except.error "missing-start")) else (do let __k_lv_39 ← (do let __k_tr_38 ← (KayoBody.lift (__kayo_fn_parse_tokens ts (0 : Int) ([] : List Token))); KayoBody.err __k_tr_38); (let toks := __k_lv_39; (if (!execute) then (KayoBody.lift (__kayo_fn_run_stmts rest st execute)) else (let g := (__kayo_fn_state_grammar st); (do let __k_lv_41 ← (KayoBody.lift (__kayo_fn_earley_parse g toks)); (let forest := __k_lv_41; (do let __k_lv_43 ← (let __k_scrut_42 := (forest).root; (match __k_scrut_42 with | (Option.some _) => (pure "ok") | Option.none => (pure "fail"))); (let status := __k_lv_43; (let seg := (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "sppf:" status) ":n=") (toString ((__kayo_fn_sppf_node_count forest) : Int))) ":f=") (toString ((forest).farthest_col : Int))) ";"); (KayoBody.lift (__kayo_fn_run_stmts rest ({ st with out := (KayoConcat.kConcat (st).out seg) } : CaseState) execute))))))))))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_check_earley_case (src : String) : Outcome (Except String String) :=
  (KayoBody.finish ((let __k_scrut_0 := (__kayo_fn_EarleyCase_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some (EarleyDoc.Doc ss)) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_run_stmts ss (__kayo_fn_init_case_state ) false)); KayoBody.err __k_tr_1); (pure (Except.ok "ok"))))) : KayoBody Unit Unit String (Except String String)) Except.error : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_earley_case (src : String) : Outcome (Except String String) :=
  ((let __k_scrut_0 := (__kayo_fn_EarleyCase_parse_str src); (match __k_scrut_0 with | Option.none => (pure (Except.error "parse-error")) | (Option.some (EarleyDoc.Doc ss)) => (KayoBody.lift (__kayo_fn_run_stmts ss (__kayo_fn_init_case_state ) true)))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_law_nullable_step_commutative (__kayo_hooks : __KayoHooks) (a : Bool) (b : Bool) : Outcome Bool :=
  (pure ((__kayo_fn_nullable_step_bool a b) == (__kayo_fn_nullable_step_bool b a)))

def law_nullable_step_commutative : Prop :=
  ∀ (a : Bool) (b : Bool), __kayo_law_nullable_step_commutative __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_nullable_step_idempotent (__kayo_hooks : __KayoHooks) (a : Bool) : Outcome Bool :=
  (pure ((__kayo_fn_nullable_step_bool a a) == a))

def law_nullable_step_idempotent : Prop :=
  ∀ (a : Bool), __kayo_law_nullable_step_idempotent __KayoHooks.empty a = Outcome.ok true

def __kayo_law_nullable_seq_commutative (__kayo_hooks : __KayoHooks) (a : Bool) (b : Bool) : Outcome Bool :=
  (pure ((__kayo_fn_nullable_seq_bool a b) == (__kayo_fn_nullable_seq_bool b a)))

def law_nullable_seq_commutative : Prop :=
  ∀ (a : Bool) (b : Bool), __kayo_law_nullable_seq_commutative __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_nullable_seq_idempotent (__kayo_hooks : __KayoHooks) (a : Bool) : Outcome Bool :=
  (pure ((__kayo_fn_nullable_seq_bool a a) == a))

def law_nullable_seq_idempotent : Prop :=
  ∀ (a : Bool), __kayo_law_nullable_seq_idempotent __KayoHooks.empty a = Outcome.ok true

def __kayo_law_nullable_flag_or_monotone (__kayo_hooks : __KayoHooks) (w : Int) (r : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (w == (0 : Int)) then pure true else (pure (w == (1 : Int)))); if __k_sc_0 then (pure (decide ((__kayo_fn_nullable_flag_or w r) >= w))) else pure true)

def law_nullable_flag_or_monotone : Prop :=
  ∀ (w : Int) (r : Int), __kayo_law_nullable_flag_or_monotone __KayoHooks.empty w r = Outcome.ok true

def __kayo_law_nullable_flag_or_idempotent (__kayo_hooks : __KayoHooks) (w : Int) (r : Int) : Outcome Bool :=
  (pure ((__kayo_fn_nullable_flag_or (__kayo_fn_nullable_flag_or w r) r) == (__kayo_fn_nullable_flag_or w r)))

def law_nullable_flag_or_idempotent : Prop :=
  ∀ (w : Int) (r : Int), __kayo_law_nullable_flag_or_idempotent __KayoHooks.empty w r = Outcome.ok true

def __kayo_law_nullable_flag_or_associative (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) (c : Int) : Outcome Bool :=
  (pure ((__kayo_fn_nullable_flag_or (__kayo_fn_nullable_flag_or a b) c) == (__kayo_fn_nullable_flag_or a (__kayo_fn_nullable_flag_or b c))))

def law_nullable_flag_or_associative : Prop :=
  ∀ (a : Int) (b : Int) (c : Int), __kayo_law_nullable_flag_or_associative __KayoHooks.empty a b c = Outcome.ok true

def __kayo_law_nullable_flag_and_antitone (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (a == (0 : Int)) then pure true else (pure (a == (1 : Int)))); if __k_sc_0 then (pure (decide ((__kayo_fn_nullable_flag_and a b) <= a))) else pure true)

def law_nullable_flag_and_antitone : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_nullable_flag_and_antitone __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_nullable_flag_and_associative (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) (c : Int) : Outcome Bool :=
  (pure ((__kayo_fn_nullable_flag_and (__kayo_fn_nullable_flag_and a b) c) == (__kayo_fn_nullable_flag_and a (__kayo_fn_nullable_flag_and b c))))

def law_nullable_flag_and_associative : Prop :=
  ∀ (a : Int) (b : Int) (c : Int), __kayo_law_nullable_flag_and_associative __KayoHooks.empty a b c = Outcome.ok true

def __kayo_law_slot_pos_bracket_is_free (__kayo_hooks : __KayoHooks) (idx : Int) (rhs_len : Int) : Outcome Bool :=
  (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_slot_position true idx rhs_len)); pure (__k_cmp_0 == (0 : Int)))

def law_slot_pos_bracket_is_free : Prop :=
  ∀ (idx : Int) (rhs_len : Int), __kayo_law_slot_pos_bracket_is_free __KayoHooks.empty idx rhs_len = Outcome.ok true

def __kayo_law_slot_pos_unit_is_both (__kayo_hooks : __KayoHooks) (idx : Int) : Outcome Bool :=
  (if (idx == (0 : Int)) then (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_slot_position false idx (1 : Int))); pure (__k_cmp_0 == (3 : Int))) else pure true)

def law_slot_pos_unit_is_both : Prop :=
  ∀ (idx : Int), __kayo_law_slot_pos_unit_is_both __KayoHooks.empty idx = Outcome.ok true

def __kayo_law_slot_pos_leftmost (__kayo_hooks : __KayoHooks) (rhs_len : Int) : Outcome Bool :=
  (if (decide (rhs_len > (1 : Int))) then (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_slot_position false (0 : Int) rhs_len)); pure (__k_cmp_0 == (1 : Int))) else pure true)

def law_slot_pos_leftmost : Prop :=
  ∀ (rhs_len : Int), __kayo_law_slot_pos_leftmost __KayoHooks.empty rhs_len = Outcome.ok true

def __kayo_law_slot_pos_rightmost (__kayo_hooks : __KayoHooks) (rhs_len : Int) : Outcome Bool :=
  (if (decide (rhs_len > (1 : Int))) then (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub rhs_len (1 : Int))); KayoLift.kLift (__kayo_checked_slot_position false __k_arg_0 rhs_len)); pure (__k_cmp_1 == (2 : Int))) else pure true)

def law_slot_pos_rightmost : Prop :=
  ∀ (rhs_len : Int), __kayo_law_slot_pos_rightmost __KayoHooks.empty rhs_len = Outcome.ok true

def __kayo_law_slot_pos_middle_is_free (__kayo_hooks : __KayoHooks) (idx : Int) (rhs_len : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (if (decide (idx > (0 : Int))) then (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kSub rhs_len (1 : Int))); pure (decide (idx < __k_cmp_0))) else pure false); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_slot_position false idx rhs_len)); pure (__k_cmp_2 == (0 : Int))) else pure true)

def law_slot_pos_middle_is_free : Prop :=
  ∀ (idx : Int) (rhs_len : Int), __kayo_law_slot_pos_middle_is_free __KayoHooks.empty idx rhs_len = Outcome.ok true

def __kayo_law_span_valid_merge (__kayo_hooks : __KayoHooks) (s1 : Int) (e1 : Int) (s2 : Int) (e2 : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_valid_span s1 e1) then (pure (__kayo_fn_valid_span s2 e2)) else pure false); if __k_sc_0 then (pure (e1 == s2)) else pure false); if __k_sc_1 then (pure (__kayo_fn_valid_span s1 e2)) else pure true)

def law_span_valid_merge : Prop :=
  ∀ (s1 : Int) (e1 : Int) (s2 : Int) (e2 : Int), __kayo_law_span_valid_merge __KayoHooks.empty s1 e1 s2 e2 = Outcome.ok true

def __kayo_law_span_empty_valid (__kayo_hooks : __KayoHooks) (k : Int) : Outcome Bool :=
  (if (decide (k >= (0 : Int))) then (pure (__kayo_fn_valid_span k k)) else pure true)

def law_span_empty_valid : Prop :=
  ∀ (k : Int), __kayo_law_span_empty_valid __KayoHooks.empty k = Outcome.ok true

def __kayo_law_flip_assoc_involutive (__kayo_hooks : __KayoHooks) (a : Int) : Outcome Bool :=
  (pure ((__kayo_fn_flip_assoc (__kayo_fn_flip_assoc a)) == a))

def law_flip_assoc_involutive : Prop :=
  ∀ (a : Int), __kayo_law_flip_assoc_involutive __KayoHooks.empty a = Outcome.ok true

def __kayo_law_flip_slot_pos_involutive (__kayo_hooks : __KayoHooks) (p : Int) : Outcome Bool :=
  (pure ((__kayo_fn_flip_slot_pos (__kayo_fn_flip_slot_pos p)) == p))

def law_flip_slot_pos_involutive : Prop :=
  ∀ (p : Int), __kayo_law_flip_slot_pos_involutive __KayoHooks.empty p = Outcome.ok true

def __kayo_law_free_slot_never_rejects (__kayo_hooks : __KayoHooks) (pid : Int) (assoc : Int) (cid : Int) : Outcome Bool :=
  (pure (!(__kayo_fn_assoc_rejects_self pid assoc (0 : Int) cid)))

def law_free_slot_never_rejects : Prop :=
  ∀ (pid : Int) (assoc : Int) (cid : Int), __kayo_law_free_slot_never_rejects __KayoHooks.empty pid assoc cid = Outcome.ok true

def __kayo_law_unit_slot_never_rejects_assoc (__kayo_hooks : __KayoHooks) (pid : Int) (assoc : Int) (cid : Int) : Outcome Bool :=
  (pure (!(__kayo_fn_assoc_rejects_self pid assoc (3 : Int) cid)))

def law_unit_slot_never_rejects_assoc : Prop :=
  ∀ (pid : Int) (assoc : Int) (cid : Int), __kayo_law_unit_slot_never_rejects_assoc __KayoHooks.empty pid assoc cid = Outcome.ok true

def __kayo_law_assoc_flip_symmetry (__kayo_hooks : __KayoHooks) (pid : Int) (assoc : Int) (pos : Int) (cid : Int) : Outcome Bool :=
  (pure ((__kayo_fn_assoc_rejects_self pid (__kayo_fn_flip_assoc assoc) (__kayo_fn_flip_slot_pos pos) cid) == (__kayo_fn_assoc_rejects_self pid assoc pos cid)))

def law_assoc_flip_symmetry : Prop :=
  ∀ (pid : Int) (assoc : Int) (pos : Int) (cid : Int), __kayo_law_assoc_flip_symmetry __KayoHooks.empty pid assoc pos cid = Outcome.ok true

def __kayo_law_assoc_reject_requires_same_id (__kayo_hooks : __KayoHooks) (pid : Int) (assoc : Int) (pos : Int) (cid : Int) : Outcome Bool :=
  (if (__kayo_fn_assoc_rejects_self pid assoc pos cid) then (pure (pid == cid)) else pure true)

def law_assoc_reject_requires_same_id : Prop :=
  ∀ (pid : Int) (assoc : Int) (pos : Int) (cid : Int), __kayo_law_assoc_reject_requires_same_id __KayoHooks.empty pid assoc pos cid = Outcome.ok true

def __kayo_law_assoc_reject_requires_outer_edge (__kayo_hooks : __KayoHooks) (pid : Int) (assoc : Int) (pos : Int) (cid : Int) : Outcome Bool :=
  (if (__kayo_fn_assoc_rejects_self pid assoc pos cid) then (if (pos == (1 : Int)) then pure true else (pure (pos == (2 : Int)))) else pure true)

def law_assoc_reject_requires_outer_edge : Prop :=
  ∀ (pid : Int) (assoc : Int) (pos : Int) (cid : Int), __kayo_law_assoc_reject_requires_outer_edge __KayoHooks.empty pid assoc pos cid = Outcome.ok true

def __kayo_law_pref_rank_bounds (__kayo_hooks : __KayoHooks) (pref : Bool) (av : Bool) : Outcome Bool :=
  (do let __k_sc_2 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_pref_rank pref av)); let __k_cmp_1 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (decide (__k_cmp_0 >= __k_cmp_1))); if __k_sc_2 then (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_pref_rank pref av)); pure (decide (__k_cmp_3 <= (1 : Int)))) else pure false)

def law_pref_rank_bounds : Prop :=
  ∀ (pref : Bool) (av : Bool), __kayo_law_pref_rank_bounds __KayoHooks.empty pref av = Outcome.ok true

def __kayo_law_pref_beats_neutral_beats_avoid (__kayo_hooks : __KayoHooks) : Outcome Bool :=
  (do let __k_sc_2 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_pref_rank true false)); let __k_cmp_1 ← (KayoLift.kLift (__kayo_checked_pref_rank false false)); pure (decide (__k_cmp_0 > __k_cmp_1))); if __k_sc_2 then (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_pref_rank false false)); let __k_cmp_4 ← (KayoLift.kLift (__kayo_checked_pref_rank false true)); pure (decide (__k_cmp_3 > __k_cmp_4))) else pure false)

def law_pref_beats_neutral_beats_avoid : Prop :=
  __kayo_law_pref_beats_neutral_beats_avoid __KayoHooks.empty = Outcome.ok true

def __kayo_law_alt_quality_asymmetric (__kayo_hooks : __KayoHooks) (p1 : Int) (c1 : Int) (p2 : Int) (c2 : Int) : Outcome Bool :=
  (if (__kayo_fn_alt_is_better p1 c1 p2 c2) then (pure (!(__kayo_fn_alt_is_better p2 c2 p1 c1))) else pure true)

def law_alt_quality_asymmetric : Prop :=
  ∀ (p1 : Int) (c1 : Int) (p2 : Int) (c2 : Int), __kayo_law_alt_quality_asymmetric __KayoHooks.empty p1 c1 p2 c2 = Outcome.ok true

def __kayo_law_alt_quality_transitive (__kayo_hooks : __KayoHooks) (p1 : Int) (c1 : Int) (p2 : Int) (c2 : Int) (p3 : Int) (c3 : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (__kayo_fn_alt_is_better p1 c1 p2 c2) then (pure (__kayo_fn_alt_is_better p2 c2 p3 c3)) else pure false); if __k_sc_0 then (pure (__kayo_fn_alt_is_better p1 c1 p3 c3)) else pure true)

def law_alt_quality_transitive : Prop :=
  ∀ (p1 : Int) (c1 : Int) (p2 : Int) (c2 : Int) (p3 : Int) (c3 : Int), __kayo_law_alt_quality_transitive __KayoHooks.empty p1 c1 p2 c2 p3 c3 = Outcome.ok true

def __kayo_law_capped_add_monotone (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (a >= (0 : Int))) then (pure (decide (b >= (0 : Int)))) else pure false); if __k_sc_0 then (do let __k_sc_2 ← (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_checked_capped_add a b)); pure (decide (__k_cmp_1 >= (0 : Int)))); if __k_sc_2 then (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_capped_add a b)); pure (decide (__k_cmp_3 <= (1000000000 : Int)))) else pure false) else pure true)

def law_capped_add_monotone : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_capped_add_monotone __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_capped_mul_monotone (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (a >= (0 : Int))) then (pure (decide (b >= (0 : Int)))) else pure false); if __k_sc_0 then (do let __k_sc_2 ← (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_checked_capped_mul a b)); pure (decide (__k_cmp_1 >= (0 : Int)))); if __k_sc_2 then (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_capped_mul a b)); pure (decide (__k_cmp_3 <= (1000000000 : Int)))) else pure false) else pure true)

def law_capped_mul_monotone : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_capped_mul_monotone __KayoHooks.empty a b = Outcome.ok true

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (let src := "start 0;\nprod 1 : 0 -> t(1) t(2);\nparse [1, 2];\nparse [1, 3];"; (do let __k_as_1 ← (do let __k_cmp_2 ← (__kayo_fn_eval_earley_case src); pure (__k_cmp_2 == (Except.ok "ok:p1[0..2](t1@0,t2@1);noparse:1;"))); if __k_as_1 then (do let __k_as_3 ← (do let __k_cmp_4 ← (__kayo_fn_check_earley_case src); pure (__k_cmp_4 == (Except.ok "ok"))); if __k_as_3 then (do let __k_as_5 ← (do let __k_cmp_6 ← (__kayo_fn_eval_earley_case "bad syntax"); pure (__k_cmp_6 == (Except.error "parse-error"))); if __k_as_5 then (pure ()) else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed") else KayoLift.kRefuse "assertion-failed"))
  kayoFormatOutcome res


end KayoSpec.EarleySpec
