module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem unsettled_zero (t : KType) :
    __kayo_fn_unsettled_fuel 0 t = .timeout := rfl

theorem unsettled_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_unsettled_step (__k + 1) (.call_unsettled t) =
      tagOutcome kayo_unsettledOut.ret_unsettled (KayoProg.run (__kayo_body_unsettled t) (runFuel kayo_unsettled_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unsettled t) (runFuel kayo_unsettled_step __k) kayo_unsettledOut.ret_unsettled

theorem unsettled_succ (__k : Nat) (t : KType) :
    __kayo_fn_unsettled_fuel (__k + 1) t = KayoProg.run (__kayo_body_unsettled t) (runFuel kayo_unsettled_step __k) := by
  unfold __kayo_fn_unsettled_fuel
  rw [unsettled_raw_succ]
  cases KayoProg.run (__kayo_body_unsettled t) (runFuel kayo_unsettled_step __k) <;> rfl

theorem unsettled_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_unsettled_step __k (.call_unsettled t) = tagOutcome kayo_unsettledOut.ret_unsettled (__kayo_fn_unsettled_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unsettled_raw_succ, unsettled_succ]

theorem unsettled_return_tag (__k : Nat) (t : KType) (__out : kayo_unsettledOut)
    (__h : runFuel kayo_unsettled_step __k (.call_unsettled t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_unsettled __v ∧ __kayo_fn_unsettled_fuel __k t = .ok __v := by
  rw [unsettled_dispatch] at __h
  cases __r : __kayo_fn_unsettled_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unsettled_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_unsettled (ε := ε) t) (runFuel kayo_unsettled_step __k) =
      match __kayo_fn_unsettled_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unsettled KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unsettled_dispatch]
  cases __kayo_fn_unsettled_fuel __k t <;> rfl

theorem unsettled_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_unsettled (ε := Empty) t) (runFuel kayo_unsettled_step __k) = __kayo_fn_unsettled_fuel __k t := by
  unfold KayoProg.run
  rw [unsettled_request_eval]
  cases __kayo_fn_unsettled_fuel __k t <;> rfl


theorem resolve_grammar_items_names_zero (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_grammar_items_names_fuel 0 ds locals env = .timeout := rfl

theorem resolve_grammar_items_names_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_grammar_items_names_step (__k + 1) (.call_resolve_grammar_items_names ds locals env) =
      tagOutcome kayo_resolve_grammar_items_namesOut.ret_resolve_grammar_items_names (KayoProg.run (__kayo_body_resolve_grammar_items_names ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_grammar_items_names ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k) kayo_resolve_grammar_items_namesOut.ret_resolve_grammar_items_names

theorem resolve_grammar_items_names_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_grammar_items_names_fuel (__k + 1) ds locals env = KayoProg.run (__kayo_body_resolve_grammar_items_names ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k) := by
  unfold __kayo_fn_resolve_grammar_items_names_fuel
  rw [resolve_grammar_items_names_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_grammar_items_names ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k) <;> rfl

theorem resolve_grammar_items_names_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_grammar_items_names_step __k (.call_resolve_grammar_items_names ds locals env) = tagOutcome kayo_resolve_grammar_items_namesOut.ret_resolve_grammar_items_names (__kayo_fn_resolve_grammar_items_names_fuel __k ds locals env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_grammar_items_names_raw_succ, resolve_grammar_items_names_succ]

theorem resolve_grammar_items_names_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) (__out : kayo_resolve_grammar_items_namesOut)
    (__h : runFuel kayo_resolve_grammar_items_names_step __k (.call_resolve_grammar_items_names ds locals env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_resolve_grammar_items_names __v ∧ __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env = .ok __v := by
  rw [resolve_grammar_items_names_dispatch] at __h
  cases __r : __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_grammar_items_names_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_grammar_items_names (ε := ε) ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k) =
      match __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_grammar_items_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_grammar_items_names_dispatch]
  cases __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env <;> rfl

theorem resolve_grammar_items_names_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_grammar_items_names (ε := Empty) ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k) = __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env := by
  unfold KayoProg.run
  rw [resolve_grammar_items_names_request_eval]
  cases __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env <;> rfl


theorem resolve_document_item_zero (it : KTopItem) (cs : NatScope) :
    __kayo_fn_resolve_document_item_fuel 0 it cs = .timeout := rfl

theorem resolve_document_item_raw_succ (__k : Nat) (it : KTopItem) (cs : NatScope) :
    runFuel kayo_resolve_document_item_step (__k + 1) (.call_resolve_document_item it cs) =
      tagOutcome kayo_resolve_document_itemOut.ret_resolve_document_item (KayoProg.run (__kayo_body_resolve_document_item it cs) (runFuel kayo_resolve_document_item_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_document_item it cs) (runFuel kayo_resolve_document_item_step __k) kayo_resolve_document_itemOut.ret_resolve_document_item

theorem resolve_document_item_succ (__k : Nat) (it : KTopItem) (cs : NatScope) :
    __kayo_fn_resolve_document_item_fuel (__k + 1) it cs = KayoProg.run (__kayo_body_resolve_document_item it cs) (runFuel kayo_resolve_document_item_step __k) := by
  unfold __kayo_fn_resolve_document_item_fuel
  rw [resolve_document_item_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_document_item it cs) (runFuel kayo_resolve_document_item_step __k) <;> rfl

theorem resolve_document_item_dispatch (__k : Nat) (it : KTopItem) (cs : NatScope) :
    runFuel kayo_resolve_document_item_step __k (.call_resolve_document_item it cs) = tagOutcome kayo_resolve_document_itemOut.ret_resolve_document_item (__kayo_fn_resolve_document_item_fuel __k it cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_document_item_raw_succ, resolve_document_item_succ]

theorem resolve_document_item_return_tag (__k : Nat) (it : KTopItem) (cs : NatScope) (__out : kayo_resolve_document_itemOut)
    (__h : runFuel kayo_resolve_document_item_step __k (.call_resolve_document_item it cs) = .ok __out) :
    ∃ __v : (Except String KTopItem), __out = .ret_resolve_document_item __v ∧ __kayo_fn_resolve_document_item_fuel __k it cs = .ok __v := by
  rw [resolve_document_item_dispatch] at __h
  cases __r : __kayo_fn_resolve_document_item_fuel __k it cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_document_item_request_eval {ε : Type} (__k : Nat) (it : KTopItem) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_document_item (ε := ε) it cs) (runFuel kayo_resolve_document_item_step __k) =
      match __kayo_fn_resolve_document_item_fuel __k it cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_document_item KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_document_item_dispatch]
  cases __kayo_fn_resolve_document_item_fuel __k it cs <;> rfl

theorem resolve_document_item_request_run (__k : Nat) (it : KTopItem) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_document_item (ε := Empty) it cs) (runFuel kayo_resolve_document_item_step __k) = __kayo_fn_resolve_document_item_fuel __k it cs := by
  unfold KayoProg.run
  rw [resolve_document_item_request_eval]
  cases __kayo_fn_resolve_document_item_fuel __k it cs <;> rfl


theorem v2_nat_negatives_zero (t : KType) :
    __kayo_fn_v2_nat_negatives_fuel 0 t = .timeout := rfl

theorem v2_nat_negatives_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_negatives_step (__k + 1) (.call_v2_nat_negatives t) =
      tagOutcome kayo_v2_nat_negativesOut.ret_v2_nat_negatives (KayoProg.run (__kayo_body_v2_nat_negatives t) (runFuel kayo_v2_nat_negatives_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_negatives t) (runFuel kayo_v2_nat_negatives_step __k) kayo_v2_nat_negativesOut.ret_v2_nat_negatives

theorem v2_nat_negatives_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_negatives_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_negatives t) (runFuel kayo_v2_nat_negatives_step __k) := by
  unfold __kayo_fn_v2_nat_negatives_fuel
  rw [v2_nat_negatives_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_negatives t) (runFuel kayo_v2_nat_negatives_step __k) <;> rfl

theorem v2_nat_negatives_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_negatives_step __k (.call_v2_nat_negatives t) = tagOutcome kayo_v2_nat_negativesOut.ret_v2_nat_negatives (__kayo_fn_v2_nat_negatives_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_negatives_raw_succ, v2_nat_negatives_succ]

theorem v2_nat_negatives_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_negativesOut)
    (__h : runFuel kayo_v2_nat_negatives_step __k (.call_v2_nat_negatives t) = .ok __out) :
    ∃ __v : (List NatForm_m5check), __out = .ret_v2_nat_negatives __v ∧ __kayo_fn_v2_nat_negatives_fuel __k t = .ok __v := by
  rw [v2_nat_negatives_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_negatives_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_negatives_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_negatives (ε := ε) t) (runFuel kayo_v2_nat_negatives_step __k) =
      match __kayo_fn_v2_nat_negatives_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_negatives KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_negatives_dispatch]
  cases __kayo_fn_v2_nat_negatives_fuel __k t <;> rfl

theorem v2_nat_negatives_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_negatives (ε := Empty) t) (runFuel kayo_v2_nat_negatives_step __k) = __kayo_fn_v2_nat_negatives_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_negatives_request_eval]
  cases __kayo_fn_v2_nat_negatives_fuel __k t <;> rfl


end KayoSpec
