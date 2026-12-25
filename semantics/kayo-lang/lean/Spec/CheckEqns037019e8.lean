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

theorem expand_tapes_guarded_zero (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    __kayo_fn_expand_tapes_guarded_fuel 0 ts env acc check_pools visiting = .timeout := rfl

theorem expand_tapes_guarded_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    runFuel kayo_expand_tapes_guarded_step (__k + 1) (.call_expand_tapes_guarded ts env acc check_pools visiting) =
      tagOutcome kayo_expand_tapes_guardedOut.ret_expand_tapes_guarded (KayoProg.run (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) kayo_expand_tapes_guardedOut.ret_expand_tapes_guarded

theorem expand_tapes_guarded_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    __kayo_fn_expand_tapes_guarded_fuel (__k + 1) ts env acc check_pools visiting = KayoProg.run (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) := by
  unfold __kayo_fn_expand_tapes_guarded_fuel
  rw [expand_tapes_guarded_raw_succ]
  cases KayoProg.run (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) <;> rfl

theorem expand_tapes_guarded_dispatch (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    runFuel kayo_expand_tapes_guarded_step __k (.call_expand_tapes_guarded ts env acc check_pools visiting) = tagOutcome kayo_expand_tapes_guardedOut.ret_expand_tapes_guarded (__kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expand_tapes_guarded_raw_succ, expand_tapes_guarded_succ]

theorem expand_tapes_guarded_return_tag (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) (__out : kayo_expand_tapes_guardedOut)
    (__h : runFuel kayo_expand_tapes_guarded_step __k (.call_expand_tapes_guarded ts env acc check_pools visiting) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (Bool × KType))), __out = .ret_expand_tapes_guarded __v ∧ __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting = .ok __v := by
  rw [expand_tapes_guarded_dispatch] at __h
  cases __r : __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expand_tapes_guarded_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    KayoProg.eval (__kayo_req_expand_tapes_guarded (ε := ε) ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) =
      match __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expand_tapes_guarded KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expand_tapes_guarded_dispatch]
  cases __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting <;> rfl

theorem expand_tapes_guarded_request_run (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    KayoProg.run (__kayo_req_expand_tapes_guarded (ε := Empty) ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) = __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting := by
  unfold KayoProg.run
  rw [expand_tapes_guarded_request_eval]
  cases __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting <;> rfl


theorem check_field_borrow_zero (e : KExpr) (env : CheckEnv) :
    __kayo_fn_check_field_borrow_fuel 0 e env = .timeout := rfl

theorem check_field_borrow_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) :
    runFuel kayo_check_field_borrow_step (__k + 1) (.call_check_field_borrow e env) =
      tagOutcome kayo_check_field_borrowOut.ret_check_field_borrow (KayoProg.run (__kayo_body_check_field_borrow e env) (runFuel kayo_check_field_borrow_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow e env) (runFuel kayo_check_field_borrow_step __k) kayo_check_field_borrowOut.ret_check_field_borrow

theorem check_field_borrow_succ (__k : Nat) (e : KExpr) (env : CheckEnv) :
    __kayo_fn_check_field_borrow_fuel (__k + 1) e env = KayoProg.run (__kayo_body_check_field_borrow e env) (runFuel kayo_check_field_borrow_step __k) := by
  unfold __kayo_fn_check_field_borrow_fuel
  rw [check_field_borrow_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow e env) (runFuel kayo_check_field_borrow_step __k) <;> rfl

theorem check_field_borrow_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) :
    runFuel kayo_check_field_borrow_step __k (.call_check_field_borrow e env) = tagOutcome kayo_check_field_borrowOut.ret_check_field_borrow (__kayo_fn_check_field_borrow_fuel __k e env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_raw_succ, check_field_borrow_succ]

theorem check_field_borrow_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (__out : kayo_check_field_borrowOut)
    (__h : runFuel kayo_check_field_borrow_step __k (.call_check_field_borrow e env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow __v ∧ __kayo_fn_check_field_borrow_fuel __k e env = .ok __v := by
  rw [check_field_borrow_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_fuel __k e env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_field_borrow (ε := ε) e env) (runFuel kayo_check_field_borrow_step __k) =
      match __kayo_fn_check_field_borrow_fuel __k e env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_dispatch]
  cases __kayo_fn_check_field_borrow_fuel __k e env <;> rfl

theorem check_field_borrow_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_field_borrow (ε := Empty) e env) (runFuel kayo_check_field_borrow_step __k) = __kayo_fn_check_field_borrow_fuel __k e env := by
  unfold KayoProg.run
  rw [check_field_borrow_request_eval]
  cases __kayo_fn_check_field_borrow_fuel __k e env <;> rfl


theorem evaluation_graph_zero (mods : (List (String × (List KTopItem)))) :
    __kayo_fn_evaluation_graph_fuel 0 mods = .timeout := rfl

theorem evaluation_graph_raw_succ (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    runFuel kayo_evaluation_graph_step (__k + 1) (.call_evaluation_graph mods) =
      tagOutcome kayo_evaluation_graphOut.ret_evaluation_graph (KayoProg.run (__kayo_body_evaluation_graph mods) (runFuel kayo_evaluation_graph_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_evaluation_graph mods) (runFuel kayo_evaluation_graph_step __k) kayo_evaluation_graphOut.ret_evaluation_graph

theorem evaluation_graph_succ (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    __kayo_fn_evaluation_graph_fuel (__k + 1) mods = KayoProg.run (__kayo_body_evaluation_graph mods) (runFuel kayo_evaluation_graph_step __k) := by
  unfold __kayo_fn_evaluation_graph_fuel
  rw [evaluation_graph_raw_succ]
  cases KayoProg.run (__kayo_body_evaluation_graph mods) (runFuel kayo_evaluation_graph_step __k) <;> rfl

theorem evaluation_graph_dispatch (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    runFuel kayo_evaluation_graph_step __k (.call_evaluation_graph mods) = tagOutcome kayo_evaluation_graphOut.ret_evaluation_graph (__kayo_fn_evaluation_graph_fuel __k mods) := by
  cases __k with
  | zero => rfl
  | succ k => rw [evaluation_graph_raw_succ, evaluation_graph_succ]

theorem evaluation_graph_return_tag (__k : Nat) (mods : (List (String × (List KTopItem)))) (__out : kayo_evaluation_graphOut)
    (__h : runFuel kayo_evaluation_graph_step __k (.call_evaluation_graph mods) = .ok __out) :
    ∃ __v : (KayoMap String (List String)), __out = .ret_evaluation_graph __v ∧ __kayo_fn_evaluation_graph_fuel __k mods = .ok __v := by
  rw [evaluation_graph_dispatch] at __h
  cases __r : __kayo_fn_evaluation_graph_fuel __k mods <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem evaluation_graph_request_eval {ε : Type} (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    KayoProg.eval (__kayo_req_evaluation_graph (ε := ε) mods) (runFuel kayo_evaluation_graph_step __k) =
      match __kayo_fn_evaluation_graph_fuel __k mods with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_evaluation_graph KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, evaluation_graph_dispatch]
  cases __kayo_fn_evaluation_graph_fuel __k mods <;> rfl

theorem evaluation_graph_request_run (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    KayoProg.run (__kayo_req_evaluation_graph (ε := Empty) mods) (runFuel kayo_evaluation_graph_step __k) = __kayo_fn_evaluation_graph_fuel __k mods := by
  unfold KayoProg.run
  rw [evaluation_graph_request_eval]
  cases __kayo_fn_evaluation_graph_fuel __k mods <;> rfl


theorem qualify_import_zero («prefix» : String) (it : KTopItem) :
    __kayo_fn_qualify_import_fuel 0 «prefix» it = .timeout := rfl

theorem qualify_import_raw_succ (__k : Nat) («prefix» : String) (it : KTopItem) :
    runFuel kayo_qualify_import_step (__k + 1) (.call_qualify_import «prefix» it) =
      tagOutcome kayo_qualify_importOut.ret_qualify_import (KayoProg.run (__kayo_body_qualify_import «prefix» it) (runFuel kayo_qualify_import_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_qualify_import «prefix» it) (runFuel kayo_qualify_import_step __k) kayo_qualify_importOut.ret_qualify_import

theorem qualify_import_succ (__k : Nat) («prefix» : String) (it : KTopItem) :
    __kayo_fn_qualify_import_fuel (__k + 1) «prefix» it = KayoProg.run (__kayo_body_qualify_import «prefix» it) (runFuel kayo_qualify_import_step __k) := by
  unfold __kayo_fn_qualify_import_fuel
  rw [qualify_import_raw_succ]
  cases KayoProg.run (__kayo_body_qualify_import «prefix» it) (runFuel kayo_qualify_import_step __k) <;> rfl

theorem qualify_import_dispatch (__k : Nat) («prefix» : String) (it : KTopItem) :
    runFuel kayo_qualify_import_step __k (.call_qualify_import «prefix» it) = tagOutcome kayo_qualify_importOut.ret_qualify_import (__kayo_fn_qualify_import_fuel __k «prefix» it) := by
  cases __k with
  | zero => rfl
  | succ k => rw [qualify_import_raw_succ, qualify_import_succ]

theorem qualify_import_return_tag (__k : Nat) («prefix» : String) (it : KTopItem) (__out : kayo_qualify_importOut)
    (__h : runFuel kayo_qualify_import_step __k (.call_qualify_import «prefix» it) = .ok __out) :
    ∃ __v : KTopItem, __out = .ret_qualify_import __v ∧ __kayo_fn_qualify_import_fuel __k «prefix» it = .ok __v := by
  rw [qualify_import_dispatch] at __h
  cases __r : __kayo_fn_qualify_import_fuel __k «prefix» it <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem qualify_import_request_eval {ε : Type} (__k : Nat) («prefix» : String) (it : KTopItem) :
    KayoProg.eval (__kayo_req_qualify_import (ε := ε) «prefix» it) (runFuel kayo_qualify_import_step __k) =
      match __kayo_fn_qualify_import_fuel __k «prefix» it with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_qualify_import KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, qualify_import_dispatch]
  cases __kayo_fn_qualify_import_fuel __k «prefix» it <;> rfl

theorem qualify_import_request_run (__k : Nat) («prefix» : String) (it : KTopItem) :
    KayoProg.run (__kayo_req_qualify_import (ε := Empty) «prefix» it) (runFuel kayo_qualify_import_step __k) = __kayo_fn_qualify_import_fuel __k «prefix» it := by
  unfold KayoProg.run
  rw [qualify_import_request_eval]
  cases __kayo_fn_qualify_import_fuel __k «prefix» it <;> rfl


end KayoSpec
