module
public import EarleySpec.Main
public import EarleySpec.DisambigEqns
public import EarleySpec.EarleyEqns
public import EarleySpec.NullableEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec

theorem parse_nat_loop_zero (s : String) (idx : UInt64) (len : UInt64) (acc : Int) :
    __kayo_fn_parse_nat_loop_fuel 0 s idx len acc = .timeout := rfl

theorem parse_nat_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : Int) :
    runFuel kayo_parse_nat_loop_step (__k + 1) (.call_parse_nat_loop s idx len acc) =
      tagOutcome kayo_parse_nat_loopOut.ret_parse_nat_loop (KayoProg.run (__kayo_body_parse_nat_loop s idx len acc) (runFuel kayo_parse_nat_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parse_nat_loop s idx len acc) (runFuel kayo_parse_nat_loop_step __k) kayo_parse_nat_loopOut.ret_parse_nat_loop

theorem parse_nat_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : Int) :
    __kayo_fn_parse_nat_loop_fuel (__k + 1) s idx len acc = KayoProg.run (__kayo_body_parse_nat_loop s idx len acc) (runFuel kayo_parse_nat_loop_step __k) := by
  unfold __kayo_fn_parse_nat_loop_fuel
  rw [parse_nat_loop_raw_succ]
  cases KayoProg.run (__kayo_body_parse_nat_loop s idx len acc) (runFuel kayo_parse_nat_loop_step __k) <;> rfl

theorem parse_nat_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : Int) :
    runFuel kayo_parse_nat_loop_step __k (.call_parse_nat_loop s idx len acc) = tagOutcome kayo_parse_nat_loopOut.ret_parse_nat_loop (__kayo_fn_parse_nat_loop_fuel __k s idx len acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parse_nat_loop_raw_succ, parse_nat_loop_succ]

theorem parse_nat_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : Int) (__out : kayo_parse_nat_loopOut)
    (__h : runFuel kayo_parse_nat_loop_step __k (.call_parse_nat_loop s idx len acc) = .ok __out) :
    ∃ __v : (Except String Int), __out = .ret_parse_nat_loop __v ∧ __kayo_fn_parse_nat_loop_fuel __k s idx len acc = .ok __v := by
  rw [parse_nat_loop_dispatch] at __h
  cases __r : __kayo_fn_parse_nat_loop_fuel __k s idx len acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parse_nat_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : Int) :
    KayoProg.eval (__kayo_req_parse_nat_loop (ε := ε) s idx len acc) (runFuel kayo_parse_nat_loop_step __k) =
      match __kayo_fn_parse_nat_loop_fuel __k s idx len acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parse_nat_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parse_nat_loop_dispatch]
  cases __kayo_fn_parse_nat_loop_fuel __k s idx len acc <;> rfl

theorem parse_nat_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : Int) :
    KayoProg.run (__kayo_req_parse_nat_loop (ε := Empty) s idx len acc) (runFuel kayo_parse_nat_loop_step __k) = __kayo_fn_parse_nat_loop_fuel __k s idx len acc := by
  unfold KayoProg.run
  rw [parse_nat_loop_request_eval]
  cases __kayo_fn_parse_nat_loop_fuel __k s idx len acc <;> rfl


theorem render_parse_tree_zero (t : ParseTree) :
    __kayo_fn_render_parse_tree_fuel 0 t = .timeout := rfl

theorem render_parse_tree_raw_succ (__k : Nat) (t : ParseTree) :
    runFuel kayo_render_parse_tree_step (__k + 1) (.call_render_parse_tree t) =
      tagOutcome kayo_render_parse_treeOut.ret_render_parse_tree (KayoProg.run (__kayo_body_render_parse_tree t) (runFuel kayo_render_parse_tree_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_parse_tree t) (runFuel kayo_render_parse_tree_step __k) kayo_render_parse_treeOut.ret_render_parse_tree

theorem render_parse_tree_succ (__k : Nat) (t : ParseTree) :
    __kayo_fn_render_parse_tree_fuel (__k + 1) t = KayoProg.run (__kayo_body_render_parse_tree t) (runFuel kayo_render_parse_tree_step __k) := by
  unfold __kayo_fn_render_parse_tree_fuel
  rw [render_parse_tree_raw_succ]
  cases KayoProg.run (__kayo_body_render_parse_tree t) (runFuel kayo_render_parse_tree_step __k) <;> rfl

theorem render_parse_tree_dispatch (__k : Nat) (t : ParseTree) :
    runFuel kayo_render_parse_tree_step __k (.call_render_parse_tree t) = tagOutcome kayo_render_parse_treeOut.ret_render_parse_tree (__kayo_fn_render_parse_tree_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_parse_tree_raw_succ, render_parse_tree_succ]

theorem render_parse_tree_return_tag (__k : Nat) (t : ParseTree) (__out : kayo_render_parse_treeOut)
    (__h : runFuel kayo_render_parse_tree_step __k (.call_render_parse_tree t) = .ok __out) :
    ∃ __v : String, __out = .ret_render_parse_tree __v ∧ __kayo_fn_render_parse_tree_fuel __k t = .ok __v := by
  rw [render_parse_tree_dispatch] at __h
  cases __r : __kayo_fn_render_parse_tree_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_parse_tree_request_eval {ε : Type} (__k : Nat) (t : ParseTree) :
    KayoProg.eval (__kayo_req_render_parse_tree (ε := ε) t) (runFuel kayo_render_parse_tree_step __k) =
      match __kayo_fn_render_parse_tree_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_parse_tree KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_parse_tree_dispatch]
  cases __kayo_fn_render_parse_tree_fuel __k t <;> rfl

theorem render_parse_tree_request_run (__k : Nat) (t : ParseTree) :
    KayoProg.run (__kayo_req_render_parse_tree (ε := Empty) t) (runFuel kayo_render_parse_tree_step __k) = __kayo_fn_render_parse_tree_fuel __k t := by
  unfold KayoProg.run
  rw [render_parse_tree_request_eval]
  cases __kayo_fn_render_parse_tree_fuel __k t <;> rfl


theorem render_tree_list_zero (ts : (List ParseTree)) :
    __kayo_fn_render_tree_list_fuel 0 ts = .timeout := rfl

theorem render_tree_list_raw_succ (__k : Nat) (ts : (List ParseTree)) :
    runFuel kayo_render_parse_tree_step (__k + 1) (.call_render_tree_list ts) =
      tagOutcome kayo_render_parse_treeOut.ret_render_tree_list (KayoProg.run (__kayo_body_render_tree_list ts) (runFuel kayo_render_parse_tree_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_tree_list ts) (runFuel kayo_render_parse_tree_step __k) kayo_render_parse_treeOut.ret_render_tree_list

theorem render_tree_list_succ (__k : Nat) (ts : (List ParseTree)) :
    __kayo_fn_render_tree_list_fuel (__k + 1) ts = KayoProg.run (__kayo_body_render_tree_list ts) (runFuel kayo_render_parse_tree_step __k) := by
  unfold __kayo_fn_render_tree_list_fuel
  rw [render_tree_list_raw_succ]
  cases KayoProg.run (__kayo_body_render_tree_list ts) (runFuel kayo_render_parse_tree_step __k) <;> rfl

theorem render_tree_list_dispatch (__k : Nat) (ts : (List ParseTree)) :
    runFuel kayo_render_parse_tree_step __k (.call_render_tree_list ts) = tagOutcome kayo_render_parse_treeOut.ret_render_tree_list (__kayo_fn_render_tree_list_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_tree_list_raw_succ, render_tree_list_succ]

theorem render_tree_list_return_tag (__k : Nat) (ts : (List ParseTree)) (__out : kayo_render_parse_treeOut)
    (__h : runFuel kayo_render_parse_tree_step __k (.call_render_tree_list ts) = .ok __out) :
    ∃ __v : String, __out = .ret_render_tree_list __v ∧ __kayo_fn_render_tree_list_fuel __k ts = .ok __v := by
  rw [render_tree_list_dispatch] at __h
  cases __r : __kayo_fn_render_tree_list_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_tree_list_request_eval {ε : Type} (__k : Nat) (ts : (List ParseTree)) :
    KayoProg.eval (__kayo_req_render_tree_list (ε := ε) ts) (runFuel kayo_render_parse_tree_step __k) =
      match __kayo_fn_render_tree_list_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_tree_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_tree_list_dispatch]
  cases __kayo_fn_render_tree_list_fuel __k ts <;> rfl

theorem render_tree_list_request_run (__k : Nat) (ts : (List ParseTree)) :
    KayoProg.run (__kayo_req_render_tree_list (ε := Empty) ts) (runFuel kayo_render_parse_tree_step __k) = __kayo_fn_render_tree_list_fuel __k ts := by
  unfold KayoProg.run
  rw [render_tree_list_request_eval]
  cases __kayo_fn_render_tree_list_fuel __k ts <;> rfl


end KayoSpec.EarleySpec
