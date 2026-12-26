module
public import EarleySpec.Disambig

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec

theorem unwind_prefix_zero (nodes : (List ForestNode)) (node_id : Int) (rem : Int) :
    __kayo_fn_unwind_prefix_fuel 0 nodes node_id rem = .timeout := rfl

theorem unwind_prefix_raw_succ (__k : Nat) (nodes : (List ForestNode)) (node_id : Int) (rem : Int) :
    runFuel kayo_unwind_prefix_step (__k + 1) (.call_unwind_prefix nodes node_id rem) =
      tagOutcome kayo_unwind_prefixOut.ret_unwind_prefix (KayoProg.run (__kayo_body_unwind_prefix nodes node_id rem) (runFuel kayo_unwind_prefix_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unwind_prefix nodes node_id rem) (runFuel kayo_unwind_prefix_step __k) kayo_unwind_prefixOut.ret_unwind_prefix

theorem unwind_prefix_succ (__k : Nat) (nodes : (List ForestNode)) (node_id : Int) (rem : Int) :
    __kayo_fn_unwind_prefix_fuel (__k + 1) nodes node_id rem = KayoProg.run (__kayo_body_unwind_prefix nodes node_id rem) (runFuel kayo_unwind_prefix_step __k) := by
  unfold __kayo_fn_unwind_prefix_fuel
  rw [unwind_prefix_raw_succ]
  cases KayoProg.run (__kayo_body_unwind_prefix nodes node_id rem) (runFuel kayo_unwind_prefix_step __k) <;> rfl

theorem unwind_prefix_dispatch (__k : Nat) (nodes : (List ForestNode)) (node_id : Int) (rem : Int) :
    runFuel kayo_unwind_prefix_step __k (.call_unwind_prefix nodes node_id rem) = tagOutcome kayo_unwind_prefixOut.ret_unwind_prefix (__kayo_fn_unwind_prefix_fuel __k nodes node_id rem) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unwind_prefix_raw_succ, unwind_prefix_succ]

theorem unwind_prefix_return_tag (__k : Nat) (nodes : (List ForestNode)) (node_id : Int) (rem : Int) (__out : kayo_unwind_prefixOut)
    (__h : runFuel kayo_unwind_prefix_step __k (.call_unwind_prefix nodes node_id rem) = .ok __out) :
    ∃ __v : (List (List Int)), __out = .ret_unwind_prefix __v ∧ __kayo_fn_unwind_prefix_fuel __k nodes node_id rem = .ok __v := by
  rw [unwind_prefix_dispatch] at __h
  cases __r : __kayo_fn_unwind_prefix_fuel __k nodes node_id rem <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unwind_prefix_request_eval {ε : Type} (__k : Nat) (nodes : (List ForestNode)) (node_id : Int) (rem : Int) :
    KayoProg.eval (__kayo_req_unwind_prefix (ε := ε) nodes node_id rem) (runFuel kayo_unwind_prefix_step __k) =
      match __kayo_fn_unwind_prefix_fuel __k nodes node_id rem with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unwind_prefix KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unwind_prefix_dispatch]
  cases __kayo_fn_unwind_prefix_fuel __k nodes node_id rem <;> rfl

theorem unwind_prefix_request_run (__k : Nat) (nodes : (List ForestNode)) (node_id : Int) (rem : Int) :
    KayoProg.run (__kayo_req_unwind_prefix (ε := Empty) nodes node_id rem) (runFuel kayo_unwind_prefix_step __k) = __kayo_fn_unwind_prefix_fuel __k nodes node_id rem := by
  unfold KayoProg.run
  rw [unwind_prefix_request_eval]
  cases __kayo_fn_unwind_prefix_fuel __k nodes node_id rem <;> rfl


theorem eval_child_lists_zero (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    __kayo_fn_eval_child_lists_fuel 0 ctx prod rhs_len start «end» child_lists visiting acc = .timeout := rfl

theorem eval_child_lists_raw_succ (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    runFuel kayo_eval_child_lists_step (__k + 1) (.call_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc) =
      tagOutcome kayo_eval_child_listsOut.ret_eval_child_lists (KayoProg.run (__kayo_body_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc) (runFuel kayo_eval_child_lists_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc) (runFuel kayo_eval_child_lists_step __k) kayo_eval_child_listsOut.ret_eval_child_lists

theorem eval_child_lists_succ (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    __kayo_fn_eval_child_lists_fuel (__k + 1) ctx prod rhs_len start «end» child_lists visiting acc = KayoProg.run (__kayo_body_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc) (runFuel kayo_eval_child_lists_step __k) := by
  unfold __kayo_fn_eval_child_lists_fuel
  rw [eval_child_lists_raw_succ]
  cases KayoProg.run (__kayo_body_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc) (runFuel kayo_eval_child_lists_step __k) <;> rfl

theorem eval_child_lists_dispatch (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    runFuel kayo_eval_child_lists_step __k (.call_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc) = tagOutcome kayo_eval_child_listsOut.ret_eval_child_lists (__kayo_fn_eval_child_lists_fuel __k ctx prod rhs_len start «end» child_lists visiting acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_child_lists_raw_succ, eval_child_lists_succ]

theorem eval_child_lists_return_tag (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) (__out : kayo_eval_child_listsOut)
    (__h : runFuel kayo_eval_child_lists_step __k (.call_eval_child_lists ctx prod rhs_len start «end» child_lists visiting acc) = .ok __out) :
    ∃ __v : PackedLoopAcc, __out = .ret_eval_child_lists __v ∧ __kayo_fn_eval_child_lists_fuel __k ctx prod rhs_len start «end» child_lists visiting acc = .ok __v := by
  rw [eval_child_lists_dispatch] at __h
  cases __r : __kayo_fn_eval_child_lists_fuel __k ctx prod rhs_len start «end» child_lists visiting acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_child_lists_request_eval {ε : Type} (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    KayoProg.eval (__kayo_req_eval_child_lists (ε := ε) ctx prod rhs_len start «end» child_lists visiting acc) (runFuel kayo_eval_child_lists_step __k) =
      match __kayo_fn_eval_child_lists_fuel __k ctx prod rhs_len start «end» child_lists visiting acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_child_lists KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_child_lists_dispatch]
  cases __kayo_fn_eval_child_lists_fuel __k ctx prod rhs_len start «end» child_lists visiting acc <;> rfl

theorem eval_child_lists_request_run (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (start : Int) («end» : Int) (child_lists : (List (List Int))) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    KayoProg.run (__kayo_req_eval_child_lists (ε := Empty) ctx prod rhs_len start «end» child_lists visiting acc) (runFuel kayo_eval_child_lists_step __k) = __kayo_fn_eval_child_lists_fuel __k ctx prod rhs_len start «end» child_lists visiting acc := by
  unfold KayoProg.run
  rw [eval_child_lists_request_eval]
  cases __kayo_fn_eval_child_lists_fuel __k ctx prod rhs_len start «end» child_lists visiting acc <;> rfl


theorem eval_children_zero (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) :
    __kayo_fn_eval_children_fuel 0 ctx prod rhs_len children idx visiting acc = .timeout := rfl

theorem eval_children_raw_succ (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) :
    runFuel kayo_eval_child_lists_step (__k + 1) (.call_eval_children ctx prod rhs_len children idx visiting acc) =
      tagOutcome kayo_eval_child_listsOut.ret_eval_children (KayoProg.run (__kayo_body_eval_children ctx prod rhs_len children idx visiting acc) (runFuel kayo_eval_child_lists_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_children ctx prod rhs_len children idx visiting acc) (runFuel kayo_eval_child_lists_step __k) kayo_eval_child_listsOut.ret_eval_children

theorem eval_children_succ (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) :
    __kayo_fn_eval_children_fuel (__k + 1) ctx prod rhs_len children idx visiting acc = KayoProg.run (__kayo_body_eval_children ctx prod rhs_len children idx visiting acc) (runFuel kayo_eval_child_lists_step __k) := by
  unfold __kayo_fn_eval_children_fuel
  rw [eval_children_raw_succ]
  cases KayoProg.run (__kayo_body_eval_children ctx prod rhs_len children idx visiting acc) (runFuel kayo_eval_child_lists_step __k) <;> rfl

theorem eval_children_dispatch (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) :
    runFuel kayo_eval_child_lists_step __k (.call_eval_children ctx prod rhs_len children idx visiting acc) = tagOutcome kayo_eval_child_listsOut.ret_eval_children (__kayo_fn_eval_children_fuel __k ctx prod rhs_len children idx visiting acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_children_raw_succ, eval_children_succ]

theorem eval_children_return_tag (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) (__out : kayo_eval_child_listsOut)
    (__h : runFuel kayo_eval_child_lists_step __k (.call_eval_children ctx prod rhs_len children idx visiting acc) = .ok __out) :
    ∃ __v : ChildrenAcc, __out = .ret_eval_children __v ∧ __kayo_fn_eval_children_fuel __k ctx prod rhs_len children idx visiting acc = .ok __v := by
  rw [eval_children_dispatch] at __h
  cases __r : __kayo_fn_eval_children_fuel __k ctx prod rhs_len children idx visiting acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_children_request_eval {ε : Type} (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) :
    KayoProg.eval (__kayo_req_eval_children (ε := ε) ctx prod rhs_len children idx visiting acc) (runFuel kayo_eval_child_lists_step __k) =
      match __kayo_fn_eval_children_fuel __k ctx prod rhs_len children idx visiting acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_children KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_children_dispatch]
  cases __kayo_fn_eval_children_fuel __k ctx prod rhs_len children idx visiting acc <;> rfl

theorem eval_children_request_run (__k : Nat) (ctx : DisambigCtx) (prod : Prod) (rhs_len : Int) (children : (List Int)) (idx : Int) (visiting : (KayoSet Int)) (acc : ChildrenAcc) :
    KayoProg.run (__kayo_req_eval_children (ε := Empty) ctx prod rhs_len children idx visiting acc) (runFuel kayo_eval_child_lists_step __k) = __kayo_fn_eval_children_fuel __k ctx prod rhs_len children idx visiting acc := by
  unfold KayoProg.run
  rw [eval_children_request_eval]
  cases __kayo_fn_eval_children_fuel __k ctx prod rhs_len children idx visiting acc <;> rfl


theorem eval_node_zero (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) :
    __kayo_fn_eval_node_fuel 0 ctx node_id parent_id parent_assoc slot_pos visiting memo = .timeout := rfl

theorem eval_node_raw_succ (__k : Nat) (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) :
    runFuel kayo_eval_child_lists_step (__k + 1) (.call_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) =
      tagOutcome kayo_eval_child_listsOut.ret_eval_node (KayoProg.run (__kayo_body_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) (runFuel kayo_eval_child_lists_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) (runFuel kayo_eval_child_lists_step __k) kayo_eval_child_listsOut.ret_eval_node

theorem eval_node_succ (__k : Nat) (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) :
    __kayo_fn_eval_node_fuel (__k + 1) ctx node_id parent_id parent_assoc slot_pos visiting memo = KayoProg.run (__kayo_body_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) (runFuel kayo_eval_child_lists_step __k) := by
  unfold __kayo_fn_eval_node_fuel
  rw [eval_node_raw_succ]
  cases KayoProg.run (__kayo_body_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) (runFuel kayo_eval_child_lists_step __k) <;> rfl

theorem eval_node_dispatch (__k : Nat) (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) :
    runFuel kayo_eval_child_lists_step __k (.call_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) = tagOutcome kayo_eval_child_listsOut.ret_eval_node (__kayo_fn_eval_node_fuel __k ctx node_id parent_id parent_assoc slot_pos visiting memo) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_node_raw_succ, eval_node_succ]

theorem eval_node_return_tag (__k : Nat) (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) (__out : kayo_eval_child_listsOut)
    (__h : runFuel kayo_eval_child_lists_step __k (.call_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) = .ok __out) :
    ∃ __v : (NodeEval × (KayoMap (Int × (Int × Int)) NodeEval)), __out = .ret_eval_node __v ∧ __kayo_fn_eval_node_fuel __k ctx node_id parent_id parent_assoc slot_pos visiting memo = .ok __v := by
  rw [eval_node_dispatch] at __h
  cases __r : __kayo_fn_eval_node_fuel __k ctx node_id parent_id parent_assoc slot_pos visiting memo <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_node_request_eval {ε : Type} (__k : Nat) (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) :
    KayoProg.eval (__kayo_req_eval_node (ε := ε) ctx node_id parent_id parent_assoc slot_pos visiting memo) (runFuel kayo_eval_child_lists_step __k) =
      match __kayo_fn_eval_node_fuel __k ctx node_id parent_id parent_assoc slot_pos visiting memo with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_node KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_node_dispatch]
  cases __kayo_fn_eval_node_fuel __k ctx node_id parent_id parent_assoc slot_pos visiting memo <;> rfl

theorem eval_node_request_run (__k : Nat) (ctx : DisambigCtx) (node_id : Int) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (visiting : (KayoSet Int)) (memo : (KayoMap (Int × (Int × Int)) NodeEval)) :
    KayoProg.run (__kayo_req_eval_node (ε := Empty) ctx node_id parent_id parent_assoc slot_pos visiting memo) (runFuel kayo_eval_child_lists_step __k) = __kayo_fn_eval_node_fuel __k ctx node_id parent_id parent_assoc slot_pos visiting memo := by
  unfold KayoProg.run
  rw [eval_node_request_eval]
  cases __kayo_fn_eval_node_fuel __k ctx node_id parent_id parent_assoc slot_pos visiting memo <;> rfl


theorem eval_packeds_zero (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    __kayo_fn_eval_packeds_fuel 0 ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc = .timeout := rfl

theorem eval_packeds_raw_succ (__k : Nat) (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    runFuel kayo_eval_child_lists_step (__k + 1) (.call_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) =
      tagOutcome kayo_eval_child_listsOut.ret_eval_packeds (KayoProg.run (__kayo_body_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) (runFuel kayo_eval_child_lists_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) (runFuel kayo_eval_child_lists_step __k) kayo_eval_child_listsOut.ret_eval_packeds

theorem eval_packeds_succ (__k : Nat) (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    __kayo_fn_eval_packeds_fuel (__k + 1) ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc = KayoProg.run (__kayo_body_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) (runFuel kayo_eval_child_lists_step __k) := by
  unfold __kayo_fn_eval_packeds_fuel
  rw [eval_packeds_raw_succ]
  cases KayoProg.run (__kayo_body_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) (runFuel kayo_eval_child_lists_step __k) <;> rfl

theorem eval_packeds_dispatch (__k : Nat) (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    runFuel kayo_eval_child_lists_step __k (.call_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) = tagOutcome kayo_eval_child_listsOut.ret_eval_packeds (__kayo_fn_eval_packeds_fuel __k ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_packeds_raw_succ, eval_packeds_succ]

theorem eval_packeds_return_tag (__k : Nat) (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) (__out : kayo_eval_child_listsOut)
    (__h : runFuel kayo_eval_child_lists_step __k (.call_eval_packeds ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) = .ok __out) :
    ∃ __v : PackedLoopAcc, __out = .ret_eval_packeds __v ∧ __kayo_fn_eval_packeds_fuel __k ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc = .ok __v := by
  rw [eval_packeds_dispatch] at __h
  cases __r : __kayo_fn_eval_packeds_fuel __k ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_packeds_request_eval {ε : Type} (__k : Nat) (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    KayoProg.eval (__kayo_req_eval_packeds (ε := ε) ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) (runFuel kayo_eval_child_lists_step __k) =
      match __kayo_fn_eval_packeds_fuel __k ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_packeds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_packeds_dispatch]
  cases __kayo_fn_eval_packeds_fuel __k ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc <;> rfl

theorem eval_packeds_request_run (__k : Nat) (ctx : DisambigCtx) (parent_id : Int) (parent_assoc : Int) (slot_pos : Int) (start : Int) («end» : Int) (packeds : (List Packed)) (visiting : (KayoSet Int)) (acc : PackedLoopAcc) :
    KayoProg.run (__kayo_req_eval_packeds (ε := Empty) ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc) (runFuel kayo_eval_child_lists_step __k) = __kayo_fn_eval_packeds_fuel __k ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc := by
  unfold KayoProg.run
  rw [eval_packeds_request_eval]
  cases __kayo_fn_eval_packeds_fuel __k ctx parent_id parent_assoc slot_pos start «end» packeds visiting acc <;> rfl


end KayoSpec.EarleySpec
