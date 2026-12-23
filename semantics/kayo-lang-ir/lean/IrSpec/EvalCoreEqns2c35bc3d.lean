module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem arguments_zero (xs : (List CoreExpr)) (e : Env) (w : World) :
    __kayo_fn_arguments_fuel 0 xs e w = .timeout := rfl

theorem arguments_raw_succ (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) :
    runFuel kayo_arguments_step (__k + 1) (.call_arguments xs e w) =
      tagOutcome kayo_argumentsOut.ret_arguments (KayoProg.run (__kayo_body_arguments xs e w) (runFuel kayo_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_arguments xs e w) (runFuel kayo_arguments_step __k) kayo_argumentsOut.ret_arguments

theorem arguments_succ (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) :
    __kayo_fn_arguments_fuel (__k + 1) xs e w = KayoProg.run (__kayo_body_arguments xs e w) (runFuel kayo_arguments_step __k) := by
  unfold __kayo_fn_arguments_fuel
  rw [arguments_raw_succ]
  cases KayoProg.run (__kayo_body_arguments xs e w) (runFuel kayo_arguments_step __k) <;> rfl

theorem arguments_dispatch (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) :
    runFuel kayo_arguments_step __k (.call_arguments xs e w) = tagOutcome kayo_argumentsOut.ret_arguments (__kayo_fn_arguments_fuel __k xs e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [arguments_raw_succ, arguments_succ]

theorem arguments_return_tag (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) (__out : kayo_argumentsOut)
    (__h : runFuel kayo_arguments_step __k (.call_arguments xs e w) = .ok __out) :
    ∃ __v : (Except Exit (List CoreVal)), __out = .ret_arguments __v ∧ __kayo_fn_arguments_fuel __k xs e w = .ok __v := by
  rw [arguments_dispatch] at __h
  cases __r : __kayo_fn_arguments_fuel __k xs e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem arguments_request_eval {ε : Type} (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_arguments (ε := ε) xs e w) (runFuel kayo_arguments_step __k) =
      match __kayo_fn_arguments_fuel __k xs e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_arguments KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, arguments_dispatch]
  cases __kayo_fn_arguments_fuel __k xs e w <;> rfl

theorem arguments_request_run (__k : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_arguments (ε := Empty) xs e w) (runFuel kayo_arguments_step __k) = __kayo_fn_arguments_fuel __k xs e w := by
  unfold KayoProg.run
  rw [arguments_request_eval]
  cases __kayo_fn_arguments_fuel __k xs e w <;> rfl


theorem assign_zero (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    __kayo_fn_assign_fuel 0 fs m e w = .timeout := rfl

theorem assign_raw_succ (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    runFuel kayo_arguments_step (__k + 1) (.call_assign fs m e w) =
      tagOutcome kayo_argumentsOut.ret_assign (KayoProg.run (__kayo_body_assign fs m e w) (runFuel kayo_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_assign fs m e w) (runFuel kayo_arguments_step __k) kayo_argumentsOut.ret_assign

theorem assign_succ (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    __kayo_fn_assign_fuel (__k + 1) fs m e w = KayoProg.run (__kayo_body_assign fs m e w) (runFuel kayo_arguments_step __k) := by
  unfold __kayo_fn_assign_fuel
  rw [assign_raw_succ]
  cases KayoProg.run (__kayo_body_assign fs m e w) (runFuel kayo_arguments_step __k) <;> rfl

theorem assign_dispatch (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    runFuel kayo_arguments_step __k (.call_assign fs m e w) = tagOutcome kayo_argumentsOut.ret_assign (__kayo_fn_assign_fuel __k fs m e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [assign_raw_succ, assign_succ]

theorem assign_return_tag (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) (__out : kayo_argumentsOut)
    (__h : runFuel kayo_arguments_step __k (.call_assign fs m e w) = .ok __out) :
    ∃ __v : (Except Exit (KayoMap String CoreVal)), __out = .ret_assign __v ∧ __kayo_fn_assign_fuel __k fs m e w = .ok __v := by
  rw [assign_dispatch] at __h
  cases __r : __kayo_fn_assign_fuel __k fs m e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem assign_request_eval {ε : Type} (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_assign (ε := ε) fs m e w) (runFuel kayo_arguments_step __k) =
      match __kayo_fn_assign_fuel __k fs m e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_assign KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, assign_dispatch]
  cases __kayo_fn_assign_fuel __k fs m e w <;> rfl

theorem assign_request_run (__k : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_assign (ε := Empty) fs m e w) (runFuel kayo_arguments_step __k) = __kayo_fn_assign_fuel __k fs m e w := by
  unfold KayoProg.run
  rw [assign_request_eval]
  cases __kayo_fn_assign_fuel __k fs m e w <;> rfl


theorem eval_zero (x : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel 0 x e w = .timeout := rfl

theorem eval_raw_succ (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_arguments_step (__k + 1) (.call_eval x e w) =
      tagOutcome kayo_argumentsOut.ret_eval (KayoProg.run (__kayo_body_eval x e w) (runFuel kayo_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval x e w) (runFuel kayo_arguments_step __k) kayo_argumentsOut.ret_eval

theorem eval_succ (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (__k + 1) x e w = KayoProg.run (__kayo_body_eval x e w) (runFuel kayo_arguments_step __k) := by
  unfold __kayo_fn_eval_fuel
  rw [eval_raw_succ]
  cases KayoProg.run (__kayo_body_eval x e w) (runFuel kayo_arguments_step __k) <;> rfl

theorem eval_dispatch (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_arguments_step __k (.call_eval x e w) = tagOutcome kayo_argumentsOut.ret_eval (__kayo_fn_eval_fuel __k x e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_raw_succ, eval_succ]

theorem eval_return_tag (__k : Nat) (x : CoreExpr) (e : Env) (w : World) (__out : kayo_argumentsOut)
    (__h : runFuel kayo_arguments_step __k (.call_eval x e w) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_eval __v ∧ __kayo_fn_eval_fuel __k x e w = .ok __v := by
  rw [eval_dispatch] at __h
  cases __r : __kayo_fn_eval_fuel __k x e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_request_eval {ε : Type} (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_eval (ε := ε) x e w) (runFuel kayo_arguments_step __k) =
      match __kayo_fn_eval_fuel __k x e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_dispatch]
  cases __kayo_fn_eval_fuel __k x e w <;> rfl

theorem eval_request_run (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_eval (ε := Empty) x e w) (runFuel kayo_arguments_step __k) = __kayo_fn_eval_fuel __k x e w := by
  unfold KayoProg.run
  rw [eval_request_eval]
  cases __kayo_fn_eval_fuel __k x e w <;> rfl


theorem eval_tail_zero (x : CoreExpr) (e : Env) (w : World) (me : String) :
    __kayo_fn_eval_tail_fuel 0 x e w me = .timeout := rfl

theorem eval_tail_raw_succ (__k : Nat) (x : CoreExpr) (e : Env) (w : World) (me : String) :
    runFuel kayo_arguments_step (__k + 1) (.call_eval_tail x e w me) =
      tagOutcome kayo_argumentsOut.ret_eval_tail (KayoProg.run (__kayo_body_eval_tail x e w me) (runFuel kayo_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_tail x e w me) (runFuel kayo_arguments_step __k) kayo_argumentsOut.ret_eval_tail

theorem eval_tail_succ (__k : Nat) (x : CoreExpr) (e : Env) (w : World) (me : String) :
    __kayo_fn_eval_tail_fuel (__k + 1) x e w me = KayoProg.run (__kayo_body_eval_tail x e w me) (runFuel kayo_arguments_step __k) := by
  unfold __kayo_fn_eval_tail_fuel
  rw [eval_tail_raw_succ]
  cases KayoProg.run (__kayo_body_eval_tail x e w me) (runFuel kayo_arguments_step __k) <;> rfl

theorem eval_tail_dispatch (__k : Nat) (x : CoreExpr) (e : Env) (w : World) (me : String) :
    runFuel kayo_arguments_step __k (.call_eval_tail x e w me) = tagOutcome kayo_argumentsOut.ret_eval_tail (__kayo_fn_eval_tail_fuel __k x e w me) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_tail_raw_succ, eval_tail_succ]

theorem eval_tail_return_tag (__k : Nat) (x : CoreExpr) (e : Env) (w : World) (me : String) (__out : kayo_argumentsOut)
    (__h : runFuel kayo_arguments_step __k (.call_eval_tail x e w me) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_eval_tail __v ∧ __kayo_fn_eval_tail_fuel __k x e w me = .ok __v := by
  rw [eval_tail_dispatch] at __h
  cases __r : __kayo_fn_eval_tail_fuel __k x e w me <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_tail_request_eval {ε : Type} (__k : Nat) (x : CoreExpr) (e : Env) (w : World) (me : String) :
    KayoProg.eval (__kayo_req_eval_tail (ε := ε) x e w me) (runFuel kayo_arguments_step __k) =
      match __kayo_fn_eval_tail_fuel __k x e w me with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_tail KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_tail_dispatch]
  cases __kayo_fn_eval_tail_fuel __k x e w me <;> rfl

theorem eval_tail_request_run (__k : Nat) (x : CoreExpr) (e : Env) (w : World) (me : String) :
    KayoProg.run (__kayo_req_eval_tail (ε := Empty) x e w me) (runFuel kayo_arguments_step __k) = __kayo_fn_eval_tail_fuel __k x e w me := by
  unfold KayoProg.run
  rw [eval_tail_request_eval]
  cases __kayo_fn_eval_tail_fuel __k x e w me <;> rfl


theorem invoke_zero (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    __kayo_fn_invoke_fuel 0 n args caller w tail = .timeout := rfl

theorem invoke_raw_succ (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    runFuel kayo_arguments_step (__k + 1) (.call_invoke n args caller w tail) =
      tagOutcome kayo_argumentsOut.ret_invoke (KayoProg.run (__kayo_body_invoke n args caller w tail) (runFuel kayo_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_invoke n args caller w tail) (runFuel kayo_arguments_step __k) kayo_argumentsOut.ret_invoke

theorem invoke_succ (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    __kayo_fn_invoke_fuel (__k + 1) n args caller w tail = KayoProg.run (__kayo_body_invoke n args caller w tail) (runFuel kayo_arguments_step __k) := by
  unfold __kayo_fn_invoke_fuel
  rw [invoke_raw_succ]
  cases KayoProg.run (__kayo_body_invoke n args caller w tail) (runFuel kayo_arguments_step __k) <;> rfl

theorem invoke_dispatch (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    runFuel kayo_arguments_step __k (.call_invoke n args caller w tail) = tagOutcome kayo_argumentsOut.ret_invoke (__kayo_fn_invoke_fuel __k n args caller w tail) := by
  cases __k with
  | zero => rfl
  | succ k => rw [invoke_raw_succ, invoke_succ]

theorem invoke_return_tag (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) (__out : kayo_argumentsOut)
    (__h : runFuel kayo_arguments_step __k (.call_invoke n args caller w tail) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_invoke __v ∧ __kayo_fn_invoke_fuel __k n args caller w tail = .ok __v := by
  rw [invoke_dispatch] at __h
  cases __r : __kayo_fn_invoke_fuel __k n args caller w tail <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem invoke_request_eval {ε : Type} (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    KayoProg.eval (__kayo_req_invoke (ε := ε) n args caller w tail) (runFuel kayo_arguments_step __k) =
      match __kayo_fn_invoke_fuel __k n args caller w tail with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_invoke KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, invoke_dispatch]
  cases __kayo_fn_invoke_fuel __k n args caller w tail <;> rfl

theorem invoke_request_run (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    KayoProg.run (__kayo_req_invoke (ε := Empty) n args caller w tail) (runFuel kayo_arguments_step __k) = __kayo_fn_invoke_fuel __k n args caller w tail := by
  unfold KayoProg.run
  rw [invoke_request_eval]
  cases __kayo_fn_invoke_fuel __k n args caller w tail <;> rfl


theorem invoke_frame_zero (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    __kayo_fn_invoke_frame_fuel 0 n args caller w tail = .timeout := rfl

theorem invoke_frame_raw_succ (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    runFuel kayo_arguments_step (__k + 1) (.call_invoke_frame n args caller w tail) =
      tagOutcome kayo_argumentsOut.ret_invoke_frame (KayoProg.run (__kayo_body_invoke_frame n args caller w tail) (runFuel kayo_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_invoke_frame n args caller w tail) (runFuel kayo_arguments_step __k) kayo_argumentsOut.ret_invoke_frame

theorem invoke_frame_succ (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    __kayo_fn_invoke_frame_fuel (__k + 1) n args caller w tail = KayoProg.run (__kayo_body_invoke_frame n args caller w tail) (runFuel kayo_arguments_step __k) := by
  unfold __kayo_fn_invoke_frame_fuel
  rw [invoke_frame_raw_succ]
  cases KayoProg.run (__kayo_body_invoke_frame n args caller w tail) (runFuel kayo_arguments_step __k) <;> rfl

theorem invoke_frame_dispatch (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    runFuel kayo_arguments_step __k (.call_invoke_frame n args caller w tail) = tagOutcome kayo_argumentsOut.ret_invoke_frame (__kayo_fn_invoke_frame_fuel __k n args caller w tail) := by
  cases __k with
  | zero => rfl
  | succ k => rw [invoke_frame_raw_succ, invoke_frame_succ]

theorem invoke_frame_return_tag (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) (__out : kayo_argumentsOut)
    (__h : runFuel kayo_arguments_step __k (.call_invoke_frame n args caller w tail) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_invoke_frame __v ∧ __kayo_fn_invoke_frame_fuel __k n args caller w tail = .ok __v := by
  rw [invoke_frame_dispatch] at __h
  cases __r : __kayo_fn_invoke_frame_fuel __k n args caller w tail <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem invoke_frame_request_eval {ε : Type} (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    KayoProg.eval (__kayo_req_invoke_frame (ε := ε) n args caller w tail) (runFuel kayo_arguments_step __k) =
      match __kayo_fn_invoke_frame_fuel __k n args caller w tail with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_invoke_frame KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, invoke_frame_dispatch]
  cases __kayo_fn_invoke_frame_fuel __k n args caller w tail <;> rfl

theorem invoke_frame_request_run (__k : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    KayoProg.run (__kayo_req_invoke_frame (ε := Empty) n args caller w tail) (runFuel kayo_arguments_step __k) = __kayo_fn_invoke_frame_fuel __k n args caller w tail := by
  unfold KayoProg.run
  rw [invoke_frame_request_eval]
  cases __kayo_fn_invoke_frame_fuel __k n args caller w tail <;> rfl


theorem quantify_zero (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_quantify_fuel 0 all xs v b e w = .timeout := rfl

theorem quantify_raw_succ (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_arguments_step (__k + 1) (.call_quantify all xs v b e w) =
      tagOutcome kayo_argumentsOut.ret_quantify (KayoProg.run (__kayo_body_quantify all xs v b e w) (runFuel kayo_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_quantify all xs v b e w) (runFuel kayo_arguments_step __k) kayo_argumentsOut.ret_quantify

theorem quantify_succ (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_quantify_fuel (__k + 1) all xs v b e w = KayoProg.run (__kayo_body_quantify all xs v b e w) (runFuel kayo_arguments_step __k) := by
  unfold __kayo_fn_quantify_fuel
  rw [quantify_raw_succ]
  cases KayoProg.run (__kayo_body_quantify all xs v b e w) (runFuel kayo_arguments_step __k) <;> rfl

theorem quantify_dispatch (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_arguments_step __k (.call_quantify all xs v b e w) = tagOutcome kayo_argumentsOut.ret_quantify (__kayo_fn_quantify_fuel __k all xs v b e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [quantify_raw_succ, quantify_succ]

theorem quantify_return_tag (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) (__out : kayo_argumentsOut)
    (__h : runFuel kayo_arguments_step __k (.call_quantify all xs v b e w) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_quantify __v ∧ __kayo_fn_quantify_fuel __k all xs v b e w = .ok __v := by
  rw [quantify_dispatch] at __h
  cases __r : __kayo_fn_quantify_fuel __k all xs v b e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem quantify_request_eval {ε : Type} (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_quantify (ε := ε) all xs v b e w) (runFuel kayo_arguments_step __k) =
      match __kayo_fn_quantify_fuel __k all xs v b e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_quantify KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, quantify_dispatch]
  cases __kayo_fn_quantify_fuel __k all xs v b e w <;> rfl

theorem quantify_request_run (__k : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_quantify (ε := Empty) all xs v b e w) (runFuel kayo_arguments_step __k) = __kayo_fn_quantify_fuel __k all xs v b e w := by
  unfold KayoProg.run
  rw [quantify_request_eval]
  cases __kayo_fn_quantify_fuel __k all xs v b e w <;> rfl


theorem reduce_zero (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_reduce_fuel 0 xs z a v b e w = .timeout := rfl

theorem reduce_raw_succ (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_arguments_step (__k + 1) (.call_reduce xs z a v b e w) =
      tagOutcome kayo_argumentsOut.ret_reduce (KayoProg.run (__kayo_body_reduce xs z a v b e w) (runFuel kayo_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_reduce xs z a v b e w) (runFuel kayo_arguments_step __k) kayo_argumentsOut.ret_reduce

theorem reduce_succ (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_reduce_fuel (__k + 1) xs z a v b e w = KayoProg.run (__kayo_body_reduce xs z a v b e w) (runFuel kayo_arguments_step __k) := by
  unfold __kayo_fn_reduce_fuel
  rw [reduce_raw_succ]
  cases KayoProg.run (__kayo_body_reduce xs z a v b e w) (runFuel kayo_arguments_step __k) <;> rfl

theorem reduce_dispatch (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_arguments_step __k (.call_reduce xs z a v b e w) = tagOutcome kayo_argumentsOut.ret_reduce (__kayo_fn_reduce_fuel __k xs z a v b e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [reduce_raw_succ, reduce_succ]

theorem reduce_return_tag (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) (__out : kayo_argumentsOut)
    (__h : runFuel kayo_arguments_step __k (.call_reduce xs z a v b e w) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_reduce __v ∧ __kayo_fn_reduce_fuel __k xs z a v b e w = .ok __v := by
  rw [reduce_dispatch] at __h
  cases __r : __kayo_fn_reduce_fuel __k xs z a v b e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem reduce_request_eval {ε : Type} (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_reduce (ε := ε) xs z a v b e w) (runFuel kayo_arguments_step __k) =
      match __kayo_fn_reduce_fuel __k xs z a v b e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_reduce KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, reduce_dispatch]
  cases __kayo_fn_reduce_fuel __k xs z a v b e w <;> rfl

theorem reduce_request_run (__k : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_reduce (ε := Empty) xs z a v b e w) (runFuel kayo_arguments_step __k) = __kayo_fn_reduce_fuel __k xs z a v b e w := by
  unfold KayoProg.run
  rw [reduce_request_eval]
  cases __kayo_fn_reduce_fuel __k xs z a v b e w <;> rfl


theorem select_zero (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    __kayo_fn_select_fuel 0 arms v e w = .timeout := rfl

theorem select_raw_succ (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    runFuel kayo_arguments_step (__k + 1) (.call_select arms v e w) =
      tagOutcome kayo_argumentsOut.ret_select (KayoProg.run (__kayo_body_select arms v e w) (runFuel kayo_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_select arms v e w) (runFuel kayo_arguments_step __k) kayo_argumentsOut.ret_select

theorem select_succ (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    __kayo_fn_select_fuel (__k + 1) arms v e w = KayoProg.run (__kayo_body_select arms v e w) (runFuel kayo_arguments_step __k) := by
  unfold __kayo_fn_select_fuel
  rw [select_raw_succ]
  cases KayoProg.run (__kayo_body_select arms v e w) (runFuel kayo_arguments_step __k) <;> rfl

theorem select_dispatch (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    runFuel kayo_arguments_step __k (.call_select arms v e w) = tagOutcome kayo_argumentsOut.ret_select (__kayo_fn_select_fuel __k arms v e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [select_raw_succ, select_succ]

theorem select_return_tag (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (__out : kayo_argumentsOut)
    (__h : runFuel kayo_arguments_step __k (.call_select arms v e w) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_select __v ∧ __kayo_fn_select_fuel __k arms v e w = .ok __v := by
  rw [select_dispatch] at __h
  cases __r : __kayo_fn_select_fuel __k arms v e w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem select_request_eval {ε : Type} (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_select (ε := ε) arms v e w) (runFuel kayo_arguments_step __k) =
      match __kayo_fn_select_fuel __k arms v e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_select KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, select_dispatch]
  cases __kayo_fn_select_fuel __k arms v e w <;> rfl

theorem select_request_run (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    KayoProg.run (__kayo_req_select (ε := Empty) arms v e w) (runFuel kayo_arguments_step __k) = __kayo_fn_select_fuel __k arms v e w := by
  unfold KayoProg.run
  rw [select_request_eval]
  cases __kayo_fn_select_fuel __k arms v e w <;> rfl


theorem select_tail_zero (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) :
    __kayo_fn_select_tail_fuel 0 arms v e w me = .timeout := rfl

theorem select_tail_raw_succ (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) :
    runFuel kayo_arguments_step (__k + 1) (.call_select_tail arms v e w me) =
      tagOutcome kayo_argumentsOut.ret_select_tail (KayoProg.run (__kayo_body_select_tail arms v e w me) (runFuel kayo_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_select_tail arms v e w me) (runFuel kayo_arguments_step __k) kayo_argumentsOut.ret_select_tail

theorem select_tail_succ (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) :
    __kayo_fn_select_tail_fuel (__k + 1) arms v e w me = KayoProg.run (__kayo_body_select_tail arms v e w me) (runFuel kayo_arguments_step __k) := by
  unfold __kayo_fn_select_tail_fuel
  rw [select_tail_raw_succ]
  cases KayoProg.run (__kayo_body_select_tail arms v e w me) (runFuel kayo_arguments_step __k) <;> rfl

theorem select_tail_dispatch (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) :
    runFuel kayo_arguments_step __k (.call_select_tail arms v e w me) = tagOutcome kayo_argumentsOut.ret_select_tail (__kayo_fn_select_tail_fuel __k arms v e w me) := by
  cases __k with
  | zero => rfl
  | succ k => rw [select_tail_raw_succ, select_tail_succ]

theorem select_tail_return_tag (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) (__out : kayo_argumentsOut)
    (__h : runFuel kayo_arguments_step __k (.call_select_tail arms v e w me) = .ok __out) :
    ∃ __v : (Except Exit CoreVal), __out = .ret_select_tail __v ∧ __kayo_fn_select_tail_fuel __k arms v e w me = .ok __v := by
  rw [select_tail_dispatch] at __h
  cases __r : __kayo_fn_select_tail_fuel __k arms v e w me <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem select_tail_request_eval {ε : Type} (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) :
    KayoProg.eval (__kayo_req_select_tail (ε := ε) arms v e w me) (runFuel kayo_arguments_step __k) =
      match __kayo_fn_select_tail_fuel __k arms v e w me with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_select_tail KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, select_tail_dispatch]
  cases __kayo_fn_select_tail_fuel __k arms v e w me <;> rfl

theorem select_tail_request_run (__k : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) :
    KayoProg.run (__kayo_req_select_tail (ε := Empty) arms v e w me) (runFuel kayo_arguments_step __k) = __kayo_fn_select_tail_fuel __k arms v e w me := by
  unfold KayoProg.run
  rw [select_tail_request_eval]
  cases __kayo_fn_select_tail_fuel __k arms v e w me <;> rfl


end KayoSpec.IrSpec
