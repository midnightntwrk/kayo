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

theorem consume_arms_zero (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) :
    __kayo_fn_consume_arms_fuel 0 arms x t moved res env done = .timeout := rfl

theorem consume_arms_raw_succ (__k : Nat) (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) :
    runFuel kayo_consume_arms_step (__k + 1) (.call_consume_arms arms x t moved res env done) =
      tagOutcome kayo_consume_armsOut.ret_consume_arms (KayoProg.run (__kayo_body_consume_arms arms x t moved res env done) (runFuel kayo_consume_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_arms arms x t moved res env done) (runFuel kayo_consume_arms_step __k) kayo_consume_armsOut.ret_consume_arms

theorem consume_arms_succ (__k : Nat) (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) :
    __kayo_fn_consume_arms_fuel (__k + 1) arms x t moved res env done = KayoProg.run (__kayo_body_consume_arms arms x t moved res env done) (runFuel kayo_consume_arms_step __k) := by
  unfold __kayo_fn_consume_arms_fuel
  rw [consume_arms_raw_succ]
  cases KayoProg.run (__kayo_body_consume_arms arms x t moved res env done) (runFuel kayo_consume_arms_step __k) <;> rfl

theorem consume_arms_dispatch (__k : Nat) (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) :
    runFuel kayo_consume_arms_step __k (.call_consume_arms arms x t moved res env done) = tagOutcome kayo_consume_armsOut.ret_consume_arms (__kayo_fn_consume_arms_fuel __k arms x t moved res env done) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_arms_raw_succ, consume_arms_succ]

theorem consume_arms_return_tag (__k : Nat) (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) (__out : kayo_consume_armsOut)
    (__h : runFuel kayo_consume_arms_step __k (.call_consume_arms arms x t moved res env done) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_arms __v ∧ __kayo_fn_consume_arms_fuel __k arms x t moved res env done = .ok __v := by
  rw [consume_arms_dispatch] at __h
  cases __r : __kayo_fn_consume_arms_fuel __k arms x t moved res env done <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) :
    KayoProg.eval (__kayo_req_consume_arms (ε := ε) arms x t moved res env done) (runFuel kayo_consume_arms_step __k) =
      match __kayo_fn_consume_arms_fuel __k arms x t moved res env done with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_arms_dispatch]
  cases __kayo_fn_consume_arms_fuel __k arms x t moved res env done <;> rfl

theorem consume_arms_request_run (__k : Nat) (arms : (List KMatchArm)) (x : (Option String)) (t : KType) (moved : String) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (done : (Option (KayoMap String (String × Bool)))) :
    KayoProg.run (__kayo_req_consume_arms (ε := Empty) arms x t moved res env done) (runFuel kayo_consume_arms_step __k) = __kayo_fn_consume_arms_fuel __k arms x t moved res env done := by
  unfold KayoProg.run
  rw [consume_arms_request_eval]
  cases __kayo_fn_consume_arms_fuel __k arms x t moved res env done <;> rfl


theorem consume_block_zero (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_block_fuel 0 b res env = .timeout := rfl

theorem consume_block_raw_succ (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step (__k + 1) (.call_consume_block b res env) =
      tagOutcome kayo_consume_armsOut.ret_consume_block (KayoProg.run (__kayo_body_consume_block b res env) (runFuel kayo_consume_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_block b res env) (runFuel kayo_consume_arms_step __k) kayo_consume_armsOut.ret_consume_block

theorem consume_block_succ (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_block_fuel (__k + 1) b res env = KayoProg.run (__kayo_body_consume_block b res env) (runFuel kayo_consume_arms_step __k) := by
  unfold __kayo_fn_consume_block_fuel
  rw [consume_block_raw_succ]
  cases KayoProg.run (__kayo_body_consume_block b res env) (runFuel kayo_consume_arms_step __k) <;> rfl

theorem consume_block_dispatch (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step __k (.call_consume_block b res env) = tagOutcome kayo_consume_armsOut.ret_consume_block (__kayo_fn_consume_block_fuel __k b res env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_block_raw_succ, consume_block_succ]

theorem consume_block_return_tag (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (__out : kayo_consume_armsOut)
    (__h : runFuel kayo_consume_arms_step __k (.call_consume_block b res env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_block __v ∧ __kayo_fn_consume_block_fuel __k b res env = .ok __v := by
  rw [consume_block_dispatch] at __h
  cases __r : __kayo_fn_consume_block_fuel __k b res env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_block (ε := ε) b res env) (runFuel kayo_consume_arms_step __k) =
      match __kayo_fn_consume_block_fuel __k b res env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_block_dispatch]
  cases __kayo_fn_consume_block_fuel __k b res env <;> rfl

theorem consume_block_request_run (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_block (ε := Empty) b res env) (runFuel kayo_consume_arms_step __k) = __kayo_fn_consume_block_fuel __k b res env := by
  unfold KayoProg.run
  rw [consume_block_request_eval]
  cases __kayo_fn_consume_block_fuel __k b res env <;> rfl


theorem consume_call_zero (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_call_fuel 0 n op args res env = .timeout := rfl

theorem consume_call_raw_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step (__k + 1) (.call_consume_call n op args res env) =
      tagOutcome kayo_consume_armsOut.ret_consume_call (KayoProg.run (__kayo_body_consume_call n op args res env) (runFuel kayo_consume_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_call n op args res env) (runFuel kayo_consume_arms_step __k) kayo_consume_armsOut.ret_consume_call

theorem consume_call_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_call_fuel (__k + 1) n op args res env = KayoProg.run (__kayo_body_consume_call n op args res env) (runFuel kayo_consume_arms_step __k) := by
  unfold __kayo_fn_consume_call_fuel
  rw [consume_call_raw_succ]
  cases KayoProg.run (__kayo_body_consume_call n op args res env) (runFuel kayo_consume_arms_step __k) <;> rfl

theorem consume_call_dispatch (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step __k (.call_consume_call n op args res env) = tagOutcome kayo_consume_armsOut.ret_consume_call (__kayo_fn_consume_call_fuel __k n op args res env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_call_raw_succ, consume_call_succ]

theorem consume_call_return_tag (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (__out : kayo_consume_armsOut)
    (__h : runFuel kayo_consume_arms_step __k (.call_consume_call n op args res env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_call __v ∧ __kayo_fn_consume_call_fuel __k n op args res env = .ok __v := by
  rw [consume_call_dispatch] at __h
  cases __r : __kayo_fn_consume_call_fuel __k n op args res env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_call_request_eval {ε : Type} (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_call (ε := ε) n op args res env) (runFuel kayo_consume_arms_step __k) =
      match __kayo_fn_consume_call_fuel __k n op args res env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_call_dispatch]
  cases __kayo_fn_consume_call_fuel __k n op args res env <;> rfl

theorem consume_call_request_run (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_call (ε := Empty) n op args res env) (runFuel kayo_consume_arms_step __k) = __kayo_fn_consume_call_fuel __k n op args res env := by
  unfold KayoProg.run
  rw [consume_call_request_eval]
  cases __kayo_fn_consume_call_fuel __k n op args res env <;> rfl


theorem consume_call_args_zero (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_call_args_fuel 0 n op args res env = .timeout := rfl

theorem consume_call_args_raw_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step (__k + 1) (.call_consume_call_args n op args res env) =
      tagOutcome kayo_consume_armsOut.ret_consume_call_args (KayoProg.run (__kayo_body_consume_call_args n op args res env) (runFuel kayo_consume_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_call_args n op args res env) (runFuel kayo_consume_arms_step __k) kayo_consume_armsOut.ret_consume_call_args

theorem consume_call_args_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_call_args_fuel (__k + 1) n op args res env = KayoProg.run (__kayo_body_consume_call_args n op args res env) (runFuel kayo_consume_arms_step __k) := by
  unfold __kayo_fn_consume_call_args_fuel
  rw [consume_call_args_raw_succ]
  cases KayoProg.run (__kayo_body_consume_call_args n op args res env) (runFuel kayo_consume_arms_step __k) <;> rfl

theorem consume_call_args_dispatch (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step __k (.call_consume_call_args n op args res env) = tagOutcome kayo_consume_armsOut.ret_consume_call_args (__kayo_fn_consume_call_args_fuel __k n op args res env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_call_args_raw_succ, consume_call_args_succ]

theorem consume_call_args_return_tag (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (__out : kayo_consume_armsOut)
    (__h : runFuel kayo_consume_arms_step __k (.call_consume_call_args n op args res env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_call_args __v ∧ __kayo_fn_consume_call_args_fuel __k n op args res env = .ok __v := by
  rw [consume_call_args_dispatch] at __h
  cases __r : __kayo_fn_consume_call_args_fuel __k n op args res env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_call_args_request_eval {ε : Type} (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_call_args (ε := ε) n op args res env) (runFuel kayo_consume_arms_step __k) =
      match __kayo_fn_consume_call_args_fuel __k n op args res env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_call_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_call_args_dispatch]
  cases __kayo_fn_consume_call_args_fuel __k n op args res env <;> rfl

theorem consume_call_args_request_run (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_call_args (ε := Empty) n op args res env) (runFuel kayo_consume_arms_step __k) = __kayo_fn_consume_call_args_fuel __k n op args res env := by
  unfold KayoProg.run
  rw [consume_call_args_request_eval]
  cases __kayo_fn_consume_call_args_fuel __k n op args res env <;> rfl


theorem consume_callback_zero (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_callback_fuel 0 ps ts body res env = .timeout := rfl

theorem consume_callback_raw_succ (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step (__k + 1) (.call_consume_callback ps ts body res env) =
      tagOutcome kayo_consume_armsOut.ret_consume_callback (KayoProg.run (__kayo_body_consume_callback ps ts body res env) (runFuel kayo_consume_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_callback ps ts body res env) (runFuel kayo_consume_arms_step __k) kayo_consume_armsOut.ret_consume_callback

theorem consume_callback_succ (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_callback_fuel (__k + 1) ps ts body res env = KayoProg.run (__kayo_body_consume_callback ps ts body res env) (runFuel kayo_consume_arms_step __k) := by
  unfold __kayo_fn_consume_callback_fuel
  rw [consume_callback_raw_succ]
  cases KayoProg.run (__kayo_body_consume_callback ps ts body res env) (runFuel kayo_consume_arms_step __k) <;> rfl

theorem consume_callback_dispatch (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step __k (.call_consume_callback ps ts body res env) = tagOutcome kayo_consume_armsOut.ret_consume_callback (__kayo_fn_consume_callback_fuel __k ps ts body res env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_callback_raw_succ, consume_callback_succ]

theorem consume_callback_return_tag (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (__out : kayo_consume_armsOut)
    (__h : runFuel kayo_consume_arms_step __k (.call_consume_callback ps ts body res env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_callback __v ∧ __kayo_fn_consume_callback_fuel __k ps ts body res env = .ok __v := by
  rw [consume_callback_dispatch] at __h
  cases __r : __kayo_fn_consume_callback_fuel __k ps ts body res env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_callback_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_callback (ε := ε) ps ts body res env) (runFuel kayo_consume_arms_step __k) =
      match __kayo_fn_consume_callback_fuel __k ps ts body res env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_callback KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_callback_dispatch]
  cases __kayo_fn_consume_callback_fuel __k ps ts body res env <;> rfl

theorem consume_callback_request_run (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_callback (ε := Empty) ps ts body res env) (runFuel kayo_consume_arms_step __k) = __kayo_fn_consume_callback_fuel __k ps ts body res env := by
  unfold KayoProg.run
  rw [consume_callback_request_eval]
  cases __kayo_fn_consume_callback_fuel __k ps ts body res env <;> rfl


theorem consume_expr_zero (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_expr_fuel 0 e res env = .timeout := rfl

theorem consume_expr_raw_succ (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step (__k + 1) (.call_consume_expr e res env) =
      tagOutcome kayo_consume_armsOut.ret_consume_expr (KayoProg.run (__kayo_body_consume_expr e res env) (runFuel kayo_consume_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_expr e res env) (runFuel kayo_consume_arms_step __k) kayo_consume_armsOut.ret_consume_expr

theorem consume_expr_succ (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_expr_fuel (__k + 1) e res env = KayoProg.run (__kayo_body_consume_expr e res env) (runFuel kayo_consume_arms_step __k) := by
  unfold __kayo_fn_consume_expr_fuel
  rw [consume_expr_raw_succ]
  cases KayoProg.run (__kayo_body_consume_expr e res env) (runFuel kayo_consume_arms_step __k) <;> rfl

theorem consume_expr_dispatch (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step __k (.call_consume_expr e res env) = tagOutcome kayo_consume_armsOut.ret_consume_expr (__kayo_fn_consume_expr_fuel __k e res env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_expr_raw_succ, consume_expr_succ]

theorem consume_expr_return_tag (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (__out : kayo_consume_armsOut)
    (__h : runFuel kayo_consume_arms_step __k (.call_consume_expr e res env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_expr __v ∧ __kayo_fn_consume_expr_fuel __k e res env = .ok __v := by
  rw [consume_expr_dispatch] at __h
  cases __r : __kayo_fn_consume_expr_fuel __k e res env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_expr (ε := ε) e res env) (runFuel kayo_consume_arms_step __k) =
      match __kayo_fn_consume_expr_fuel __k e res env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_expr_dispatch]
  cases __kayo_fn_consume_expr_fuel __k e res env <;> rfl

theorem consume_expr_request_run (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_expr (ε := Empty) e res env) (runFuel kayo_consume_arms_step __k) = __kayo_fn_consume_expr_fuel __k e res env := by
  unfold KayoProg.run
  rw [consume_expr_request_eval]
  cases __kayo_fn_consume_expr_fuel __k e res env <;> rfl


theorem consume_exprs_zero (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_exprs_fuel 0 es res env = .timeout := rfl

theorem consume_exprs_raw_succ (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step (__k + 1) (.call_consume_exprs es res env) =
      tagOutcome kayo_consume_armsOut.ret_consume_exprs (KayoProg.run (__kayo_body_consume_exprs es res env) (runFuel kayo_consume_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_exprs es res env) (runFuel kayo_consume_arms_step __k) kayo_consume_armsOut.ret_consume_exprs

theorem consume_exprs_succ (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_exprs_fuel (__k + 1) es res env = KayoProg.run (__kayo_body_consume_exprs es res env) (runFuel kayo_consume_arms_step __k) := by
  unfold __kayo_fn_consume_exprs_fuel
  rw [consume_exprs_raw_succ]
  cases KayoProg.run (__kayo_body_consume_exprs es res env) (runFuel kayo_consume_arms_step __k) <;> rfl

theorem consume_exprs_dispatch (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step __k (.call_consume_exprs es res env) = tagOutcome kayo_consume_armsOut.ret_consume_exprs (__kayo_fn_consume_exprs_fuel __k es res env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_exprs_raw_succ, consume_exprs_succ]

theorem consume_exprs_return_tag (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (__out : kayo_consume_armsOut)
    (__h : runFuel kayo_consume_arms_step __k (.call_consume_exprs es res env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_exprs __v ∧ __kayo_fn_consume_exprs_fuel __k es res env = .ok __v := by
  rw [consume_exprs_dispatch] at __h
  cases __r : __kayo_fn_consume_exprs_fuel __k es res env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_exprs_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_exprs (ε := ε) es res env) (runFuel kayo_consume_arms_step __k) =
      match __kayo_fn_consume_exprs_fuel __k es res env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_exprs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_exprs_dispatch]
  cases __kayo_fn_consume_exprs_fuel __k es res env <;> rfl

theorem consume_exprs_request_run (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_exprs (ε := Empty) es res env) (runFuel kayo_consume_arms_step __k) = __kayo_fn_consume_exprs_fuel __k es res env := by
  unfold KayoProg.run
  rw [consume_exprs_request_eval]
  cases __kayo_fn_consume_exprs_fuel __k es res env <;> rfl


theorem consume_stmts_zero (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_stmts_fuel 0 b res env = .timeout := rfl

theorem consume_stmts_raw_succ (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step (__k + 1) (.call_consume_stmts b res env) =
      tagOutcome kayo_consume_armsOut.ret_consume_stmts (KayoProg.run (__kayo_body_consume_stmts b res env) (runFuel kayo_consume_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_stmts b res env) (runFuel kayo_consume_arms_step __k) kayo_consume_armsOut.ret_consume_stmts

theorem consume_stmts_succ (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    __kayo_fn_consume_stmts_fuel (__k + 1) b res env = KayoProg.run (__kayo_body_consume_stmts b res env) (runFuel kayo_consume_arms_step __k) := by
  unfold __kayo_fn_consume_stmts_fuel
  rw [consume_stmts_raw_succ]
  cases KayoProg.run (__kayo_body_consume_stmts b res env) (runFuel kayo_consume_arms_step __k) <;> rfl

theorem consume_stmts_dispatch (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    runFuel kayo_consume_arms_step __k (.call_consume_stmts b res env) = tagOutcome kayo_consume_armsOut.ret_consume_stmts (__kayo_fn_consume_stmts_fuel __k b res env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_stmts_raw_succ, consume_stmts_succ]

theorem consume_stmts_return_tag (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) (__out : kayo_consume_armsOut)
    (__h : runFuel kayo_consume_arms_step __k (.call_consume_stmts b res env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_stmts __v ∧ __kayo_fn_consume_stmts_fuel __k b res env = .ok __v := by
  rw [consume_stmts_dispatch] at __h
  cases __r : __kayo_fn_consume_stmts_fuel __k b res env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_stmts_request_eval {ε : Type} (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_stmts (ε := ε) b res env) (runFuel kayo_consume_arms_step __k) =
      match __kayo_fn_consume_stmts_fuel __k b res env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_stmts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_stmts_dispatch]
  cases __kayo_fn_consume_stmts_fuel __k b res env <;> rfl

theorem consume_stmts_request_run (__k : Nat) (b : KBlock) (res : (KayoMap String (String × Bool))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_stmts (ε := Empty) b res env) (runFuel kayo_consume_arms_step __k) = __kayo_fn_consume_stmts_fuel __k b res env := by
  unfold KayoProg.run
  rw [consume_stmts_request_eval]
  cases __kayo_fn_consume_stmts_fuel __k b res env <;> rfl


end KayoSpec
