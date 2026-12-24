module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_stmts_pipes_zero (stmts : (List KStmt)) :
    __kayo_fn_desugar_stmts_pipes_fuel 0 stmts = .timeout := rfl

theorem desugar_stmts_pipes_raw_succ (__k : Nat) (stmts : (List KStmt)) :
    runFuel kayo_desugar_stmts_pipes_step (__k + 1) (.call_desugar_stmts_pipes stmts) =
      tagOutcome kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes (KayoProg.run (__kayo_body_desugar_stmts_pipes stmts) (runFuel kayo_desugar_stmts_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_stmts_pipes stmts) (runFuel kayo_desugar_stmts_pipes_step __k) kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes

theorem desugar_stmts_pipes_succ (__k : Nat) (stmts : (List KStmt)) :
    __kayo_fn_desugar_stmts_pipes_fuel (__k + 1) stmts = KayoProg.run (__kayo_body_desugar_stmts_pipes stmts) (runFuel kayo_desugar_stmts_pipes_step __k) := by
  unfold __kayo_fn_desugar_stmts_pipes_fuel
  rw [desugar_stmts_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_stmts_pipes stmts) (runFuel kayo_desugar_stmts_pipes_step __k) <;> rfl

theorem desugar_stmts_pipes_dispatch (__k : Nat) (stmts : (List KStmt)) :
    runFuel kayo_desugar_stmts_pipes_step __k (.call_desugar_stmts_pipes stmts) = tagOutcome kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes (__kayo_fn_desugar_stmts_pipes_fuel __k stmts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_stmts_pipes_raw_succ, desugar_stmts_pipes_succ]

theorem desugar_stmts_pipes_return_tag (__k : Nat) (stmts : (List KStmt)) (__out : kayo_desugar_stmts_pipesOut)
    (__h : runFuel kayo_desugar_stmts_pipes_step __k (.call_desugar_stmts_pipes stmts) = .ok __out) :
    ∃ __v : (Except String (List KStmt)), __out = .ret_desugar_stmts_pipes __v ∧ __kayo_fn_desugar_stmts_pipes_fuel __k stmts = .ok __v := by
  rw [desugar_stmts_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_stmts_pipes_fuel __k stmts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_stmts_pipes_request_eval {ε : Type} (__k : Nat) (stmts : (List KStmt)) :
    KayoProg.eval (__kayo_req_desugar_stmts_pipes (ε := ε) stmts) (runFuel kayo_desugar_stmts_pipes_step __k) =
      match __kayo_fn_desugar_stmts_pipes_fuel __k stmts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_stmts_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_stmts_pipes_dispatch]
  cases __kayo_fn_desugar_stmts_pipes_fuel __k stmts <;> rfl

theorem desugar_stmts_pipes_request_run (__k : Nat) (stmts : (List KStmt)) :
    KayoProg.run (__kayo_req_desugar_stmts_pipes (ε := Empty) stmts) (runFuel kayo_desugar_stmts_pipes_step __k) = __kayo_fn_desugar_stmts_pipes_fuel __k stmts := by
  unfold KayoProg.run
  rw [desugar_stmts_pipes_request_eval]
  cases __kayo_fn_desugar_stmts_pipes_fuel __k stmts <;> rfl


theorem v2_find_tape_zero (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    __kayo_fn_v2_find_tape_fuel 0 ts x groups seen = .timeout := rfl

theorem v2_find_tape_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    runFuel kayo_v2_find_tape_step (__k + 1) (.call_v2_find_tape ts x groups seen) =
      tagOutcome kayo_v2_find_tapeOut.ret_v2_find_tape (KayoProg.run (__kayo_body_v2_find_tape ts x groups seen) (runFuel kayo_v2_find_tape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_find_tape ts x groups seen) (runFuel kayo_v2_find_tape_step __k) kayo_v2_find_tapeOut.ret_v2_find_tape

theorem v2_find_tape_succ (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    __kayo_fn_v2_find_tape_fuel (__k + 1) ts x groups seen = KayoProg.run (__kayo_body_v2_find_tape ts x groups seen) (runFuel kayo_v2_find_tape_step __k) := by
  unfold __kayo_fn_v2_find_tape_fuel
  rw [v2_find_tape_raw_succ]
  cases KayoProg.run (__kayo_body_v2_find_tape ts x groups seen) (runFuel kayo_v2_find_tape_step __k) <;> rfl

theorem v2_find_tape_dispatch (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    runFuel kayo_v2_find_tape_step __k (.call_v2_find_tape ts x groups seen) = tagOutcome kayo_v2_find_tapeOut.ret_v2_find_tape (__kayo_fn_v2_find_tape_fuel __k ts x groups seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_find_tape_raw_succ, v2_find_tape_succ]

theorem v2_find_tape_return_tag (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (__out : kayo_v2_find_tapeOut)
    (__h : runFuel kayo_v2_find_tape_step __k (.call_v2_find_tape ts x groups seen) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_v2_find_tape __v ∧ __kayo_fn_v2_find_tape_fuel __k ts x groups seen = .ok __v := by
  rw [v2_find_tape_dispatch] at __h
  cases __r : __kayo_fn_v2_find_tape_fuel __k ts x groups seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_find_tape_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_find_tape (ε := ε) ts x groups seen) (runFuel kayo_v2_find_tape_step __k) =
      match __kayo_fn_v2_find_tape_fuel __k ts x groups seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_find_tape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_find_tape_dispatch]
  cases __kayo_fn_v2_find_tape_fuel __k ts x groups seen <;> rfl

theorem v2_find_tape_request_run (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_find_tape (ε := Empty) ts x groups seen) (runFuel kayo_v2_find_tape_step __k) = __kayo_fn_v2_find_tape_fuel __k ts x groups seen := by
  unfold KayoProg.run
  rw [v2_find_tape_request_eval]
  cases __kayo_fn_v2_find_tape_fuel __k ts x groups seen <;> rfl


theorem v2_nat_in_range_zero (t : KType) :
    __kayo_fn_v2_nat_in_range_fuel 0 t = .timeout := rfl

theorem v2_nat_in_range_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_in_range_step (__k + 1) (.call_v2_nat_in_range t) =
      tagOutcome kayo_v2_nat_in_rangeOut.ret_v2_nat_in_range (KayoProg.run (__kayo_body_v2_nat_in_range t) (runFuel kayo_v2_nat_in_range_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_in_range t) (runFuel kayo_v2_nat_in_range_step __k) kayo_v2_nat_in_rangeOut.ret_v2_nat_in_range

theorem v2_nat_in_range_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_in_range_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_in_range t) (runFuel kayo_v2_nat_in_range_step __k) := by
  unfold __kayo_fn_v2_nat_in_range_fuel
  rw [v2_nat_in_range_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_in_range t) (runFuel kayo_v2_nat_in_range_step __k) <;> rfl

theorem v2_nat_in_range_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_in_range_step __k (.call_v2_nat_in_range t) = tagOutcome kayo_v2_nat_in_rangeOut.ret_v2_nat_in_range (__kayo_fn_v2_nat_in_range_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_in_range_raw_succ, v2_nat_in_range_succ]

theorem v2_nat_in_range_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_in_rangeOut)
    (__h : runFuel kayo_v2_nat_in_range_step __k (.call_v2_nat_in_range t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_nat_in_range __v ∧ __kayo_fn_v2_nat_in_range_fuel __k t = .ok __v := by
  rw [v2_nat_in_range_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_in_range_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_in_range_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_in_range (ε := ε) t) (runFuel kayo_v2_nat_in_range_step __k) =
      match __kayo_fn_v2_nat_in_range_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_in_range KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_in_range_dispatch]
  cases __kayo_fn_v2_nat_in_range_fuel __k t <;> rfl

theorem v2_nat_in_range_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_in_range (ε := Empty) t) (runFuel kayo_v2_nat_in_range_step __k) = __kayo_fn_v2_nat_in_range_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_in_range_request_eval]
  cases __kayo_fn_v2_nat_in_range_fuel __k t <;> rfl


end KayoSpec
