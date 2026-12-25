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

theorem resolve_machine_types_zero (mitems : (List KMachineItem)) (cs : NatScope) :
    __kayo_fn_resolve_machine_types_fuel 0 mitems cs = .timeout := rfl

theorem resolve_machine_types_raw_succ (__k : Nat) (mitems : (List KMachineItem)) (cs : NatScope) :
    runFuel kayo_resolve_machine_types_step (__k + 1) (.call_resolve_machine_types mitems cs) =
      tagOutcome kayo_resolve_machine_typesOut.ret_resolve_machine_types (KayoProg.run (__kayo_body_resolve_machine_types mitems cs) (runFuel kayo_resolve_machine_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_machine_types mitems cs) (runFuel kayo_resolve_machine_types_step __k) kayo_resolve_machine_typesOut.ret_resolve_machine_types

theorem resolve_machine_types_succ (__k : Nat) (mitems : (List KMachineItem)) (cs : NatScope) :
    __kayo_fn_resolve_machine_types_fuel (__k + 1) mitems cs = KayoProg.run (__kayo_body_resolve_machine_types mitems cs) (runFuel kayo_resolve_machine_types_step __k) := by
  unfold __kayo_fn_resolve_machine_types_fuel
  rw [resolve_machine_types_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_machine_types mitems cs) (runFuel kayo_resolve_machine_types_step __k) <;> rfl

theorem resolve_machine_types_dispatch (__k : Nat) (mitems : (List KMachineItem)) (cs : NatScope) :
    runFuel kayo_resolve_machine_types_step __k (.call_resolve_machine_types mitems cs) = tagOutcome kayo_resolve_machine_typesOut.ret_resolve_machine_types (__kayo_fn_resolve_machine_types_fuel __k mitems cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_machine_types_raw_succ, resolve_machine_types_succ]

theorem resolve_machine_types_return_tag (__k : Nat) (mitems : (List KMachineItem)) (cs : NatScope) (__out : kayo_resolve_machine_typesOut)
    (__h : runFuel kayo_resolve_machine_types_step __k (.call_resolve_machine_types mitems cs) = .ok __out) :
    ∃ __v : (Except String (List KMachineItem)), __out = .ret_resolve_machine_types __v ∧ __kayo_fn_resolve_machine_types_fuel __k mitems cs = .ok __v := by
  rw [resolve_machine_types_dispatch] at __h
  cases __r : __kayo_fn_resolve_machine_types_fuel __k mitems cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_machine_types_request_eval {ε : Type} (__k : Nat) (mitems : (List KMachineItem)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_machine_types (ε := ε) mitems cs) (runFuel kayo_resolve_machine_types_step __k) =
      match __kayo_fn_resolve_machine_types_fuel __k mitems cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_machine_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_machine_types_dispatch]
  cases __kayo_fn_resolve_machine_types_fuel __k mitems cs <;> rfl

theorem resolve_machine_types_request_run (__k : Nat) (mitems : (List KMachineItem)) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_machine_types (ε := Empty) mitems cs) (runFuel kayo_resolve_machine_types_step __k) = __kayo_fn_resolve_machine_types_fuel __k mitems cs := by
  unfold KayoProg.run
  rw [resolve_machine_types_request_eval]
  cases __kayo_fn_resolve_machine_types_fuel __k mitems cs <;> rfl


theorem desugar_law_pipes_zero (decl : KLawDecl) (cs : NatScope) :
    __kayo_fn_desugar_law_pipes_fuel 0 decl cs = .timeout := rfl

theorem desugar_law_pipes_raw_succ (__k : Nat) (decl : KLawDecl) (cs : NatScope) :
    runFuel kayo_desugar_law_pipes_step (__k + 1) (.call_desugar_law_pipes decl cs) =
      tagOutcome kayo_desugar_law_pipesOut.ret_desugar_law_pipes (KayoProg.run (__kayo_body_desugar_law_pipes decl cs) (runFuel kayo_desugar_law_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_law_pipes decl cs) (runFuel kayo_desugar_law_pipes_step __k) kayo_desugar_law_pipesOut.ret_desugar_law_pipes

theorem desugar_law_pipes_succ (__k : Nat) (decl : KLawDecl) (cs : NatScope) :
    __kayo_fn_desugar_law_pipes_fuel (__k + 1) decl cs = KayoProg.run (__kayo_body_desugar_law_pipes decl cs) (runFuel kayo_desugar_law_pipes_step __k) := by
  unfold __kayo_fn_desugar_law_pipes_fuel
  rw [desugar_law_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_law_pipes decl cs) (runFuel kayo_desugar_law_pipes_step __k) <;> rfl

theorem desugar_law_pipes_dispatch (__k : Nat) (decl : KLawDecl) (cs : NatScope) :
    runFuel kayo_desugar_law_pipes_step __k (.call_desugar_law_pipes decl cs) = tagOutcome kayo_desugar_law_pipesOut.ret_desugar_law_pipes (__kayo_fn_desugar_law_pipes_fuel __k decl cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_law_pipes_raw_succ, desugar_law_pipes_succ]

theorem desugar_law_pipes_return_tag (__k : Nat) (decl : KLawDecl) (cs : NatScope) (__out : kayo_desugar_law_pipesOut)
    (__h : runFuel kayo_desugar_law_pipes_step __k (.call_desugar_law_pipes decl cs) = .ok __out) :
    ∃ __v : (Except String KLawDecl), __out = .ret_desugar_law_pipes __v ∧ __kayo_fn_desugar_law_pipes_fuel __k decl cs = .ok __v := by
  rw [desugar_law_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_law_pipes_fuel __k decl cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_law_pipes_request_eval {ε : Type} (__k : Nat) (decl : KLawDecl) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_law_pipes (ε := ε) decl cs) (runFuel kayo_desugar_law_pipes_step __k) =
      match __kayo_fn_desugar_law_pipes_fuel __k decl cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_law_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_law_pipes_dispatch]
  cases __kayo_fn_desugar_law_pipes_fuel __k decl cs <;> rfl

theorem desugar_law_pipes_request_run (__k : Nat) (decl : KLawDecl) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_law_pipes (ε := Empty) decl cs) (runFuel kayo_desugar_law_pipes_step __k) = __kayo_fn_desugar_law_pipes_fuel __k decl cs := by
  unfold KayoProg.run
  rw [desugar_law_pipes_request_eval]
  cases __kayo_fn_desugar_law_pipes_fuel __k decl cs <;> rfl


theorem check_world2_zero (todo : (List (String × KTopItem))) (env : CheckEnv) :
    __kayo_fn_check_world2_fuel 0 todo env = .timeout := rfl

theorem check_world2_raw_succ (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    runFuel kayo_check_world2_step (__k + 1) (.call_check_world2 todo env) =
      tagOutcome kayo_check_world2Out.ret_check_world2 (KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) kayo_check_world2Out.ret_check_world2

theorem check_world2_succ (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    __kayo_fn_check_world2_fuel (__k + 1) todo env = KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) := by
  unfold __kayo_fn_check_world2_fuel
  rw [check_world2_raw_succ]
  cases KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) <;> rfl

theorem check_world2_dispatch (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    runFuel kayo_check_world2_step __k (.call_check_world2 todo env) = tagOutcome kayo_check_world2Out.ret_check_world2 (__kayo_fn_check_world2_fuel __k todo env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_world2_raw_succ, check_world2_succ]

theorem check_world2_return_tag (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) (__out : kayo_check_world2Out)
    (__h : runFuel kayo_check_world2_step __k (.call_check_world2 todo env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_world2 __v ∧ __kayo_fn_check_world2_fuel __k todo env = .ok __v := by
  rw [check_world2_dispatch] at __h
  cases __r : __kayo_fn_check_world2_fuel __k todo env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_world2_request_eval {ε : Type} (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_world2 (ε := ε) todo env) (runFuel kayo_check_world2_step __k) =
      match __kayo_fn_check_world2_fuel __k todo env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_world2 KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_world2_dispatch]
  cases __kayo_fn_check_world2_fuel __k todo env <;> rfl

theorem check_world2_request_run (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_world2 (ε := Empty) todo env) (runFuel kayo_check_world2_step __k) = __kayo_fn_check_world2_fuel __k todo env := by
  unfold KayoProg.run
  rw [check_world2_request_eval]
  cases __kayo_fn_check_world2_fuel __k todo env <;> rfl


theorem unwrap_trivial_block_zero (e : KExpr) :
    __kayo_fn_unwrap_trivial_block_fuel 0 e = .timeout := rfl

theorem unwrap_trivial_block_raw_succ (__k : Nat) (e : KExpr) :
    runFuel kayo_unwrap_trivial_block_step (__k + 1) (.call_unwrap_trivial_block e) =
      tagOutcome kayo_unwrap_trivial_blockOut.ret_unwrap_trivial_block (KayoProg.run (__kayo_body_unwrap_trivial_block e) (runFuel kayo_unwrap_trivial_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unwrap_trivial_block e) (runFuel kayo_unwrap_trivial_block_step __k) kayo_unwrap_trivial_blockOut.ret_unwrap_trivial_block

theorem unwrap_trivial_block_succ (__k : Nat) (e : KExpr) :
    __kayo_fn_unwrap_trivial_block_fuel (__k + 1) e = KayoProg.run (__kayo_body_unwrap_trivial_block e) (runFuel kayo_unwrap_trivial_block_step __k) := by
  unfold __kayo_fn_unwrap_trivial_block_fuel
  rw [unwrap_trivial_block_raw_succ]
  cases KayoProg.run (__kayo_body_unwrap_trivial_block e) (runFuel kayo_unwrap_trivial_block_step __k) <;> rfl

theorem unwrap_trivial_block_dispatch (__k : Nat) (e : KExpr) :
    runFuel kayo_unwrap_trivial_block_step __k (.call_unwrap_trivial_block e) = tagOutcome kayo_unwrap_trivial_blockOut.ret_unwrap_trivial_block (__kayo_fn_unwrap_trivial_block_fuel __k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unwrap_trivial_block_raw_succ, unwrap_trivial_block_succ]

theorem unwrap_trivial_block_return_tag (__k : Nat) (e : KExpr) (__out : kayo_unwrap_trivial_blockOut)
    (__h : runFuel kayo_unwrap_trivial_block_step __k (.call_unwrap_trivial_block e) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_unwrap_trivial_block __v ∧ __kayo_fn_unwrap_trivial_block_fuel __k e = .ok __v := by
  rw [unwrap_trivial_block_dispatch] at __h
  cases __r : __kayo_fn_unwrap_trivial_block_fuel __k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unwrap_trivial_block_request_eval {ε : Type} (__k : Nat) (e : KExpr) :
    KayoProg.eval (__kayo_req_unwrap_trivial_block (ε := ε) e) (runFuel kayo_unwrap_trivial_block_step __k) =
      match __kayo_fn_unwrap_trivial_block_fuel __k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unwrap_trivial_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unwrap_trivial_block_dispatch]
  cases __kayo_fn_unwrap_trivial_block_fuel __k e <;> rfl

theorem unwrap_trivial_block_request_run (__k : Nat) (e : KExpr) :
    KayoProg.run (__kayo_req_unwrap_trivial_block (ε := Empty) e) (runFuel kayo_unwrap_trivial_block_step __k) = __kayo_fn_unwrap_trivial_block_fuel __k e := by
  unfold KayoProg.run
  rw [unwrap_trivial_block_request_eval]
  cases __kayo_fn_unwrap_trivial_block_fuel __k e <;> rfl


end KayoSpec
