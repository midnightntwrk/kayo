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

theorem linear_consts_zero (mods : (List (String × (List KTopItem)))) :
    __kayo_fn_linear_consts_fuel 0 mods = .timeout := rfl

theorem linear_consts_raw_succ (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    runFuel kayo_linear_consts_step (__k + 1) (.call_linear_consts mods) =
      tagOutcome kayo_linear_constsOut.ret_linear_consts (KayoProg.run (__kayo_body_linear_consts mods) (runFuel kayo_linear_consts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_linear_consts mods) (runFuel kayo_linear_consts_step __k) kayo_linear_constsOut.ret_linear_consts

theorem linear_consts_succ (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    __kayo_fn_linear_consts_fuel (__k + 1) mods = KayoProg.run (__kayo_body_linear_consts mods) (runFuel kayo_linear_consts_step __k) := by
  unfold __kayo_fn_linear_consts_fuel
  rw [linear_consts_raw_succ]
  cases KayoProg.run (__kayo_body_linear_consts mods) (runFuel kayo_linear_consts_step __k) <;> rfl

theorem linear_consts_dispatch (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    runFuel kayo_linear_consts_step __k (.call_linear_consts mods) = tagOutcome kayo_linear_constsOut.ret_linear_consts (__kayo_fn_linear_consts_fuel __k mods) := by
  cases __k with
  | zero => rfl
  | succ k => rw [linear_consts_raw_succ, linear_consts_succ]

theorem linear_consts_return_tag (__k : Nat) (mods : (List (String × (List KTopItem)))) (__out : kayo_linear_constsOut)
    (__h : runFuel kayo_linear_consts_step __k (.call_linear_consts mods) = .ok __out) :
    ∃ __v : (Except String (KayoMap String Int)), __out = .ret_linear_consts __v ∧ __kayo_fn_linear_consts_fuel __k mods = .ok __v := by
  rw [linear_consts_dispatch] at __h
  cases __r : __kayo_fn_linear_consts_fuel __k mods <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem linear_consts_request_eval {ε : Type} (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    KayoProg.eval (__kayo_req_linear_consts (ε := ε) mods) (runFuel kayo_linear_consts_step __k) =
      match __kayo_fn_linear_consts_fuel __k mods with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_linear_consts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, linear_consts_dispatch]
  cases __kayo_fn_linear_consts_fuel __k mods <;> rfl

theorem linear_consts_request_run (__k : Nat) (mods : (List (String × (List KTopItem)))) :
    KayoProg.run (__kayo_req_linear_consts (ε := Empty) mods) (runFuel kayo_linear_consts_step __k) = __kayo_fn_linear_consts_fuel __k mods := by
  unfold KayoProg.run
  rw [linear_consts_request_eval]
  cases __kayo_fn_linear_consts_fuel __k mods <;> rfl


theorem desugar_tests_pipes_zero (tests : (List KTestDecl)) (cs : NatScope) :
    __kayo_fn_desugar_tests_pipes_fuel 0 tests cs = .timeout := rfl

theorem desugar_tests_pipes_raw_succ (__k : Nat) (tests : (List KTestDecl)) (cs : NatScope) :
    runFuel kayo_desugar_tests_pipes_step (__k + 1) (.call_desugar_tests_pipes tests cs) =
      tagOutcome kayo_desugar_tests_pipesOut.ret_desugar_tests_pipes (KayoProg.run (__kayo_body_desugar_tests_pipes tests cs) (runFuel kayo_desugar_tests_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_tests_pipes tests cs) (runFuel kayo_desugar_tests_pipes_step __k) kayo_desugar_tests_pipesOut.ret_desugar_tests_pipes

theorem desugar_tests_pipes_succ (__k : Nat) (tests : (List KTestDecl)) (cs : NatScope) :
    __kayo_fn_desugar_tests_pipes_fuel (__k + 1) tests cs = KayoProg.run (__kayo_body_desugar_tests_pipes tests cs) (runFuel kayo_desugar_tests_pipes_step __k) := by
  unfold __kayo_fn_desugar_tests_pipes_fuel
  rw [desugar_tests_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_tests_pipes tests cs) (runFuel kayo_desugar_tests_pipes_step __k) <;> rfl

theorem desugar_tests_pipes_dispatch (__k : Nat) (tests : (List KTestDecl)) (cs : NatScope) :
    runFuel kayo_desugar_tests_pipes_step __k (.call_desugar_tests_pipes tests cs) = tagOutcome kayo_desugar_tests_pipesOut.ret_desugar_tests_pipes (__kayo_fn_desugar_tests_pipes_fuel __k tests cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_tests_pipes_raw_succ, desugar_tests_pipes_succ]

theorem desugar_tests_pipes_return_tag (__k : Nat) (tests : (List KTestDecl)) (cs : NatScope) (__out : kayo_desugar_tests_pipesOut)
    (__h : runFuel kayo_desugar_tests_pipes_step __k (.call_desugar_tests_pipes tests cs) = .ok __out) :
    ∃ __v : (Except String (List KTestDecl)), __out = .ret_desugar_tests_pipes __v ∧ __kayo_fn_desugar_tests_pipes_fuel __k tests cs = .ok __v := by
  rw [desugar_tests_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_tests_pipes_fuel __k tests cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_tests_pipes_request_eval {ε : Type} (__k : Nat) (tests : (List KTestDecl)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_tests_pipes (ε := ε) tests cs) (runFuel kayo_desugar_tests_pipes_step __k) =
      match __kayo_fn_desugar_tests_pipes_fuel __k tests cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_tests_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_tests_pipes_dispatch]
  cases __kayo_fn_desugar_tests_pipes_fuel __k tests cs <;> rfl

theorem desugar_tests_pipes_request_run (__k : Nat) (tests : (List KTestDecl)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_tests_pipes (ε := Empty) tests cs) (runFuel kayo_desugar_tests_pipes_step __k) = __kayo_fn_desugar_tests_pipes_fuel __k tests cs := by
  unfold KayoProg.run
  rw [desugar_tests_pipes_request_eval]
  cases __kayo_fn_desugar_tests_pipes_fuel __k tests cs <;> rfl


theorem type_instances_zero (decl : String) (t : KType) (env : CheckEnv) :
    __kayo_fn_type_instances_fuel 0 decl t env = .timeout := rfl

theorem type_instances_raw_succ (__k : Nat) (decl : String) (t : KType) (env : CheckEnv) :
    runFuel kayo_type_instances_step (__k + 1) (.call_type_instances decl t env) =
      tagOutcome kayo_type_instancesOut.ret_type_instances (KayoProg.run (__kayo_body_type_instances decl t env) (runFuel kayo_type_instances_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_type_instances decl t env) (runFuel kayo_type_instances_step __k) kayo_type_instancesOut.ret_type_instances

theorem type_instances_succ (__k : Nat) (decl : String) (t : KType) (env : CheckEnv) :
    __kayo_fn_type_instances_fuel (__k + 1) decl t env = KayoProg.run (__kayo_body_type_instances decl t env) (runFuel kayo_type_instances_step __k) := by
  unfold __kayo_fn_type_instances_fuel
  rw [type_instances_raw_succ]
  cases KayoProg.run (__kayo_body_type_instances decl t env) (runFuel kayo_type_instances_step __k) <;> rfl

theorem type_instances_dispatch (__k : Nat) (decl : String) (t : KType) (env : CheckEnv) :
    runFuel kayo_type_instances_step __k (.call_type_instances decl t env) = tagOutcome kayo_type_instancesOut.ret_type_instances (__kayo_fn_type_instances_fuel __k decl t env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [type_instances_raw_succ, type_instances_succ]

theorem type_instances_return_tag (__k : Nat) (decl : String) (t : KType) (env : CheckEnv) (__out : kayo_type_instancesOut)
    (__h : runFuel kayo_type_instances_step __k (.call_type_instances decl t env) = .ok __out) :
    ∃ __v : (List ElabCall), __out = .ret_type_instances __v ∧ __kayo_fn_type_instances_fuel __k decl t env = .ok __v := by
  rw [type_instances_dispatch] at __h
  cases __r : __kayo_fn_type_instances_fuel __k decl t env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem type_instances_request_eval {ε : Type} (__k : Nat) (decl : String) (t : KType) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_type_instances (ε := ε) decl t env) (runFuel kayo_type_instances_step __k) =
      match __kayo_fn_type_instances_fuel __k decl t env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_type_instances KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, type_instances_dispatch]
  cases __kayo_fn_type_instances_fuel __k decl t env <;> rfl

theorem type_instances_request_run (__k : Nat) (decl : String) (t : KType) (env : CheckEnv) :
    KayoProg.run (__kayo_req_type_instances (ε := Empty) decl t env) (runFuel kayo_type_instances_step __k) = __kayo_fn_type_instances_fuel __k decl t env := by
  unfold KayoProg.run
  rw [type_instances_request_eval]
  cases __kayo_fn_type_instances_fuel __k decl t env <;> rfl


end KayoSpec
