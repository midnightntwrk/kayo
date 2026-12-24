module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem ctor_enum_name_zero (c : String) (i : UInt64) (n : UInt64) :
    __kayo_fn_ctor_enum_name_fuel 0 c i n = .timeout := rfl

theorem ctor_enum_name_raw_succ (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    runFuel kayo_ctor_enum_name_step (__k + 1) (.call_ctor_enum_name c i n) =
      tagOutcome kayo_ctor_enum_nameOut.ret_ctor_enum_name (KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) kayo_ctor_enum_nameOut.ret_ctor_enum_name

theorem ctor_enum_name_succ (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    __kayo_fn_ctor_enum_name_fuel (__k + 1) c i n = KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) := by
  unfold __kayo_fn_ctor_enum_name_fuel
  rw [ctor_enum_name_raw_succ]
  cases KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) <;> rfl

theorem ctor_enum_name_dispatch (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    runFuel kayo_ctor_enum_name_step __k (.call_ctor_enum_name c i n) = tagOutcome kayo_ctor_enum_nameOut.ret_ctor_enum_name (__kayo_fn_ctor_enum_name_fuel __k c i n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ctor_enum_name_raw_succ, ctor_enum_name_succ]

theorem ctor_enum_name_return_tag (__k : Nat) (c : String) (i : UInt64) (n : UInt64) (__out : kayo_ctor_enum_nameOut)
    (__h : runFuel kayo_ctor_enum_name_step __k (.call_ctor_enum_name c i n) = .ok __out) :
    ∃ __v : String, __out = .ret_ctor_enum_name __v ∧ __kayo_fn_ctor_enum_name_fuel __k c i n = .ok __v := by
  rw [ctor_enum_name_dispatch] at __h
  cases __r : __kayo_fn_ctor_enum_name_fuel __k c i n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ctor_enum_name_request_eval {ε : Type} (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    KayoProg.eval (__kayo_req_ctor_enum_name (ε := ε) c i n) (runFuel kayo_ctor_enum_name_step __k) =
      match __kayo_fn_ctor_enum_name_fuel __k c i n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ctor_enum_name KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ctor_enum_name_dispatch]
  cases __kayo_fn_ctor_enum_name_fuel __k c i n <;> rfl

theorem ctor_enum_name_request_run (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    KayoProg.run (__kayo_req_ctor_enum_name (ε := Empty) c i n) (runFuel kayo_ctor_enum_name_step __k) = __kayo_fn_ctor_enum_name_fuel __k c i n := by
  unfold KayoProg.run
  rw [ctor_enum_name_request_eval]
  cases __kayo_fn_ctor_enum_name_fuel __k c i n <;> rfl


theorem v2_walk_instances_zero (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    __kayo_fn_v2_walk_instances_fuel 0 todo g seen = .timeout := rfl

theorem v2_walk_instances_raw_succ (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    runFuel kayo_v2_walk_instances_step (__k + 1) (.call_v2_walk_instances todo g seen) =
      tagOutcome kayo_v2_walk_instancesOut.ret_v2_walk_instances (KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) kayo_v2_walk_instancesOut.ret_v2_walk_instances

theorem v2_walk_instances_succ (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    __kayo_fn_v2_walk_instances_fuel (__k + 1) todo g seen = KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) := by
  unfold __kayo_fn_v2_walk_instances_fuel
  rw [v2_walk_instances_raw_succ]
  cases KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) <;> rfl

theorem v2_walk_instances_dispatch (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    runFuel kayo_v2_walk_instances_step __k (.call_v2_walk_instances todo g seen) = tagOutcome kayo_v2_walk_instancesOut.ret_v2_walk_instances (__kayo_fn_v2_walk_instances_fuel __k todo g seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_walk_instances_raw_succ, v2_walk_instances_succ]

theorem v2_walk_instances_return_tag (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) (__out : kayo_v2_walk_instancesOut)
    (__h : runFuel kayo_v2_walk_instances_step __k (.call_v2_walk_instances todo g seen) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_v2_walk_instances __v ∧ __kayo_fn_v2_walk_instances_fuel __k todo g seen = .ok __v := by
  rw [v2_walk_instances_dispatch] at __h
  cases __r : __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_walk_instances_request_eval {ε : Type} (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    KayoProg.eval (__kayo_req_v2_walk_instances (ε := ε) todo g seen) (runFuel kayo_v2_walk_instances_step __k) =
      match __kayo_fn_v2_walk_instances_fuel __k todo g seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_walk_instances KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_walk_instances_dispatch]
  cases __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rfl

theorem v2_walk_instances_request_run (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    KayoProg.run (__kayo_req_v2_walk_instances (ε := Empty) todo g seen) (runFuel kayo_v2_walk_instances_step __k) = __kayo_fn_v2_walk_instances_fuel __k todo g seen := by
  unfold KayoProg.run
  rw [v2_walk_instances_request_eval]
  cases __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rfl


theorem mentions_name_zero (t : KType) (n : String) :
    __kayo_fn_mentions_name_fuel 0 t n = .timeout := rfl

theorem mentions_name_raw_succ (__k : Nat) (t : KType) (n : String) :
    runFuel kayo_mentions_name_step (__k + 1) (.call_mentions_name t n) =
      tagOutcome kayo_mentions_nameOut.ret_mentions_name (KayoProg.run (__kayo_body_mentions_name t n) (runFuel kayo_mentions_name_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mentions_name t n) (runFuel kayo_mentions_name_step __k) kayo_mentions_nameOut.ret_mentions_name

theorem mentions_name_succ (__k : Nat) (t : KType) (n : String) :
    __kayo_fn_mentions_name_fuel (__k + 1) t n = KayoProg.run (__kayo_body_mentions_name t n) (runFuel kayo_mentions_name_step __k) := by
  unfold __kayo_fn_mentions_name_fuel
  rw [mentions_name_raw_succ]
  cases KayoProg.run (__kayo_body_mentions_name t n) (runFuel kayo_mentions_name_step __k) <;> rfl

theorem mentions_name_dispatch (__k : Nat) (t : KType) (n : String) :
    runFuel kayo_mentions_name_step __k (.call_mentions_name t n) = tagOutcome kayo_mentions_nameOut.ret_mentions_name (__kayo_fn_mentions_name_fuel __k t n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mentions_name_raw_succ, mentions_name_succ]

theorem mentions_name_return_tag (__k : Nat) (t : KType) (n : String) (__out : kayo_mentions_nameOut)
    (__h : runFuel kayo_mentions_name_step __k (.call_mentions_name t n) = .ok __out) :
    ∃ __v : Bool, __out = .ret_mentions_name __v ∧ __kayo_fn_mentions_name_fuel __k t n = .ok __v := by
  rw [mentions_name_dispatch] at __h
  cases __r : __kayo_fn_mentions_name_fuel __k t n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mentions_name_request_eval {ε : Type} (__k : Nat) (t : KType) (n : String) :
    KayoProg.eval (__kayo_req_mentions_name (ε := ε) t n) (runFuel kayo_mentions_name_step __k) =
      match __kayo_fn_mentions_name_fuel __k t n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mentions_name KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mentions_name_dispatch]
  cases __kayo_fn_mentions_name_fuel __k t n <;> rfl

theorem mentions_name_request_run (__k : Nat) (t : KType) (n : String) :
    KayoProg.run (__kayo_req_mentions_name (ε := Empty) t n) (runFuel kayo_mentions_name_step __k) = __kayo_fn_mentions_name_fuel __k t n := by
  unfold KayoProg.run
  rw [mentions_name_request_eval]
  cases __kayo_fn_mentions_name_fuel __k t n <;> rfl


theorem desugar_hook_items_pipes_zero (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel 0 hs = .timeout := rfl

theorem desugar_hook_items_pipes_raw_succ (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step (__k + 1) (.call_desugar_hook_items_pipes hs) =
      tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes

theorem desugar_hook_items_pipes_succ (__k : Nat) (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel (__k + 1) hs = KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_items_pipes_fuel
  rw [desugar_hook_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) <;> rfl

theorem desugar_hook_items_pipes_dispatch (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (__kayo_fn_desugar_hook_items_pipes_fuel __k hs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_items_pipes_raw_succ, desugar_hook_items_pipes_succ]

theorem desugar_hook_items_pipes_return_tag (__k : Nat) (hs : (List KHookItem)) (__out : kayo_desugar_hook_items_pipesOut)
    (__h : runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = .ok __out) :
    ∃ __v : (Except String (List KHookItem)), __out = .ret_desugar_hook_items_pipes __v ∧ __kayo_fn_desugar_hook_items_pipes_fuel __k hs = .ok __v := by
  rw [desugar_hook_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_items_pipes_request_eval {ε : Type} (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.eval (__kayo_req_desugar_hook_items_pipes (ε := ε) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) =
      match __kayo_fn_desugar_hook_items_pipes_fuel __k hs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_items_pipes_dispatch]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl

theorem desugar_hook_items_pipes_request_run (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.run (__kayo_req_desugar_hook_items_pipes (ε := Empty) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) = __kayo_fn_desugar_hook_items_pipes_fuel __k hs := by
  unfold KayoProg.run
  rw [desugar_hook_items_pipes_request_eval]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl


end KayoSpec
