module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem v2_walk_instances_zero (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    __kayo_fn_v2_walk_instances_fuel 0 todo g seen = .timeout := rfl

theorem v2_walk_instances_raw_succ (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    runFuel kayo_v2_walk_instances_step (__k + 1) (.call_v2_walk_instances todo g seen) =
      tagOutcome kayo_v2_walk_instancesOut.ret_v2_walk_instances (KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) kayo_v2_walk_instancesOut.ret_v2_walk_instances

theorem v2_walk_instances_succ (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    __kayo_fn_v2_walk_instances_fuel (__k + 1) todo g seen = KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) := by
  unfold __kayo_fn_v2_walk_instances_fuel
  rw [v2_walk_instances_raw_succ]
  cases KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) <;> rfl

theorem v2_walk_instances_dispatch (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    runFuel kayo_v2_walk_instances_step __k (.call_v2_walk_instances todo g seen) = tagOutcome kayo_v2_walk_instancesOut.ret_v2_walk_instances (__kayo_fn_v2_walk_instances_fuel __k todo g seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_walk_instances_raw_succ, v2_walk_instances_succ]

theorem v2_walk_instances_return_tag (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) (__out : kayo_v2_walk_instancesOut)
    (__h : runFuel kayo_v2_walk_instances_step __k (.call_v2_walk_instances todo g seen) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_v2_walk_instances __v ∧ __kayo_fn_v2_walk_instances_fuel __k todo g seen = .ok __v := by
  rw [v2_walk_instances_dispatch] at __h
  cases __r : __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_walk_instances_request_eval {ε : Type} (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    KayoProg.eval (__kayo_req_v2_walk_instances (ε := ε) todo g seen) (runFuel kayo_v2_walk_instances_step __k) =
      match __kayo_fn_v2_walk_instances_fuel __k todo g seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_walk_instances KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_walk_instances_dispatch]
  cases __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rfl

theorem v2_walk_instances_request_run (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    KayoProg.run (__kayo_req_v2_walk_instances (ε := Empty) todo g seen) (runFuel kayo_v2_walk_instances_step __k) = __kayo_fn_v2_walk_instances_fuel __k todo g seen := by
  unfold KayoProg.run
  rw [v2_walk_instances_request_eval]
  cases __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rfl


theorem kind_mark_zero (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    __kayo_fn_kind_mark_fuel 0 t decl params arity kinds = .timeout := rfl

theorem kind_mark_raw_succ (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    runFuel kayo_kind_mark_step (__k + 1) (.call_kind_mark t decl params arity kinds) =
      tagOutcome kayo_kind_markOut.ret_kind_mark (KayoProg.run (__kayo_body_kind_mark t decl params arity kinds) (runFuel kayo_kind_mark_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_kind_mark t decl params arity kinds) (runFuel kayo_kind_mark_step __k) kayo_kind_markOut.ret_kind_mark

theorem kind_mark_succ (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    __kayo_fn_kind_mark_fuel (__k + 1) t decl params arity kinds = KayoProg.run (__kayo_body_kind_mark t decl params arity kinds) (runFuel kayo_kind_mark_step __k) := by
  unfold __kayo_fn_kind_mark_fuel
  rw [kind_mark_raw_succ]
  cases KayoProg.run (__kayo_body_kind_mark t decl params arity kinds) (runFuel kayo_kind_mark_step __k) <;> rfl

theorem kind_mark_dispatch (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    runFuel kayo_kind_mark_step __k (.call_kind_mark t decl params arity kinds) = tagOutcome kayo_kind_markOut.ret_kind_mark (__kayo_fn_kind_mark_fuel __k t decl params arity kinds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [kind_mark_raw_succ, kind_mark_succ]

theorem kind_mark_return_tag (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) (__out : kayo_kind_markOut)
    (__h : runFuel kayo_kind_mark_step __k (.call_kind_mark t decl params arity kinds) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_kind_mark __v ∧ __kayo_fn_kind_mark_fuel __k t decl params arity kinds = .ok __v := by
  rw [kind_mark_dispatch] at __h
  cases __r : __kayo_fn_kind_mark_fuel __k t decl params arity kinds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem kind_mark_request_eval {ε : Type} (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    KayoProg.eval (__kayo_req_kind_mark (ε := ε) t decl params arity kinds) (runFuel kayo_kind_mark_step __k) =
      match __kayo_fn_kind_mark_fuel __k t decl params arity kinds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_kind_mark KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, kind_mark_dispatch]
  cases __kayo_fn_kind_mark_fuel __k t decl params arity kinds <;> rfl

theorem kind_mark_request_run (__k : Nat) (t : KType) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    KayoProg.run (__kayo_req_kind_mark (ε := Empty) t decl params arity kinds) (runFuel kayo_kind_mark_step __k) = __kayo_fn_kind_mark_fuel __k t decl params arity kinds := by
  unfold KayoProg.run
  rw [kind_mark_request_eval]
  cases __kayo_fn_kind_mark_fuel __k t decl params arity kinds <;> rfl


theorem kind_mark_args_zero (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    __kayo_fn_kind_mark_args_fuel 0 args declared n decl params arity kinds = .timeout := rfl

theorem kind_mark_args_raw_succ (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    runFuel kayo_kind_mark_step (__k + 1) (.call_kind_mark_args args declared n decl params arity kinds) =
      tagOutcome kayo_kind_markOut.ret_kind_mark_args (KayoProg.run (__kayo_body_kind_mark_args args declared n decl params arity kinds) (runFuel kayo_kind_mark_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_kind_mark_args args declared n decl params arity kinds) (runFuel kayo_kind_mark_step __k) kayo_kind_markOut.ret_kind_mark_args

theorem kind_mark_args_succ (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    __kayo_fn_kind_mark_args_fuel (__k + 1) args declared n decl params arity kinds = KayoProg.run (__kayo_body_kind_mark_args args declared n decl params arity kinds) (runFuel kayo_kind_mark_step __k) := by
  unfold __kayo_fn_kind_mark_args_fuel
  rw [kind_mark_args_raw_succ]
  cases KayoProg.run (__kayo_body_kind_mark_args args declared n decl params arity kinds) (runFuel kayo_kind_mark_step __k) <;> rfl

theorem kind_mark_args_dispatch (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    runFuel kayo_kind_mark_step __k (.call_kind_mark_args args declared n decl params arity kinds) = tagOutcome kayo_kind_markOut.ret_kind_mark_args (__kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [kind_mark_args_raw_succ, kind_mark_args_succ]

theorem kind_mark_args_return_tag (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) (__out : kayo_kind_markOut)
    (__h : runFuel kayo_kind_mark_step __k (.call_kind_mark_args args declared n decl params arity kinds) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_kind_mark_args __v ∧ __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds = .ok __v := by
  rw [kind_mark_args_dispatch] at __h
  cases __r : __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem kind_mark_args_request_eval {ε : Type} (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    KayoProg.eval (__kayo_req_kind_mark_args (ε := ε) args declared n decl params arity kinds) (runFuel kayo_kind_mark_step __k) =
      match __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_kind_mark_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, kind_mark_args_dispatch]
  cases __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds <;> rfl

theorem kind_mark_args_request_run (__k : Nat) (args : (List KType)) (declared : (Option (List String))) (n : String) (decl : String) (params : (List String)) (arity : (KayoMap String (List String))) (kinds : (KayoSet String)) :
    KayoProg.run (__kayo_req_kind_mark_args (ε := Empty) args declared n decl params arity kinds) (runFuel kayo_kind_mark_step __k) = __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds := by
  unfold KayoProg.run
  rw [kind_mark_args_request_eval]
  cases __kayo_fn_kind_mark_args_fuel __k args declared n decl params arity kinds <;> rfl


theorem lent_binding_moved_zero (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    __kayo_fn_lent_binding_moved_fuel 0 pats types body env = .timeout := rfl

theorem lent_binding_moved_raw_succ (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    runFuel kayo_lent_binding_moved_step (__k + 1) (.call_lent_binding_moved pats types body env) =
      tagOutcome kayo_lent_binding_movedOut.ret_lent_binding_moved (KayoProg.run (__kayo_body_lent_binding_moved pats types body env) (runFuel kayo_lent_binding_moved_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lent_binding_moved pats types body env) (runFuel kayo_lent_binding_moved_step __k) kayo_lent_binding_movedOut.ret_lent_binding_moved

theorem lent_binding_moved_succ (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    __kayo_fn_lent_binding_moved_fuel (__k + 1) pats types body env = KayoProg.run (__kayo_body_lent_binding_moved pats types body env) (runFuel kayo_lent_binding_moved_step __k) := by
  unfold __kayo_fn_lent_binding_moved_fuel
  rw [lent_binding_moved_raw_succ]
  cases KayoProg.run (__kayo_body_lent_binding_moved pats types body env) (runFuel kayo_lent_binding_moved_step __k) <;> rfl

theorem lent_binding_moved_dispatch (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    runFuel kayo_lent_binding_moved_step __k (.call_lent_binding_moved pats types body env) = tagOutcome kayo_lent_binding_movedOut.ret_lent_binding_moved (__kayo_fn_lent_binding_moved_fuel __k pats types body env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lent_binding_moved_raw_succ, lent_binding_moved_succ]

theorem lent_binding_moved_return_tag (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) (__out : kayo_lent_binding_movedOut)
    (__h : runFuel kayo_lent_binding_moved_step __k (.call_lent_binding_moved pats types body env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_lent_binding_moved __v ∧ __kayo_fn_lent_binding_moved_fuel __k pats types body env = .ok __v := by
  rw [lent_binding_moved_dispatch] at __h
  cases __r : __kayo_fn_lent_binding_moved_fuel __k pats types body env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lent_binding_moved_request_eval {ε : Type} (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_lent_binding_moved (ε := ε) pats types body env) (runFuel kayo_lent_binding_moved_step __k) =
      match __kayo_fn_lent_binding_moved_fuel __k pats types body env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lent_binding_moved KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lent_binding_moved_dispatch]
  cases __kayo_fn_lent_binding_moved_fuel __k pats types body env <;> rfl

theorem lent_binding_moved_request_run (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (env : CheckEnv) :
    KayoProg.run (__kayo_req_lent_binding_moved (ε := Empty) pats types body env) (runFuel kayo_lent_binding_moved_step __k) = __kayo_fn_lent_binding_moved_fuel __k pats types body env := by
  unfold KayoProg.run
  rw [lent_binding_moved_request_eval]
  cases __kayo_fn_lent_binding_moved_fuel __k pats types body env <;> rfl


end KayoSpec
