module
public import Spec.Check
public import Spec.HelpersEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem wilds_zero (n : UInt64) :
    __kayo_fn_wilds_fuel 0 n = .timeout := rfl

theorem wilds_raw_succ (__k : Nat) (n : UInt64) :
    runFuel kayo_wilds_step (__k + 1) (.call_wilds n) =
      tagOutcome kayo_wildsOut.ret_wilds (KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) kayo_wildsOut.ret_wilds

theorem wilds_succ (__k : Nat) (n : UInt64) :
    __kayo_fn_wilds_fuel (__k + 1) n = KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) := by
  unfold __kayo_fn_wilds_fuel
  rw [wilds_raw_succ]
  cases KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) <;> rfl

theorem wilds_dispatch (__k : Nat) (n : UInt64) :
    runFuel kayo_wilds_step __k (.call_wilds n) = tagOutcome kayo_wildsOut.ret_wilds (__kayo_fn_wilds_fuel __k n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [wilds_raw_succ, wilds_succ]

theorem wilds_return_tag (__k : Nat) (n : UInt64) (__out : kayo_wildsOut)
    (__h : runFuel kayo_wilds_step __k (.call_wilds n) = .ok __out) :
    ∃ __v : (List MPat), __out = .ret_wilds __v ∧ __kayo_fn_wilds_fuel __k n = .ok __v := by
  rw [wilds_dispatch] at __h
  cases __r : __kayo_fn_wilds_fuel __k n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem wilds_request_eval {ε : Type} (__k : Nat) (n : UInt64) :
    KayoProg.eval (__kayo_req_wilds (ε := ε) n) (runFuel kayo_wilds_step __k) =
      match __kayo_fn_wilds_fuel __k n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_wilds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, wilds_dispatch]
  cases __kayo_fn_wilds_fuel __k n <;> rfl

theorem wilds_request_run (__k : Nat) (n : UInt64) :
    KayoProg.run (__kayo_req_wilds (ε := Empty) n) (runFuel kayo_wilds_step __k) = __kayo_fn_wilds_fuel __k n := by
  unfold KayoProg.run
  rw [wilds_request_eval]
  cases __kayo_fn_wilds_fuel __k n <;> rfl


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


theorem match_useful_zero (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    __kayo_fn_match_useful_fuel 0 rows q env = .timeout := rfl

theorem match_useful_raw_succ (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step (__k + 1) (.call_match_useful rows q env) =
      tagOutcome kayo_match_usefulOut.ret_match_useful (KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k) kayo_match_usefulOut.ret_match_useful

theorem match_useful_succ (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    __kayo_fn_match_useful_fuel (__k + 1) rows q env = KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k) := by
  unfold __kayo_fn_match_useful_fuel
  rw [match_useful_raw_succ]
  cases KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_match_useful_step __k) <;> rfl

theorem match_useful_dispatch (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step __k (.call_match_useful rows q env) = tagOutcome kayo_match_usefulOut.ret_match_useful (__kayo_fn_match_useful_fuel __k rows q env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_useful_raw_succ, match_useful_succ]

theorem match_useful_return_tag (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) (__out : kayo_match_usefulOut)
    (__h : runFuel kayo_match_useful_step __k (.call_match_useful rows q env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_match_useful __v ∧ __kayo_fn_match_useful_fuel __k rows q env = .ok __v := by
  rw [match_useful_dispatch] at __h
  cases __r : __kayo_fn_match_useful_fuel __k rows q env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_useful_request_eval {ε : Type} (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_match_useful (ε := ε) rows q env) (runFuel kayo_match_useful_step __k) =
      match __kayo_fn_match_useful_fuel __k rows q env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_useful KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_useful_dispatch]
  cases __kayo_fn_match_useful_fuel __k rows q env <;> rfl

theorem match_useful_request_run (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_match_useful (ε := Empty) rows q env) (runFuel kayo_match_useful_step __k) = __kayo_fn_match_useful_fuel __k rows q env := by
  unfold KayoProg.run
  rw [match_useful_request_eval]
  cases __kayo_fn_match_useful_fuel __k rows q env <;> rfl


theorem any_head_useful_zero (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    __kayo_fn_any_head_useful_fuel 0 hs rows qs env = .timeout := rfl

theorem any_head_useful_raw_succ (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step (__k + 1) (.call_any_head_useful hs rows qs env) =
      tagOutcome kayo_match_usefulOut.ret_any_head_useful (KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k) kayo_match_usefulOut.ret_any_head_useful

theorem any_head_useful_succ (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    __kayo_fn_any_head_useful_fuel (__k + 1) hs rows qs env = KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k) := by
  unfold __kayo_fn_any_head_useful_fuel
  rw [any_head_useful_raw_succ]
  cases KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_match_useful_step __k) <;> rfl

theorem any_head_useful_dispatch (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    runFuel kayo_match_useful_step __k (.call_any_head_useful hs rows qs env) = tagOutcome kayo_match_usefulOut.ret_any_head_useful (__kayo_fn_any_head_useful_fuel __k hs rows qs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [any_head_useful_raw_succ, any_head_useful_succ]

theorem any_head_useful_return_tag (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) (__out : kayo_match_usefulOut)
    (__h : runFuel kayo_match_useful_step __k (.call_any_head_useful hs rows qs env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_any_head_useful __v ∧ __kayo_fn_any_head_useful_fuel __k hs rows qs env = .ok __v := by
  rw [any_head_useful_dispatch] at __h
  cases __r : __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem any_head_useful_request_eval {ε : Type} (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_any_head_useful (ε := ε) hs rows qs env) (runFuel kayo_match_useful_step __k) =
      match __kayo_fn_any_head_useful_fuel __k hs rows qs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_any_head_useful KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, any_head_useful_dispatch]
  cases __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rfl

theorem any_head_useful_request_run (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_any_head_useful (ε := Empty) hs rows qs env) (runFuel kayo_match_useful_step __k) = __kayo_fn_any_head_useful_fuel __k hs rows qs env := by
  unfold KayoProg.run
  rw [any_head_useful_request_eval]
  cases __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rfl


theorem types_resource_kind_zero (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_types_resource_kind_fuel 0 ts env seen = .timeout := rfl

theorem types_resource_kind_raw_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step (__k + 1) (.call_types_resource_kind ts env seen) =
      tagOutcome kayo_types_resource_kindOut.ret_types_resource_kind (KayoProg.run (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_types_resource_kind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_types_resource_kind_step __k) kayo_types_resource_kindOut.ret_types_resource_kind

theorem types_resource_kind_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_types_resource_kind_fuel (__k + 1) ts env seen = KayoProg.run (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_types_resource_kind_step __k) := by
  unfold __kayo_fn_types_resource_kind_fuel
  rw [types_resource_kind_raw_succ]
  cases KayoProg.run (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_types_resource_kind_step __k) <;> rfl

theorem types_resource_kind_dispatch (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step __k (.call_types_resource_kind ts env seen) = tagOutcome kayo_types_resource_kindOut.ret_types_resource_kind (__kayo_fn_types_resource_kind_fuel __k ts env seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [types_resource_kind_raw_succ, types_resource_kind_succ]

theorem types_resource_kind_return_tag (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) (__out : kayo_types_resource_kindOut)
    (__h : runFuel kayo_types_resource_kind_step __k (.call_types_resource_kind ts env seen) = .ok __out) :
    ∃ __v : String, __out = .ret_types_resource_kind __v ∧ __kayo_fn_types_resource_kind_fuel __k ts env seen = .ok __v := by
  rw [types_resource_kind_dispatch] at __h
  cases __r : __kayo_fn_types_resource_kind_fuel __k ts env seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem types_resource_kind_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_types_resource_kind (ε := ε) ts env seen) (runFuel kayo_types_resource_kind_step __k) =
      match __kayo_fn_types_resource_kind_fuel __k ts env seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_types_resource_kind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, types_resource_kind_dispatch]
  cases __kayo_fn_types_resource_kind_fuel __k ts env seen <;> rfl

theorem types_resource_kind_request_run (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_types_resource_kind (ε := Empty) ts env seen) (runFuel kayo_types_resource_kind_step __k) = __kayo_fn_types_resource_kind_fuel __k ts env seen := by
  unfold KayoProg.run
  rw [types_resource_kind_request_eval]
  cases __kayo_fn_types_resource_kind_fuel __k ts env seen <;> rfl


theorem fields_resource_kind_zero (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_fields_resource_kind_fuel 0 fs env seen = .timeout := rfl

theorem fields_resource_kind_raw_succ (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step (__k + 1) (.call_fields_resource_kind fs env seen) =
      tagOutcome kayo_types_resource_kindOut.ret_fields_resource_kind (KayoProg.run (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_types_resource_kind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_types_resource_kind_step __k) kayo_types_resource_kindOut.ret_fields_resource_kind

theorem fields_resource_kind_succ (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_fields_resource_kind_fuel (__k + 1) fs env seen = KayoProg.run (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_types_resource_kind_step __k) := by
  unfold __kayo_fn_fields_resource_kind_fuel
  rw [fields_resource_kind_raw_succ]
  cases KayoProg.run (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_types_resource_kind_step __k) <;> rfl

theorem fields_resource_kind_dispatch (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step __k (.call_fields_resource_kind fs env seen) = tagOutcome kayo_types_resource_kindOut.ret_fields_resource_kind (__kayo_fn_fields_resource_kind_fuel __k fs env seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fields_resource_kind_raw_succ, fields_resource_kind_succ]

theorem fields_resource_kind_return_tag (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) (__out : kayo_types_resource_kindOut)
    (__h : runFuel kayo_types_resource_kind_step __k (.call_fields_resource_kind fs env seen) = .ok __out) :
    ∃ __v : String, __out = .ret_fields_resource_kind __v ∧ __kayo_fn_fields_resource_kind_fuel __k fs env seen = .ok __v := by
  rw [fields_resource_kind_dispatch] at __h
  cases __r : __kayo_fn_fields_resource_kind_fuel __k fs env seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fields_resource_kind_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_fields_resource_kind (ε := ε) fs env seen) (runFuel kayo_types_resource_kind_step __k) =
      match __kayo_fn_fields_resource_kind_fuel __k fs env seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fields_resource_kind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fields_resource_kind_dispatch]
  cases __kayo_fn_fields_resource_kind_fuel __k fs env seen <;> rfl

theorem fields_resource_kind_request_run (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_fields_resource_kind (ε := Empty) fs env seen) (runFuel kayo_types_resource_kind_step __k) = __kayo_fn_fields_resource_kind_fuel __k fs env seen := by
  unfold KayoProg.run
  rw [fields_resource_kind_request_eval]
  cases __kayo_fn_fields_resource_kind_fuel __k fs env seen <;> rfl


theorem type_resource_kind_inner_zero (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_type_resource_kind_inner_fuel 0 ty env seen = .timeout := rfl

theorem type_resource_kind_inner_raw_succ (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step (__k + 1) (.call_type_resource_kind_inner ty env seen) =
      tagOutcome kayo_types_resource_kindOut.ret_type_resource_kind_inner (KayoProg.run (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_types_resource_kind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_types_resource_kind_step __k) kayo_types_resource_kindOut.ret_type_resource_kind_inner

theorem type_resource_kind_inner_succ (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_type_resource_kind_inner_fuel (__k + 1) ty env seen = KayoProg.run (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_types_resource_kind_step __k) := by
  unfold __kayo_fn_type_resource_kind_inner_fuel
  rw [type_resource_kind_inner_raw_succ]
  cases KayoProg.run (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_types_resource_kind_step __k) <;> rfl

theorem type_resource_kind_inner_dispatch (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step __k (.call_type_resource_kind_inner ty env seen) = tagOutcome kayo_types_resource_kindOut.ret_type_resource_kind_inner (__kayo_fn_type_resource_kind_inner_fuel __k ty env seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [type_resource_kind_inner_raw_succ, type_resource_kind_inner_succ]

theorem type_resource_kind_inner_return_tag (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) (__out : kayo_types_resource_kindOut)
    (__h : runFuel kayo_types_resource_kind_step __k (.call_type_resource_kind_inner ty env seen) = .ok __out) :
    ∃ __v : String, __out = .ret_type_resource_kind_inner __v ∧ __kayo_fn_type_resource_kind_inner_fuel __k ty env seen = .ok __v := by
  rw [type_resource_kind_inner_dispatch] at __h
  cases __r : __kayo_fn_type_resource_kind_inner_fuel __k ty env seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem type_resource_kind_inner_request_eval {ε : Type} (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_type_resource_kind_inner (ε := ε) ty env seen) (runFuel kayo_types_resource_kind_step __k) =
      match __kayo_fn_type_resource_kind_inner_fuel __k ty env seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_type_resource_kind_inner KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, type_resource_kind_inner_dispatch]
  cases __kayo_fn_type_resource_kind_inner_fuel __k ty env seen <;> rfl

theorem type_resource_kind_inner_request_run (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_type_resource_kind_inner (ε := Empty) ty env seen) (runFuel kayo_types_resource_kind_step __k) = __kayo_fn_type_resource_kind_inner_fuel __k ty env seen := by
  unfold KayoProg.run
  rw [type_resource_kind_inner_request_eval]
  cases __kayo_fn_type_resource_kind_inner_fuel __k ty env seen <;> rfl


theorem substitute_types_zero (ts : KTypeList) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_types_fuel 0 ts subst = .timeout := rfl

theorem substitute_types_raw_succ (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step (__k + 1) (.call_substitute_types ts subst) =
      tagOutcome kayo_substitute_typesOut.ret_substitute_types (KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k) kayo_substitute_typesOut.ret_substitute_types

theorem substitute_types_succ (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_types_fuel (__k + 1) ts subst = KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k) := by
  unfold __kayo_fn_substitute_types_fuel
  rw [substitute_types_raw_succ]
  cases KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k) <;> rfl

theorem substitute_types_dispatch (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step __k (.call_substitute_types ts subst) = tagOutcome kayo_substitute_typesOut.ret_substitute_types (__kayo_fn_substitute_types_fuel __k ts subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [substitute_types_raw_succ, substitute_types_succ]

theorem substitute_types_return_tag (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) (__out : kayo_substitute_typesOut)
    (__h : runFuel kayo_substitute_types_step __k (.call_substitute_types ts subst) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_substitute_types __v ∧ __kayo_fn_substitute_types_fuel __k ts subst = .ok __v := by
  rw [substitute_types_dispatch] at __h
  cases __r : __kayo_fn_substitute_types_fuel __k ts subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem substitute_types_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_substitute_types (ε := ε) ts subst) (runFuel kayo_substitute_types_step __k) =
      match __kayo_fn_substitute_types_fuel __k ts subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_substitute_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, substitute_types_dispatch]
  cases __kayo_fn_substitute_types_fuel __k ts subst <;> rfl

theorem substitute_types_request_run (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_substitute_types (ε := Empty) ts subst) (runFuel kayo_substitute_types_step __k) = __kayo_fn_substitute_types_fuel __k ts subst := by
  unfold KayoProg.run
  rw [substitute_types_request_eval]
  cases __kayo_fn_substitute_types_fuel __k ts subst <;> rfl


theorem substitute_type_zero (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_type_fuel 0 t subst = .timeout := rfl

theorem substitute_type_raw_succ (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step (__k + 1) (.call_substitute_type t subst) =
      tagOutcome kayo_substitute_typesOut.ret_substitute_type (KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k) kayo_substitute_typesOut.ret_substitute_type

theorem substitute_type_succ (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_type_fuel (__k + 1) t subst = KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k) := by
  unfold __kayo_fn_substitute_type_fuel
  rw [substitute_type_raw_succ]
  cases KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k) <;> rfl

theorem substitute_type_dispatch (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step __k (.call_substitute_type t subst) = tagOutcome kayo_substitute_typesOut.ret_substitute_type (__kayo_fn_substitute_type_fuel __k t subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [substitute_type_raw_succ, substitute_type_succ]

theorem substitute_type_return_tag (__k : Nat) (t : KType) (subst : (KayoMap String KType)) (__out : kayo_substitute_typesOut)
    (__h : runFuel kayo_substitute_types_step __k (.call_substitute_type t subst) = .ok __out) :
    ∃ __v : KType, __out = .ret_substitute_type __v ∧ __kayo_fn_substitute_type_fuel __k t subst = .ok __v := by
  rw [substitute_type_dispatch] at __h
  cases __r : __kayo_fn_substitute_type_fuel __k t subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem substitute_type_request_eval {ε : Type} (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_substitute_type (ε := ε) t subst) (runFuel kayo_substitute_types_step __k) =
      match __kayo_fn_substitute_type_fuel __k t subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_substitute_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, substitute_type_dispatch]
  cases __kayo_fn_substitute_type_fuel __k t subst <;> rfl

theorem substitute_type_request_run (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_substitute_type (ε := Empty) t subst) (runFuel kayo_substitute_types_step __k) = __kayo_fn_substitute_type_fuel __k t subst := by
  unfold KayoProg.run
  rw [substitute_type_request_eval]
  cases __kayo_fn_substitute_type_fuel __k t subst <;> rfl


theorem bind_types_zero (names : (List String)) (args : (List KType)) :
    __kayo_fn_bind_types_fuel 0 names args = .timeout := rfl

theorem bind_types_raw_succ (__k : Nat) (names : (List String)) (args : (List KType)) :
    runFuel kayo_bind_types_step (__k + 1) (.call_bind_types names args) =
      tagOutcome kayo_bind_typesOut.ret_bind_types (KayoProg.run (__kayo_body_bind_types names args) (runFuel kayo_bind_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_types names args) (runFuel kayo_bind_types_step __k) kayo_bind_typesOut.ret_bind_types

theorem bind_types_succ (__k : Nat) (names : (List String)) (args : (List KType)) :
    __kayo_fn_bind_types_fuel (__k + 1) names args = KayoProg.run (__kayo_body_bind_types names args) (runFuel kayo_bind_types_step __k) := by
  unfold __kayo_fn_bind_types_fuel
  rw [bind_types_raw_succ]
  cases KayoProg.run (__kayo_body_bind_types names args) (runFuel kayo_bind_types_step __k) <;> rfl

theorem bind_types_dispatch (__k : Nat) (names : (List String)) (args : (List KType)) :
    runFuel kayo_bind_types_step __k (.call_bind_types names args) = tagOutcome kayo_bind_typesOut.ret_bind_types (__kayo_fn_bind_types_fuel __k names args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_types_raw_succ, bind_types_succ]

theorem bind_types_return_tag (__k : Nat) (names : (List String)) (args : (List KType)) (__out : kayo_bind_typesOut)
    (__h : runFuel kayo_bind_types_step __k (.call_bind_types names args) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_bind_types __v ∧ __kayo_fn_bind_types_fuel __k names args = .ok __v := by
  rw [bind_types_dispatch] at __h
  cases __r : __kayo_fn_bind_types_fuel __k names args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_types_request_eval {ε : Type} (__k : Nat) (names : (List String)) (args : (List KType)) :
    KayoProg.eval (__kayo_req_bind_types (ε := ε) names args) (runFuel kayo_bind_types_step __k) =
      match __kayo_fn_bind_types_fuel __k names args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_types_dispatch]
  cases __kayo_fn_bind_types_fuel __k names args <;> rfl

theorem bind_types_request_run (__k : Nat) (names : (List String)) (args : (List KType)) :
    KayoProg.run (__kayo_req_bind_types (ε := Empty) names args) (runFuel kayo_bind_types_step __k) = __kayo_fn_bind_types_fuel __k names args := by
  unfold KayoProg.run
  rw [bind_types_request_eval]
  cases __kayo_fn_bind_types_fuel __k names args <;> rfl


theorem shape_list_zero (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_list_fuel 0 es t env locals = .timeout := rfl

theorem shape_list_raw_succ (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_shape_list_step (__k + 1) (.call_shape_list es t env locals) =
      tagOutcome kayo_shape_listOut.ret_shape_list (KayoProg.run (__kayo_body_shape_list es t env locals) (runFuel kayo_shape_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_shape_list es t env locals) (runFuel kayo_shape_list_step __k) kayo_shape_listOut.ret_shape_list

theorem shape_list_succ (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_list_fuel (__k + 1) es t env locals = KayoProg.run (__kayo_body_shape_list es t env locals) (runFuel kayo_shape_list_step __k) := by
  unfold __kayo_fn_shape_list_fuel
  rw [shape_list_raw_succ]
  cases KayoProg.run (__kayo_body_shape_list es t env locals) (runFuel kayo_shape_list_step __k) <;> rfl

theorem shape_list_dispatch (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_shape_list_step __k (.call_shape_list es t env locals) = tagOutcome kayo_shape_listOut.ret_shape_list (__kayo_fn_shape_list_fuel __k es t env locals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [shape_list_raw_succ, shape_list_succ]

theorem shape_list_return_tag (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) (__out : kayo_shape_listOut)
    (__h : runFuel kayo_shape_list_step __k (.call_shape_list es t env locals) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_shape_list __v ∧ __kayo_fn_shape_list_fuel __k es t env locals = .ok __v := by
  rw [shape_list_dispatch] at __h
  cases __r : __kayo_fn_shape_list_fuel __k es t env locals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem shape_list_request_eval {ε : Type} (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_shape_list (ε := ε) es t env locals) (runFuel kayo_shape_list_step __k) =
      match __kayo_fn_shape_list_fuel __k es t env locals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_shape_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, shape_list_dispatch]
  cases __kayo_fn_shape_list_fuel __k es t env locals <;> rfl

theorem shape_list_request_run (__k : Nat) (es : (List KListPatElem)) (t : KType) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_shape_list (ε := Empty) es t env locals) (runFuel kayo_shape_list_step __k) = __kayo_fn_shape_list_fuel __k es t env locals := by
  unfold KayoProg.run
  rw [shape_list_request_eval]
  cases __kayo_fn_shape_list_fuel __k es t env locals <;> rfl


theorem shape_items_zero (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    __kayo_fn_shape_items_fuel 0 ps ts env locals code = .timeout := rfl

theorem shape_items_raw_succ (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    runFuel kayo_shape_list_step (__k + 1) (.call_shape_items ps ts env locals code) =
      tagOutcome kayo_shape_listOut.ret_shape_items (KayoProg.run (__kayo_body_shape_items ps ts env locals code) (runFuel kayo_shape_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_shape_items ps ts env locals code) (runFuel kayo_shape_list_step __k) kayo_shape_listOut.ret_shape_items

theorem shape_items_succ (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    __kayo_fn_shape_items_fuel (__k + 1) ps ts env locals code = KayoProg.run (__kayo_body_shape_items ps ts env locals code) (runFuel kayo_shape_list_step __k) := by
  unfold __kayo_fn_shape_items_fuel
  rw [shape_items_raw_succ]
  cases KayoProg.run (__kayo_body_shape_items ps ts env locals code) (runFuel kayo_shape_list_step __k) <;> rfl

theorem shape_items_dispatch (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    runFuel kayo_shape_list_step __k (.call_shape_items ps ts env locals code) = tagOutcome kayo_shape_listOut.ret_shape_items (__kayo_fn_shape_items_fuel __k ps ts env locals code) := by
  cases __k with
  | zero => rfl
  | succ k => rw [shape_items_raw_succ, shape_items_succ]

theorem shape_items_return_tag (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) (__out : kayo_shape_listOut)
    (__h : runFuel kayo_shape_list_step __k (.call_shape_items ps ts env locals code) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_shape_items __v ∧ __kayo_fn_shape_items_fuel __k ps ts env locals code = .ok __v := by
  rw [shape_items_dispatch] at __h
  cases __r : __kayo_fn_shape_items_fuel __k ps ts env locals code <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem shape_items_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    KayoProg.eval (__kayo_req_shape_items (ε := ε) ps ts env locals code) (runFuel kayo_shape_list_step __k) =
      match __kayo_fn_shape_items_fuel __k ps ts env locals code with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_shape_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, shape_items_dispatch]
  cases __kayo_fn_shape_items_fuel __k ps ts env locals code <;> rfl

theorem shape_items_request_run (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (code : String) :
    KayoProg.run (__kayo_req_shape_items (ε := Empty) ps ts env locals code) (runFuel kayo_shape_list_step __k) = __kayo_fn_shape_items_fuel __k ps ts env locals code := by
  unfold KayoProg.run
  rw [shape_items_request_eval]
  cases __kayo_fn_shape_items_fuel __k ps ts env locals code <;> rfl


theorem shape_fields_inner_zero (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_fields_inner_fuel 0 fs ds env locals = .timeout := rfl

theorem shape_fields_inner_raw_succ (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_shape_list_step (__k + 1) (.call_shape_fields_inner fs ds env locals) =
      tagOutcome kayo_shape_listOut.ret_shape_fields_inner (KayoProg.run (__kayo_body_shape_fields_inner fs ds env locals) (runFuel kayo_shape_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_shape_fields_inner fs ds env locals) (runFuel kayo_shape_list_step __k) kayo_shape_listOut.ret_shape_fields_inner

theorem shape_fields_inner_succ (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_fields_inner_fuel (__k + 1) fs ds env locals = KayoProg.run (__kayo_body_shape_fields_inner fs ds env locals) (runFuel kayo_shape_list_step __k) := by
  unfold __kayo_fn_shape_fields_inner_fuel
  rw [shape_fields_inner_raw_succ]
  cases KayoProg.run (__kayo_body_shape_fields_inner fs ds env locals) (runFuel kayo_shape_list_step __k) <;> rfl

theorem shape_fields_inner_dispatch (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_shape_list_step __k (.call_shape_fields_inner fs ds env locals) = tagOutcome kayo_shape_listOut.ret_shape_fields_inner (__kayo_fn_shape_fields_inner_fuel __k fs ds env locals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [shape_fields_inner_raw_succ, shape_fields_inner_succ]

theorem shape_fields_inner_return_tag (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) (__out : kayo_shape_listOut)
    (__h : runFuel kayo_shape_list_step __k (.call_shape_fields_inner fs ds env locals) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_shape_fields_inner __v ∧ __kayo_fn_shape_fields_inner_fuel __k fs ds env locals = .ok __v := by
  rw [shape_fields_inner_dispatch] at __h
  cases __r : __kayo_fn_shape_fields_inner_fuel __k fs ds env locals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem shape_fields_inner_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_shape_fields_inner (ε := ε) fs ds env locals) (runFuel kayo_shape_list_step __k) =
      match __kayo_fn_shape_fields_inner_fuel __k fs ds env locals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_shape_fields_inner KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, shape_fields_inner_dispatch]
  cases __kayo_fn_shape_fields_inner_fuel __k fs ds env locals <;> rfl

theorem shape_fields_inner_request_run (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_shape_fields_inner (ε := Empty) fs ds env locals) (runFuel kayo_shape_list_step __k) = __kayo_fn_shape_fields_inner_fuel __k fs ds env locals := by
  unfold KayoProg.run
  rw [shape_fields_inner_request_eval]
  cases __kayo_fn_shape_fields_inner_fuel __k fs ds env locals <;> rfl


theorem shape_fields_zero (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_fields_fuel 0 fs ds env locals = .timeout := rfl

theorem shape_fields_raw_succ (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_shape_list_step (__k + 1) (.call_shape_fields fs ds env locals) =
      tagOutcome kayo_shape_listOut.ret_shape_fields (KayoProg.run (__kayo_body_shape_fields fs ds env locals) (runFuel kayo_shape_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_shape_fields fs ds env locals) (runFuel kayo_shape_list_step __k) kayo_shape_listOut.ret_shape_fields

theorem shape_fields_succ (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_shape_fields_fuel (__k + 1) fs ds env locals = KayoProg.run (__kayo_body_shape_fields fs ds env locals) (runFuel kayo_shape_list_step __k) := by
  unfold __kayo_fn_shape_fields_fuel
  rw [shape_fields_raw_succ]
  cases KayoProg.run (__kayo_body_shape_fields fs ds env locals) (runFuel kayo_shape_list_step __k) <;> rfl

theorem shape_fields_dispatch (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_shape_list_step __k (.call_shape_fields fs ds env locals) = tagOutcome kayo_shape_listOut.ret_shape_fields (__kayo_fn_shape_fields_fuel __k fs ds env locals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [shape_fields_raw_succ, shape_fields_succ]

theorem shape_fields_return_tag (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) (__out : kayo_shape_listOut)
    (__h : runFuel kayo_shape_list_step __k (.call_shape_fields fs ds env locals) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_shape_fields __v ∧ __kayo_fn_shape_fields_fuel __k fs ds env locals = .ok __v := by
  rw [shape_fields_dispatch] at __h
  cases __r : __kayo_fn_shape_fields_fuel __k fs ds env locals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem shape_fields_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_shape_fields (ε := ε) fs ds env locals) (runFuel kayo_shape_list_step __k) =
      match __kayo_fn_shape_fields_fuel __k fs ds env locals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_shape_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, shape_fields_dispatch]
  cases __kayo_fn_shape_fields_fuel __k fs ds env locals <;> rfl

theorem shape_fields_request_run (__k : Nat) (fs : (List KFieldPat)) (ds : (List KFieldDecl)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_shape_fields (ε := Empty) fs ds env locals) (runFuel kayo_shape_list_step __k) = __kayo_fn_shape_fields_fuel __k fs ds env locals := by
  unfold KayoProg.run
  rw [shape_fields_request_eval]
  cases __kayo_fn_shape_fields_fuel __k fs ds env locals <;> rfl


theorem check_variant_shape_zero (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_check_variant_shape_fuel 0 p name vs subst env locals = .timeout := rfl

theorem check_variant_shape_raw_succ (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_shape_list_step (__k + 1) (.call_check_variant_shape p name vs subst env locals) =
      tagOutcome kayo_shape_listOut.ret_check_variant_shape (KayoProg.run (__kayo_body_check_variant_shape p name vs subst env locals) (runFuel kayo_shape_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_variant_shape p name vs subst env locals) (runFuel kayo_shape_list_step __k) kayo_shape_listOut.ret_check_variant_shape

theorem check_variant_shape_succ (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_check_variant_shape_fuel (__k + 1) p name vs subst env locals = KayoProg.run (__kayo_body_check_variant_shape p name vs subst env locals) (runFuel kayo_shape_list_step __k) := by
  unfold __kayo_fn_check_variant_shape_fuel
  rw [check_variant_shape_raw_succ]
  cases KayoProg.run (__kayo_body_check_variant_shape p name vs subst env locals) (runFuel kayo_shape_list_step __k) <;> rfl

theorem check_variant_shape_dispatch (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_shape_list_step __k (.call_check_variant_shape p name vs subst env locals) = tagOutcome kayo_shape_listOut.ret_check_variant_shape (__kayo_fn_check_variant_shape_fuel __k p name vs subst env locals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_variant_shape_raw_succ, check_variant_shape_succ]

theorem check_variant_shape_return_tag (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (__out : kayo_shape_listOut)
    (__h : runFuel kayo_shape_list_step __k (.call_check_variant_shape p name vs subst env locals) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_check_variant_shape __v ∧ __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals = .ok __v := by
  rw [check_variant_shape_dispatch] at __h
  cases __r : __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_variant_shape_request_eval {ε : Type} (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_variant_shape (ε := ε) p name vs subst env locals) (runFuel kayo_shape_list_step __k) =
      match __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_variant_shape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_variant_shape_dispatch]
  cases __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals <;> rfl

theorem check_variant_shape_request_run (__k : Nat) (p : KPat) (name : String) (vs : (List KVariantDecl)) (subst : (KayoMap String KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_variant_shape (ε := Empty) p name vs subst env locals) (runFuel kayo_shape_list_step __k) = __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals := by
  unfold KayoProg.run
  rw [check_variant_shape_request_eval]
  cases __kayo_fn_check_variant_shape_fuel __k p name vs subst env locals <;> rfl


theorem check_shape_zero (p : KPat) (ty : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_check_shape_fuel 0 p ty env locals = .timeout := rfl

theorem check_shape_raw_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_shape_list_step (__k + 1) (.call_check_shape p ty env locals) =
      tagOutcome kayo_shape_listOut.ret_check_shape (KayoProg.run (__kayo_body_check_shape p ty env locals) (runFuel kayo_shape_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_shape p ty env locals) (runFuel kayo_shape_list_step __k) kayo_shape_listOut.ret_check_shape

theorem check_shape_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_check_shape_fuel (__k + 1) p ty env locals = KayoProg.run (__kayo_body_check_shape p ty env locals) (runFuel kayo_shape_list_step __k) := by
  unfold __kayo_fn_check_shape_fuel
  rw [check_shape_raw_succ]
  cases KayoProg.run (__kayo_body_check_shape p ty env locals) (runFuel kayo_shape_list_step __k) <;> rfl

theorem check_shape_dispatch (__k : Nat) (p : KPat) (ty : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_shape_list_step __k (.call_check_shape p ty env locals) = tagOutcome kayo_shape_listOut.ret_check_shape (__kayo_fn_check_shape_fuel __k p ty env locals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_shape_raw_succ, check_shape_succ]

theorem check_shape_return_tag (__k : Nat) (p : KPat) (ty : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (__out : kayo_shape_listOut)
    (__h : runFuel kayo_shape_list_step __k (.call_check_shape p ty env locals) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_check_shape __v ∧ __kayo_fn_check_shape_fuel __k p ty env locals = .ok __v := by
  rw [check_shape_dispatch] at __h
  cases __r : __kayo_fn_check_shape_fuel __k p ty env locals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_shape_request_eval {ε : Type} (__k : Nat) (p : KPat) (ty : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_shape (ε := ε) p ty env locals) (runFuel kayo_shape_list_step __k) =
      match __kayo_fn_check_shape_fuel __k p ty env locals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_shape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_shape_dispatch]
  cases __kayo_fn_check_shape_fuel __k p ty env locals <;> rfl

theorem check_shape_request_run (__k : Nat) (p : KPat) (ty : (Option KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_shape (ε := Empty) p ty env locals) (runFuel kayo_shape_list_step __k) = __kayo_fn_check_shape_fuel __k p ty env locals := by
  unfold KayoProg.run
  rw [check_shape_request_eval]
  cases __kayo_fn_check_shape_fuel __k p ty env locals <;> rfl


theorem check_patterns_zero (ps : (List KPat)) (env : CheckEnv) :
    __kayo_fn_check_patterns_fuel 0 ps env = .timeout := rfl

theorem check_patterns_raw_succ (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    runFuel kayo_check_patterns_step (__k + 1) (.call_check_patterns ps env) =
      tagOutcome kayo_check_patternsOut.ret_check_patterns (KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_patterns ps env) (runFuel kayo_check_patterns_step __k) kayo_check_patternsOut.ret_check_patterns

theorem check_patterns_succ (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    __kayo_fn_check_patterns_fuel (__k + 1) ps env = KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_patterns_step __k) := by
  unfold __kayo_fn_check_patterns_fuel
  rw [check_patterns_raw_succ]
  cases KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_patterns_step __k) <;> rfl

theorem check_patterns_dispatch (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    runFuel kayo_check_patterns_step __k (.call_check_patterns ps env) = tagOutcome kayo_check_patternsOut.ret_check_patterns (__kayo_fn_check_patterns_fuel __k ps env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_patterns_raw_succ, check_patterns_succ]

theorem check_patterns_return_tag (__k : Nat) (ps : (List KPat)) (env : CheckEnv) (__out : kayo_check_patternsOut)
    (__h : runFuel kayo_check_patterns_step __k (.call_check_patterns ps env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_patterns __v ∧ __kayo_fn_check_patterns_fuel __k ps env = .ok __v := by
  rw [check_patterns_dispatch] at __h
  cases __r : __kayo_fn_check_patterns_fuel __k ps env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_patterns_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_patterns (ε := ε) ps env) (runFuel kayo_check_patterns_step __k) =
      match __kayo_fn_check_patterns_fuel __k ps env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_patterns_dispatch]
  cases __kayo_fn_check_patterns_fuel __k ps env <;> rfl

theorem check_patterns_request_run (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_patterns (ε := Empty) ps env) (runFuel kayo_check_patterns_step __k) = __kayo_fn_check_patterns_fuel __k ps env := by
  unfold KayoProg.run
  rw [check_patterns_request_eval]
  cases __kayo_fn_check_patterns_fuel __k ps env <;> rfl


theorem check_field_patterns_zero (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_check_field_patterns_fuel 0 fs seen env = .timeout := rfl

theorem check_field_patterns_raw_succ (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_check_patterns_step (__k + 1) (.call_check_field_patterns fs seen env) =
      tagOutcome kayo_check_patternsOut.ret_check_field_patterns (KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_patterns_step __k) kayo_check_patternsOut.ret_check_field_patterns

theorem check_field_patterns_succ (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_check_field_patterns_fuel (__k + 1) fs seen env = KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_patterns_step __k) := by
  unfold __kayo_fn_check_field_patterns_fuel
  rw [check_field_patterns_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_patterns_step __k) <;> rfl

theorem check_field_patterns_dispatch (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_check_patterns_step __k (.call_check_field_patterns fs seen env) = tagOutcome kayo_check_patternsOut.ret_check_field_patterns (__kayo_fn_check_field_patterns_fuel __k fs seen env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_patterns_raw_succ, check_field_patterns_succ]

theorem check_field_patterns_return_tag (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) (__out : kayo_check_patternsOut)
    (__h : runFuel kayo_check_patterns_step __k (.call_check_field_patterns fs seen env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_field_patterns __v ∧ __kayo_fn_check_field_patterns_fuel __k fs seen env = .ok __v := by
  rw [check_field_patterns_dispatch] at __h
  cases __r : __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_patterns_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_field_patterns (ε := ε) fs seen env) (runFuel kayo_check_patterns_step __k) =
      match __kayo_fn_check_field_patterns_fuel __k fs seen env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_patterns_dispatch]
  cases __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rfl

theorem check_field_patterns_request_run (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_field_patterns (ε := Empty) fs seen env) (runFuel kayo_check_patterns_step __k) = __kayo_fn_check_field_patterns_fuel __k fs seen env := by
  unfold KayoProg.run
  rw [check_field_patterns_request_eval]
  cases __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rfl


theorem check_pattern_zero (p : KPat) (env : CheckEnv) :
    __kayo_fn_check_pattern_fuel 0 p env = .timeout := rfl

theorem check_pattern_raw_succ (__k : Nat) (p : KPat) (env : CheckEnv) :
    runFuel kayo_check_patterns_step (__k + 1) (.call_check_pattern p env) =
      tagOutcome kayo_check_patternsOut.ret_check_pattern (KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_pattern p env) (runFuel kayo_check_patterns_step __k) kayo_check_patternsOut.ret_check_pattern

theorem check_pattern_succ (__k : Nat) (p : KPat) (env : CheckEnv) :
    __kayo_fn_check_pattern_fuel (__k + 1) p env = KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_patterns_step __k) := by
  unfold __kayo_fn_check_pattern_fuel
  rw [check_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_patterns_step __k) <;> rfl

theorem check_pattern_dispatch (__k : Nat) (p : KPat) (env : CheckEnv) :
    runFuel kayo_check_patterns_step __k (.call_check_pattern p env) = tagOutcome kayo_check_patternsOut.ret_check_pattern (__kayo_fn_check_pattern_fuel __k p env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_pattern_raw_succ, check_pattern_succ]

theorem check_pattern_return_tag (__k : Nat) (p : KPat) (env : CheckEnv) (__out : kayo_check_patternsOut)
    (__h : runFuel kayo_check_patterns_step __k (.call_check_pattern p env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_pattern __v ∧ __kayo_fn_check_pattern_fuel __k p env = .ok __v := by
  rw [check_pattern_dispatch] at __h
  cases __r : __kayo_fn_check_pattern_fuel __k p env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_pattern_request_eval {ε : Type} (__k : Nat) (p : KPat) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_pattern (ε := ε) p env) (runFuel kayo_check_patterns_step __k) =
      match __kayo_fn_check_pattern_fuel __k p env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_pattern_dispatch]
  cases __kayo_fn_check_pattern_fuel __k p env <;> rfl

theorem check_pattern_request_run (__k : Nat) (p : KPat) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_pattern (ε := Empty) p env) (runFuel kayo_check_patterns_step __k) = __kayo_fn_check_pattern_fuel __k p env := by
  unfold KayoProg.run
  rw [check_pattern_request_eval]
  cases __kayo_fn_check_pattern_fuel __k p env <;> rfl


theorem bind_sub_pats_zero (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pats_fuel 0 ps shs vars = .timeout := rfl

theorem bind_sub_pats_raw_succ (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step (__k + 1) (.call_bind_sub_pats ps shs vars) =
      tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pats (KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k) kayo_bind_sub_patsOut.ret_bind_sub_pats

theorem bind_sub_pats_succ (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pats_fuel (__k + 1) ps shs vars = KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k) := by
  unfold __kayo_fn_bind_sub_pats_fuel
  rw [bind_sub_pats_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k) <;> rfl

theorem bind_sub_pats_dispatch (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pats ps shs vars) = tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pats (__kayo_fn_bind_sub_pats_fuel __k ps shs vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sub_pats_raw_succ, bind_sub_pats_succ]

theorem bind_sub_pats_return_tag (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) (__out : kayo_bind_sub_patsOut)
    (__h : runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pats ps shs vars) = .ok __out) :
    ∃ __v : (KayoMap String SubValShape), __out = .ret_bind_sub_pats __v ∧ __kayo_fn_bind_sub_pats_fuel __k ps shs vars = .ok __v := by
  rw [bind_sub_pats_dispatch] at __h
  cases __r : __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sub_pats_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_bind_sub_pats (ε := ε) ps shs vars) (runFuel kayo_bind_sub_pats_step __k) =
      match __kayo_fn_bind_sub_pats_fuel __k ps shs vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sub_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sub_pats_dispatch]
  cases __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rfl

theorem bind_sub_pats_request_run (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_bind_sub_pats (ε := Empty) ps shs vars) (runFuel kayo_bind_sub_pats_step __k) = __kayo_fn_bind_sub_pats_fuel __k ps shs vars := by
  unfold KayoProg.run
  rw [bind_sub_pats_request_eval]
  cases __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rfl


theorem bind_sub_pat_zero (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pat_fuel 0 pat shape vars = .timeout := rfl

theorem bind_sub_pat_raw_succ (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step (__k + 1) (.call_bind_sub_pat pat shape vars) =
      tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pat (KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k) kayo_bind_sub_patsOut.ret_bind_sub_pat

theorem bind_sub_pat_succ (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pat_fuel (__k + 1) pat shape vars = KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k) := by
  unfold __kayo_fn_bind_sub_pat_fuel
  rw [bind_sub_pat_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k) <;> rfl

theorem bind_sub_pat_dispatch (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pat pat shape vars) = tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pat (__kayo_fn_bind_sub_pat_fuel __k pat shape vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sub_pat_raw_succ, bind_sub_pat_succ]

theorem bind_sub_pat_return_tag (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) (__out : kayo_bind_sub_patsOut)
    (__h : runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pat pat shape vars) = .ok __out) :
    ∃ __v : (KayoMap String SubValShape), __out = .ret_bind_sub_pat __v ∧ __kayo_fn_bind_sub_pat_fuel __k pat shape vars = .ok __v := by
  rw [bind_sub_pat_dispatch] at __h
  cases __r : __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sub_pat_request_eval {ε : Type} (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_bind_sub_pat (ε := ε) pat shape vars) (runFuel kayo_bind_sub_pats_step __k) =
      match __kayo_fn_bind_sub_pat_fuel __k pat shape vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sub_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sub_pat_dispatch]
  cases __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rfl

theorem bind_sub_pat_request_run (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_bind_sub_pat (ε := Empty) pat shape vars) (runFuel kayo_bind_sub_pats_step __k) = __kayo_fn_bind_sub_pat_fuel __k pat shape vars := by
  unfold KayoProg.run
  rw [bind_sub_pat_request_eval]
  cases __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rfl


theorem merge_type_lists_zero (xs : KTypeList) (ys : KTypeList) :
    __kayo_fn_merge_type_lists_fuel 0 xs ys = .timeout := rfl

theorem merge_type_lists_raw_succ (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    runFuel kayo_merge_type_lists_step (__k + 1) (.call_merge_type_lists xs ys) =
      tagOutcome kayo_merge_type_listsOut.ret_merge_type_lists (KayoProg.run (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_type_lists_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_type_lists_step __k) kayo_merge_type_listsOut.ret_merge_type_lists

theorem merge_type_lists_succ (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    __kayo_fn_merge_type_lists_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_type_lists_step __k) := by
  unfold __kayo_fn_merge_type_lists_fuel
  rw [merge_type_lists_raw_succ]
  cases KayoProg.run (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_type_lists_step __k) <;> rfl

theorem merge_type_lists_dispatch (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    runFuel kayo_merge_type_lists_step __k (.call_merge_type_lists xs ys) = tagOutcome kayo_merge_type_listsOut.ret_merge_type_lists (__kayo_fn_merge_type_lists_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [merge_type_lists_raw_succ, merge_type_lists_succ]

theorem merge_type_lists_return_tag (__k : Nat) (xs : KTypeList) (ys : KTypeList) (__out : kayo_merge_type_listsOut)
    (__h : runFuel kayo_merge_type_lists_step __k (.call_merge_type_lists xs ys) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_merge_type_lists __v ∧ __kayo_fn_merge_type_lists_fuel __k xs ys = .ok __v := by
  rw [merge_type_lists_dispatch] at __h
  cases __r : __kayo_fn_merge_type_lists_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem merge_type_lists_request_eval {ε : Type} (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    KayoProg.eval (__kayo_req_merge_type_lists (ε := ε) xs ys) (runFuel kayo_merge_type_lists_step __k) =
      match __kayo_fn_merge_type_lists_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_merge_type_lists KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, merge_type_lists_dispatch]
  cases __kayo_fn_merge_type_lists_fuel __k xs ys <;> rfl

theorem merge_type_lists_request_run (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    KayoProg.run (__kayo_req_merge_type_lists (ε := Empty) xs ys) (runFuel kayo_merge_type_lists_step __k) = __kayo_fn_merge_type_lists_fuel __k xs ys := by
  unfold KayoProg.run
  rw [merge_type_lists_request_eval]
  cases __kayo_fn_merge_type_lists_fuel __k xs ys <;> rfl


theorem merge_components_zero (a : KType) (b : KType) :
    __kayo_fn_merge_components_fuel 0 a b = .timeout := rfl

theorem merge_components_raw_succ (__k : Nat) (a : KType) (b : KType) :
    runFuel kayo_merge_type_lists_step (__k + 1) (.call_merge_components a b) =
      tagOutcome kayo_merge_type_listsOut.ret_merge_components (KayoProg.run (__kayo_body_merge_components a b) (runFuel kayo_merge_type_lists_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_merge_components a b) (runFuel kayo_merge_type_lists_step __k) kayo_merge_type_listsOut.ret_merge_components

theorem merge_components_succ (__k : Nat) (a : KType) (b : KType) :
    __kayo_fn_merge_components_fuel (__k + 1) a b = KayoProg.run (__kayo_body_merge_components a b) (runFuel kayo_merge_type_lists_step __k) := by
  unfold __kayo_fn_merge_components_fuel
  rw [merge_components_raw_succ]
  cases KayoProg.run (__kayo_body_merge_components a b) (runFuel kayo_merge_type_lists_step __k) <;> rfl

theorem merge_components_dispatch (__k : Nat) (a : KType) (b : KType) :
    runFuel kayo_merge_type_lists_step __k (.call_merge_components a b) = tagOutcome kayo_merge_type_listsOut.ret_merge_components (__kayo_fn_merge_components_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [merge_components_raw_succ, merge_components_succ]

theorem merge_components_return_tag (__k : Nat) (a : KType) (b : KType) (__out : kayo_merge_type_listsOut)
    (__h : runFuel kayo_merge_type_lists_step __k (.call_merge_components a b) = .ok __out) :
    ∃ __v : KType, __out = .ret_merge_components __v ∧ __kayo_fn_merge_components_fuel __k a b = .ok __v := by
  rw [merge_components_dispatch] at __h
  cases __r : __kayo_fn_merge_components_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem merge_components_request_eval {ε : Type} (__k : Nat) (a : KType) (b : KType) :
    KayoProg.eval (__kayo_req_merge_components (ε := ε) a b) (runFuel kayo_merge_type_lists_step __k) =
      match __kayo_fn_merge_components_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_merge_components KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, merge_components_dispatch]
  cases __kayo_fn_merge_components_fuel __k a b <;> rfl

theorem merge_components_request_run (__k : Nat) (a : KType) (b : KType) :
    KayoProg.run (__kayo_req_merge_components (ε := Empty) a b) (runFuel kayo_merge_type_lists_step __k) = __kayo_fn_merge_components_fuel __k a b := by
  unfold KayoProg.run
  rw [merge_components_request_eval]
  cases __kayo_fn_merge_components_fuel __k a b <;> rfl


theorem unify_type_zero (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    __kayo_fn_unify_type_fuel 0 formal actual inferred = .timeout := rfl

theorem unify_type_raw_succ (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    runFuel kayo_unify_type_step (__k + 1) (.call_unify_type formal actual inferred) =
      tagOutcome kayo_unify_typeOut.ret_unify_type (KayoProg.run (__kayo_body_unify_type formal actual inferred) (runFuel kayo_unify_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_type formal actual inferred) (runFuel kayo_unify_type_step __k) kayo_unify_typeOut.ret_unify_type

theorem unify_type_succ (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    __kayo_fn_unify_type_fuel (__k + 1) formal actual inferred = KayoProg.run (__kayo_body_unify_type formal actual inferred) (runFuel kayo_unify_type_step __k) := by
  unfold __kayo_fn_unify_type_fuel
  rw [unify_type_raw_succ]
  cases KayoProg.run (__kayo_body_unify_type formal actual inferred) (runFuel kayo_unify_type_step __k) <;> rfl

theorem unify_type_dispatch (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    runFuel kayo_unify_type_step __k (.call_unify_type formal actual inferred) = tagOutcome kayo_unify_typeOut.ret_unify_type (__kayo_fn_unify_type_fuel __k formal actual inferred) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_type_raw_succ, unify_type_succ]

theorem unify_type_return_tag (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (__out : kayo_unify_typeOut)
    (__h : runFuel kayo_unify_type_step __k (.call_unify_type formal actual inferred) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_unify_type __v ∧ __kayo_fn_unify_type_fuel __k formal actual inferred = .ok __v := by
  rw [unify_type_dispatch] at __h
  cases __r : __kayo_fn_unify_type_fuel __k formal actual inferred <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_type_request_eval {ε : Type} (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_unify_type (ε := ε) formal actual inferred) (runFuel kayo_unify_type_step __k) =
      match __kayo_fn_unify_type_fuel __k formal actual inferred with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_type_dispatch]
  cases __kayo_fn_unify_type_fuel __k formal actual inferred <;> rfl

theorem unify_type_request_run (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_unify_type (ε := Empty) formal actual inferred) (runFuel kayo_unify_type_step __k) = __kayo_fn_unify_type_fuel __k formal actual inferred := by
  unfold KayoProg.run
  rw [unify_type_request_eval]
  cases __kayo_fn_unify_type_fuel __k formal actual inferred <;> rfl


theorem unify_types_zero (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    __kayo_fn_unify_types_fuel 0 xs ys inferred = .timeout := rfl

theorem unify_types_raw_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    runFuel kayo_unify_type_step (__k + 1) (.call_unify_types xs ys inferred) =
      tagOutcome kayo_unify_typeOut.ret_unify_types (KayoProg.run (__kayo_body_unify_types xs ys inferred) (runFuel kayo_unify_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_types xs ys inferred) (runFuel kayo_unify_type_step __k) kayo_unify_typeOut.ret_unify_types

theorem unify_types_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    __kayo_fn_unify_types_fuel (__k + 1) xs ys inferred = KayoProg.run (__kayo_body_unify_types xs ys inferred) (runFuel kayo_unify_type_step __k) := by
  unfold __kayo_fn_unify_types_fuel
  rw [unify_types_raw_succ]
  cases KayoProg.run (__kayo_body_unify_types xs ys inferred) (runFuel kayo_unify_type_step __k) <;> rfl

theorem unify_types_dispatch (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    runFuel kayo_unify_type_step __k (.call_unify_types xs ys inferred) = tagOutcome kayo_unify_typeOut.ret_unify_types (__kayo_fn_unify_types_fuel __k xs ys inferred) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_types_raw_succ, unify_types_succ]

theorem unify_types_return_tag (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (__out : kayo_unify_typeOut)
    (__h : runFuel kayo_unify_type_step __k (.call_unify_types xs ys inferred) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_unify_types __v ∧ __kayo_fn_unify_types_fuel __k xs ys inferred = .ok __v := by
  rw [unify_types_dispatch] at __h
  cases __r : __kayo_fn_unify_types_fuel __k xs ys inferred <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_types_request_eval {ε : Type} (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_unify_types (ε := ε) xs ys inferred) (runFuel kayo_unify_type_step __k) =
      match __kayo_fn_unify_types_fuel __k xs ys inferred with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_types_dispatch]
  cases __kayo_fn_unify_types_fuel __k xs ys inferred <;> rfl

theorem unify_types_request_run (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_unify_types (ε := Empty) xs ys inferred) (runFuel kayo_unify_type_step __k) = __kayo_fn_unify_types_fuel __k xs ys inferred := by
  unfold KayoProg.run
  rw [unify_types_request_eval]
  cases __kayo_fn_unify_types_fuel __k xs ys inferred <;> rfl


theorem infer_record_zero (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_record_fuel 0 n ds fs env ls cur_tapes = .timeout := rfl

theorem infer_record_raw_succ (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step (__k + 1) (.call_infer_record n ds fs env ls cur_tapes) =
      tagOutcome kayo_infer_recordOut.ret_infer_record (KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) kayo_infer_recordOut.ret_infer_record

theorem infer_record_succ (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_record_fuel (__k + 1) n ds fs env ls cur_tapes = KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) := by
  unfold __kayo_fn_infer_record_fuel
  rw [infer_record_raw_succ]
  cases KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) <;> rfl

theorem infer_record_dispatch (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step __k (.call_infer_record n ds fs env ls cur_tapes) = tagOutcome kayo_infer_recordOut.ret_infer_record (__kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_record_raw_succ, infer_record_succ]

theorem infer_record_return_tag (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_recordOut)
    (__h : runFuel kayo_infer_record_step __k (.call_infer_record n ds fs env ls cur_tapes) = .ok __out) :
    ∃ __v : KType, __out = .ret_infer_record __v ∧ __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes = .ok __v := by
  rw [infer_record_dispatch] at __h
  cases __r : __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_record_request_eval {ε : Type} (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_record (ε := ε) n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) =
      match __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_record KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_record_dispatch]
  cases __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rfl

theorem infer_record_request_run (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_record (ε := Empty) n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) = __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes := by
  unfold KayoProg.run
  rw [infer_record_request_eval]
  cases __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rfl


theorem infer_call_zero (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_call_fuel 0 n op args env ls cur_tapes = .timeout := rfl

theorem infer_call_raw_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step (__k + 1) (.call_infer_call n op args env ls cur_tapes) =
      tagOutcome kayo_infer_recordOut.ret_infer_call (KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) kayo_infer_recordOut.ret_infer_call

theorem infer_call_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_call_fuel (__k + 1) n op args env ls cur_tapes = KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) := by
  unfold __kayo_fn_infer_call_fuel
  rw [infer_call_raw_succ]
  cases KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) <;> rfl

theorem infer_call_dispatch (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step __k (.call_infer_call n op args env ls cur_tapes) = tagOutcome kayo_infer_recordOut.ret_infer_call (__kayo_fn_infer_call_fuel __k n op args env ls cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_call_raw_succ, infer_call_succ]

theorem infer_call_return_tag (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_recordOut)
    (__h : runFuel kayo_infer_record_step __k (.call_infer_call n op args env ls cur_tapes) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_infer_call __v ∧ __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes = .ok __v := by
  rw [infer_call_dispatch] at __h
  cases __r : __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_call_request_eval {ε : Type} (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_call (ε := ε) n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) =
      match __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_call_dispatch]
  cases __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rfl

theorem infer_call_request_run (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_call (ε := Empty) n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) = __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes := by
  unfold KayoProg.run
  rw [infer_call_request_eval]
  cases __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rfl


theorem infer_simple_expr_type_zero (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_simple_expr_type_fuel 0 e env var_tys cur_tapes = .timeout := rfl

theorem infer_simple_expr_type_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step (__k + 1) (.call_infer_simple_expr_type e env var_tys cur_tapes) =
      tagOutcome kayo_infer_recordOut.ret_infer_simple_expr_type (KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) kayo_infer_recordOut.ret_infer_simple_expr_type

theorem infer_simple_expr_type_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_simple_expr_type_fuel (__k + 1) e env var_tys cur_tapes = KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) := by
  unfold __kayo_fn_infer_simple_expr_type_fuel
  rw [infer_simple_expr_type_raw_succ]
  cases KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) <;> rfl

theorem infer_simple_expr_type_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step __k (.call_infer_simple_expr_type e env var_tys cur_tapes) = tagOutcome kayo_infer_recordOut.ret_infer_simple_expr_type (__kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_simple_expr_type_raw_succ, infer_simple_expr_type_succ]

theorem infer_simple_expr_type_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_recordOut)
    (__h : runFuel kayo_infer_record_step __k (.call_infer_simple_expr_type e env var_tys cur_tapes) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_infer_simple_expr_type __v ∧ __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes = .ok __v := by
  rw [infer_simple_expr_type_dispatch] at __h
  cases __r : __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_simple_expr_type_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_simple_expr_type (ε := ε) e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) =
      match __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_simple_expr_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_simple_expr_type_dispatch]
  cases __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rfl

theorem infer_simple_expr_type_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_simple_expr_type (ε := Empty) e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) = __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes := by
  unfold KayoProg.run
  rw [infer_simple_expr_type_request_eval]
  cases __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rfl


theorem conflicting_type_zero (t : KType) :
    __kayo_fn_conflicting_type_fuel 0 t = .timeout := rfl

theorem conflicting_type_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_conflicting_type_step (__k + 1) (.call_conflicting_type t) =
      tagOutcome kayo_conflicting_typeOut.ret_conflicting_type (KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) kayo_conflicting_typeOut.ret_conflicting_type

theorem conflicting_type_succ (__k : Nat) (t : KType) :
    __kayo_fn_conflicting_type_fuel (__k + 1) t = KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) := by
  unfold __kayo_fn_conflicting_type_fuel
  rw [conflicting_type_raw_succ]
  cases KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) <;> rfl

theorem conflicting_type_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_conflicting_type_step __k (.call_conflicting_type t) = tagOutcome kayo_conflicting_typeOut.ret_conflicting_type (__kayo_fn_conflicting_type_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [conflicting_type_raw_succ, conflicting_type_succ]

theorem conflicting_type_return_tag (__k : Nat) (t : KType) (__out : kayo_conflicting_typeOut)
    (__h : runFuel kayo_conflicting_type_step __k (.call_conflicting_type t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_conflicting_type __v ∧ __kayo_fn_conflicting_type_fuel __k t = .ok __v := by
  rw [conflicting_type_dispatch] at __h
  cases __r : __kayo_fn_conflicting_type_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem conflicting_type_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_conflicting_type (ε := ε) t) (runFuel kayo_conflicting_type_step __k) =
      match __kayo_fn_conflicting_type_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_conflicting_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, conflicting_type_dispatch]
  cases __kayo_fn_conflicting_type_fuel __k t <;> rfl

theorem conflicting_type_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_conflicting_type (ε := Empty) t) (runFuel kayo_conflicting_type_step __k) = __kayo_fn_conflicting_type_fuel __k t := by
  unfold KayoProg.run
  rw [conflicting_type_request_eval]
  cases __kayo_fn_conflicting_type_fuel __k t <;> rfl


theorem effective_emits_zero (m : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_effective_emits_fuel 0 m env fuel = .timeout := rfl

theorem effective_emits_raw_succ (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_effective_emits_step (__k + 1) (.call_effective_emits m env fuel) =
      tagOutcome kayo_effective_emitsOut.ret_effective_emits (KayoProg.run (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k) kayo_effective_emitsOut.ret_effective_emits

theorem effective_emits_succ (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_effective_emits_fuel (__k + 1) m env fuel = KayoProg.run (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k) := by
  unfold __kayo_fn_effective_emits_fuel
  rw [effective_emits_raw_succ]
  cases KayoProg.run (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k) <;> rfl

theorem effective_emits_dispatch (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_effective_emits_step __k (.call_effective_emits m env fuel) = tagOutcome kayo_effective_emitsOut.ret_effective_emits (__kayo_fn_effective_emits_fuel __k m env fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [effective_emits_raw_succ, effective_emits_succ]

theorem effective_emits_return_tag (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) (__out : kayo_effective_emitsOut)
    (__h : runFuel kayo_effective_emits_step __k (.call_effective_emits m env fuel) = .ok __out) :
    ∃ __v : (Option String), __out = .ret_effective_emits __v ∧ __kayo_fn_effective_emits_fuel __k m env fuel = .ok __v := by
  rw [effective_emits_dispatch] at __h
  cases __r : __kayo_fn_effective_emits_fuel __k m env fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem effective_emits_request_eval {ε : Type} (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_effective_emits (ε := ε) m env fuel) (runFuel kayo_effective_emits_step __k) =
      match __kayo_fn_effective_emits_fuel __k m env fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_effective_emits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, effective_emits_dispatch]
  cases __kayo_fn_effective_emits_fuel __k m env fuel <;> rfl

theorem effective_emits_request_run (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.run (__kayo_req_effective_emits (ε := Empty) m env fuel) (runFuel kayo_effective_emits_step __k) = __kayo_fn_effective_emits_fuel __k m env fuel := by
  unfold KayoProg.run
  rw [effective_emits_request_eval]
  cases __kayo_fn_effective_emits_fuel __k m env fuel <;> rfl


theorem refinement_incompatible_zero (m : String) (base : String) (env : CheckEnv) :
    __kayo_fn_refinement_incompatible_fuel 0 m base env = .timeout := rfl

theorem refinement_incompatible_raw_succ (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    runFuel kayo_refinement_incompatible_step (__k + 1) (.call_refinement_incompatible m base env) =
      tagOutcome kayo_refinement_incompatibleOut.ret_refinement_incompatible (KayoProg.run (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k) kayo_refinement_incompatibleOut.ret_refinement_incompatible

theorem refinement_incompatible_succ (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    __kayo_fn_refinement_incompatible_fuel (__k + 1) m base env = KayoProg.run (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k) := by
  unfold __kayo_fn_refinement_incompatible_fuel
  rw [refinement_incompatible_raw_succ]
  cases KayoProg.run (__kayo_body_refinement_incompatible m base env) (runFuel kayo_refinement_incompatible_step __k) <;> rfl

theorem refinement_incompatible_dispatch (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    runFuel kayo_refinement_incompatible_step __k (.call_refinement_incompatible m base env) = tagOutcome kayo_refinement_incompatibleOut.ret_refinement_incompatible (__kayo_fn_refinement_incompatible_fuel __k m base env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [refinement_incompatible_raw_succ, refinement_incompatible_succ]

theorem refinement_incompatible_return_tag (__k : Nat) (m : String) (base : String) (env : CheckEnv) (__out : kayo_refinement_incompatibleOut)
    (__h : runFuel kayo_refinement_incompatible_step __k (.call_refinement_incompatible m base env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_refinement_incompatible __v ∧ __kayo_fn_refinement_incompatible_fuel __k m base env = .ok __v := by
  rw [refinement_incompatible_dispatch] at __h
  cases __r : __kayo_fn_refinement_incompatible_fuel __k m base env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem refinement_incompatible_request_eval {ε : Type} (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_refinement_incompatible (ε := ε) m base env) (runFuel kayo_refinement_incompatible_step __k) =
      match __kayo_fn_refinement_incompatible_fuel __k m base env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_refinement_incompatible KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, refinement_incompatible_dispatch]
  cases __kayo_fn_refinement_incompatible_fuel __k m base env <;> rfl

theorem refinement_incompatible_request_run (__k : Nat) (m : String) (base : String) (env : CheckEnv) :
    KayoProg.run (__kayo_req_refinement_incompatible (ε := Empty) m base env) (runFuel kayo_refinement_incompatible_step __k) = __kayo_fn_refinement_incompatible_fuel __k m base env := by
  unfold KayoProg.run
  rw [refinement_incompatible_request_eval]
  cases __kayo_fn_refinement_incompatible_fuel __k m base env <;> rfl


theorem machine_subsumes_loop_zero (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_machine_subsumes_loop_fuel 0 cur sup env fuel = .timeout := rfl

theorem machine_subsumes_loop_raw_succ (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_machine_subsumes_loop_step (__k + 1) (.call_machine_subsumes_loop cur sup env fuel) =
      tagOutcome kayo_machine_subsumes_loopOut.ret_machine_subsumes_loop (KayoProg.run (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) kayo_machine_subsumes_loopOut.ret_machine_subsumes_loop

theorem machine_subsumes_loop_succ (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_machine_subsumes_loop_fuel (__k + 1) cur sup env fuel = KayoProg.run (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) := by
  unfold __kayo_fn_machine_subsumes_loop_fuel
  rw [machine_subsumes_loop_raw_succ]
  cases KayoProg.run (__kayo_body_machine_subsumes_loop cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) <;> rfl

theorem machine_subsumes_loop_dispatch (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_machine_subsumes_loop_step __k (.call_machine_subsumes_loop cur sup env fuel) = tagOutcome kayo_machine_subsumes_loopOut.ret_machine_subsumes_loop (__kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [machine_subsumes_loop_raw_succ, machine_subsumes_loop_succ]

theorem machine_subsumes_loop_return_tag (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) (__out : kayo_machine_subsumes_loopOut)
    (__h : runFuel kayo_machine_subsumes_loop_step __k (.call_machine_subsumes_loop cur sup env fuel) = .ok __out) :
    ∃ __v : Bool, __out = .ret_machine_subsumes_loop __v ∧ __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel = .ok __v := by
  rw [machine_subsumes_loop_dispatch] at __h
  cases __r : __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem machine_subsumes_loop_request_eval {ε : Type} (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_machine_subsumes_loop (ε := ε) cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) =
      match __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_machine_subsumes_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, machine_subsumes_loop_dispatch]
  cases __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel <;> rfl

theorem machine_subsumes_loop_request_run (__k : Nat) (cur : String) (sup : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.run (__kayo_req_machine_subsumes_loop (ε := Empty) cur sup env fuel) (runFuel kayo_machine_subsumes_loop_step __k) = __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel := by
  unfold KayoProg.run
  rw [machine_subsumes_loop_request_eval]
  cases __kayo_fn_machine_subsumes_loop_fuel __k cur sup env fuel <;> rfl


theorem type_lists_compatible_zero (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    __kayo_fn_type_lists_compatible_fuel 0 xs ys env = .timeout := rfl

theorem type_lists_compatible_raw_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step (__k + 1) (.call_type_lists_compatible xs ys env) =
      tagOutcome kayo_type_lists_compatibleOut.ret_type_lists_compatible (KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) kayo_type_lists_compatibleOut.ret_type_lists_compatible

theorem type_lists_compatible_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    __kayo_fn_type_lists_compatible_fuel (__k + 1) xs ys env = KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) := by
  unfold __kayo_fn_type_lists_compatible_fuel
  rw [type_lists_compatible_raw_succ]
  cases KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) <;> rfl

theorem type_lists_compatible_dispatch (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step __k (.call_type_lists_compatible xs ys env) = tagOutcome kayo_type_lists_compatibleOut.ret_type_lists_compatible (__kayo_fn_type_lists_compatible_fuel __k xs ys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [type_lists_compatible_raw_succ, type_lists_compatible_succ]

theorem type_lists_compatible_return_tag (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) (__out : kayo_type_lists_compatibleOut)
    (__h : runFuel kayo_type_lists_compatible_step __k (.call_type_lists_compatible xs ys env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_type_lists_compatible __v ∧ __kayo_fn_type_lists_compatible_fuel __k xs ys env = .ok __v := by
  rw [type_lists_compatible_dispatch] at __h
  cases __r : __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem type_lists_compatible_request_eval {ε : Type} (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_type_lists_compatible (ε := ε) xs ys env) (runFuel kayo_type_lists_compatible_step __k) =
      match __kayo_fn_type_lists_compatible_fuel __k xs ys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_type_lists_compatible KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, type_lists_compatible_dispatch]
  cases __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rfl

theorem type_lists_compatible_request_run (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_type_lists_compatible (ε := Empty) xs ys env) (runFuel kayo_type_lists_compatible_step __k) = __kayo_fn_type_lists_compatible_fuel __k xs ys env := by
  unfold KayoProg.run
  rw [type_lists_compatible_request_eval]
  cases __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rfl


theorem types_compatible_zero (expected : KType) (actual : KType) (env : CheckEnv) :
    __kayo_fn_types_compatible_fuel 0 expected actual env = .timeout := rfl

theorem types_compatible_raw_succ (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step (__k + 1) (.call_types_compatible expected actual env) =
      tagOutcome kayo_type_lists_compatibleOut.ret_types_compatible (KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) kayo_type_lists_compatibleOut.ret_types_compatible

theorem types_compatible_succ (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    __kayo_fn_types_compatible_fuel (__k + 1) expected actual env = KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) := by
  unfold __kayo_fn_types_compatible_fuel
  rw [types_compatible_raw_succ]
  cases KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) <;> rfl

theorem types_compatible_dispatch (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step __k (.call_types_compatible expected actual env) = tagOutcome kayo_type_lists_compatibleOut.ret_types_compatible (__kayo_fn_types_compatible_fuel __k expected actual env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [types_compatible_raw_succ, types_compatible_succ]

theorem types_compatible_return_tag (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) (__out : kayo_type_lists_compatibleOut)
    (__h : runFuel kayo_type_lists_compatible_step __k (.call_types_compatible expected actual env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_types_compatible __v ∧ __kayo_fn_types_compatible_fuel __k expected actual env = .ok __v := by
  rw [types_compatible_dispatch] at __h
  cases __r : __kayo_fn_types_compatible_fuel __k expected actual env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem types_compatible_request_eval {ε : Type} (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_types_compatible (ε := ε) expected actual env) (runFuel kayo_type_lists_compatible_step __k) =
      match __kayo_fn_types_compatible_fuel __k expected actual env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_types_compatible KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, types_compatible_dispatch]
  cases __kayo_fn_types_compatible_fuel __k expected actual env <;> rfl

theorem types_compatible_request_run (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    KayoProg.run (__kayo_req_types_compatible (ε := Empty) expected actual env) (runFuel kayo_type_lists_compatible_step __k) = __kayo_fn_types_compatible_fuel __k expected actual env := by
  unfold KayoProg.run
  rw [types_compatible_request_eval]
  cases __kayo_fn_types_compatible_fuel __k expected actual env <;> rfl


theorem check_arguments_zero (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    __kayo_fn_check_arguments_fuel 0 args types env = .timeout := rfl

theorem check_arguments_raw_succ (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    runFuel kayo_check_arguments_step (__k + 1) (.call_check_arguments args types env) =
      tagOutcome kayo_check_argumentsOut.ret_check_arguments (KayoProg.run (__kayo_body_check_arguments args types env) (runFuel kayo_check_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_arguments args types env) (runFuel kayo_check_arguments_step __k) kayo_check_argumentsOut.ret_check_arguments

theorem check_arguments_succ (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    __kayo_fn_check_arguments_fuel (__k + 1) args types env = KayoProg.run (__kayo_body_check_arguments args types env) (runFuel kayo_check_arguments_step __k) := by
  unfold __kayo_fn_check_arguments_fuel
  rw [check_arguments_raw_succ]
  cases KayoProg.run (__kayo_body_check_arguments args types env) (runFuel kayo_check_arguments_step __k) <;> rfl

theorem check_arguments_dispatch (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    runFuel kayo_check_arguments_step __k (.call_check_arguments args types env) = tagOutcome kayo_check_argumentsOut.ret_check_arguments (__kayo_fn_check_arguments_fuel __k args types env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_arguments_raw_succ, check_arguments_succ]

theorem check_arguments_return_tag (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) (__out : kayo_check_argumentsOut)
    (__h : runFuel kayo_check_arguments_step __k (.call_check_arguments args types env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_arguments __v ∧ __kayo_fn_check_arguments_fuel __k args types env = .ok __v := by
  rw [check_arguments_dispatch] at __h
  cases __r : __kayo_fn_check_arguments_fuel __k args types env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_arguments_request_eval {ε : Type} (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_arguments (ε := ε) args types env) (runFuel kayo_check_arguments_step __k) =
      match __kayo_fn_check_arguments_fuel __k args types env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_arguments KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_arguments_dispatch]
  cases __kayo_fn_check_arguments_fuel __k args types env <;> rfl

theorem check_arguments_request_run (__k : Nat) (args : (List KExpr)) (types : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_arguments (ε := Empty) args types env) (runFuel kayo_check_arguments_step __k) = __kayo_fn_check_arguments_fuel __k args types env := by
  unfold KayoProg.run
  rw [check_arguments_request_eval]
  cases __kayo_fn_check_arguments_fuel __k args types env <;> rfl


theorem visible_types_zero (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel 0 ts env = .timeout := rfl

theorem visible_types_raw_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_types_step (__k + 1) (.call_visible_types ts env) =
      tagOutcome kayo_visible_typesOut.ret_visible_types (KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k) kayo_visible_typesOut.ret_visible_types

theorem visible_types_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel (__k + 1) ts env = KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k) := by
  unfold __kayo_fn_visible_types_fuel
  rw [visible_types_raw_succ]
  cases KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k) <;> rfl

theorem visible_types_dispatch (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_types_step __k (.call_visible_types ts env) = tagOutcome kayo_visible_typesOut.ret_visible_types (__kayo_fn_visible_types_fuel __k ts env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [visible_types_raw_succ, visible_types_succ]

theorem visible_types_return_tag (__k : Nat) (ts : (List KType)) (env : CheckEnv) (__out : kayo_visible_typesOut)
    (__h : runFuel kayo_visible_types_step __k (.call_visible_types ts env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_visible_types __v ∧ __kayo_fn_visible_types_fuel __k ts env = .ok __v := by
  rw [visible_types_dispatch] at __h
  cases __r : __kayo_fn_visible_types_fuel __k ts env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem visible_types_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_visible_types (ε := ε) ts env) (runFuel kayo_visible_types_step __k) =
      match __kayo_fn_visible_types_fuel __k ts env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_visible_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, visible_types_dispatch]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl

theorem visible_types_request_run (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_visible_types (ε := Empty) ts env) (runFuel kayo_visible_types_step __k) = __kayo_fn_visible_types_fuel __k ts env := by
  unfold KayoProg.run
  rw [visible_types_request_eval]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl


theorem zip_fields_zero (names : (List String)) (ps : (List MPat)) :
    __kayo_fn_zip_fields_fuel 0 names ps = .timeout := rfl

theorem zip_fields_raw_succ (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    runFuel kayo_zip_fields_step (__k + 1) (.call_zip_fields names ps) =
      tagOutcome kayo_zip_fieldsOut.ret_zip_fields (KayoProg.run (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k) kayo_zip_fieldsOut.ret_zip_fields

theorem zip_fields_succ (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    __kayo_fn_zip_fields_fuel (__k + 1) names ps = KayoProg.run (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k) := by
  unfold __kayo_fn_zip_fields_fuel
  rw [zip_fields_raw_succ]
  cases KayoProg.run (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k) <;> rfl

theorem zip_fields_dispatch (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    runFuel kayo_zip_fields_step __k (.call_zip_fields names ps) = tagOutcome kayo_zip_fieldsOut.ret_zip_fields (__kayo_fn_zip_fields_fuel __k names ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [zip_fields_raw_succ, zip_fields_succ]

theorem zip_fields_return_tag (__k : Nat) (names : (List String)) (ps : (List MPat)) (__out : kayo_zip_fieldsOut)
    (__h : runFuel kayo_zip_fields_step __k (.call_zip_fields names ps) = .ok __out) :
    ∃ __v : (List (String × MPat)), __out = .ret_zip_fields __v ∧ __kayo_fn_zip_fields_fuel __k names ps = .ok __v := by
  rw [zip_fields_dispatch] at __h
  cases __r : __kayo_fn_zip_fields_fuel __k names ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem zip_fields_request_eval {ε : Type} (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    KayoProg.eval (__kayo_req_zip_fields (ε := ε) names ps) (runFuel kayo_zip_fields_step __k) =
      match __kayo_fn_zip_fields_fuel __k names ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_zip_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, zip_fields_dispatch]
  cases __kayo_fn_zip_fields_fuel __k names ps <;> rfl

theorem zip_fields_request_run (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    KayoProg.run (__kayo_req_zip_fields (ε := Empty) names ps) (runFuel kayo_zip_fields_step __k) = __kayo_fn_zip_fields_fuel __k names ps := by
  unfold KayoProg.run
  rw [zip_fields_request_eval]
  cases __kayo_fn_zip_fields_fuel __k names ps <;> rfl


theorem tuple_malts_zero (ps : (List KPat)) :
    __kayo_fn_tuple_malts_fuel 0 ps = .timeout := rfl

theorem tuple_malts_raw_succ (__k : Nat) (ps : (List KPat)) :
    runFuel kayo_tuple_malts_step (__k + 1) (.call_tuple_malts ps) =
      tagOutcome kayo_tuple_maltsOut.ret_tuple_malts (KayoProg.run (__kayo_body_tuple_malts ps) (runFuel kayo_tuple_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_tuple_malts ps) (runFuel kayo_tuple_malts_step __k) kayo_tuple_maltsOut.ret_tuple_malts

theorem tuple_malts_succ (__k : Nat) (ps : (List KPat)) :
    __kayo_fn_tuple_malts_fuel (__k + 1) ps = KayoProg.run (__kayo_body_tuple_malts ps) (runFuel kayo_tuple_malts_step __k) := by
  unfold __kayo_fn_tuple_malts_fuel
  rw [tuple_malts_raw_succ]
  cases KayoProg.run (__kayo_body_tuple_malts ps) (runFuel kayo_tuple_malts_step __k) <;> rfl

theorem tuple_malts_dispatch (__k : Nat) (ps : (List KPat)) :
    runFuel kayo_tuple_malts_step __k (.call_tuple_malts ps) = tagOutcome kayo_tuple_maltsOut.ret_tuple_malts (__kayo_fn_tuple_malts_fuel __k ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [tuple_malts_raw_succ, tuple_malts_succ]

theorem tuple_malts_return_tag (__k : Nat) (ps : (List KPat)) (__out : kayo_tuple_maltsOut)
    (__h : runFuel kayo_tuple_malts_step __k (.call_tuple_malts ps) = .ok __out) :
    ∃ __v : (List (MPat × ((List String) × Bool))), __out = .ret_tuple_malts __v ∧ __kayo_fn_tuple_malts_fuel __k ps = .ok __v := by
  rw [tuple_malts_dispatch] at __h
  cases __r : __kayo_fn_tuple_malts_fuel __k ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem tuple_malts_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) :
    KayoProg.eval (__kayo_req_tuple_malts (ε := ε) ps) (runFuel kayo_tuple_malts_step __k) =
      match __kayo_fn_tuple_malts_fuel __k ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_tuple_malts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, tuple_malts_dispatch]
  cases __kayo_fn_tuple_malts_fuel __k ps <;> rfl

theorem tuple_malts_request_run (__k : Nat) (ps : (List KPat)) :
    KayoProg.run (__kayo_req_tuple_malts (ε := Empty) ps) (runFuel kayo_tuple_malts_step __k) = __kayo_fn_tuple_malts_fuel __k ps := by
  unfold KayoProg.run
  rw [tuple_malts_request_eval]
  cases __kayo_fn_tuple_malts_fuel __k ps <;> rfl


theorem entry_pat_malts_zero (es : (List (String × KPat))) :
    __kayo_fn_entry_pat_malts_fuel 0 es = .timeout := rfl

theorem entry_pat_malts_raw_succ (__k : Nat) (es : (List (String × KPat))) :
    runFuel kayo_tuple_malts_step (__k + 1) (.call_entry_pat_malts es) =
      tagOutcome kayo_tuple_maltsOut.ret_entry_pat_malts (KayoProg.run (__kayo_body_entry_pat_malts es) (runFuel kayo_tuple_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_entry_pat_malts es) (runFuel kayo_tuple_malts_step __k) kayo_tuple_maltsOut.ret_entry_pat_malts

theorem entry_pat_malts_succ (__k : Nat) (es : (List (String × KPat))) :
    __kayo_fn_entry_pat_malts_fuel (__k + 1) es = KayoProg.run (__kayo_body_entry_pat_malts es) (runFuel kayo_tuple_malts_step __k) := by
  unfold __kayo_fn_entry_pat_malts_fuel
  rw [entry_pat_malts_raw_succ]
  cases KayoProg.run (__kayo_body_entry_pat_malts es) (runFuel kayo_tuple_malts_step __k) <;> rfl

theorem entry_pat_malts_dispatch (__k : Nat) (es : (List (String × KPat))) :
    runFuel kayo_tuple_malts_step __k (.call_entry_pat_malts es) = tagOutcome kayo_tuple_maltsOut.ret_entry_pat_malts (__kayo_fn_entry_pat_malts_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [entry_pat_malts_raw_succ, entry_pat_malts_succ]

theorem entry_pat_malts_return_tag (__k : Nat) (es : (List (String × KPat))) (__out : kayo_tuple_maltsOut)
    (__h : runFuel kayo_tuple_malts_step __k (.call_entry_pat_malts es) = .ok __out) :
    ∃ __v : (List (List (MPat × ((List String) × Bool)))), __out = .ret_entry_pat_malts __v ∧ __kayo_fn_entry_pat_malts_fuel __k es = .ok __v := by
  rw [entry_pat_malts_dispatch] at __h
  cases __r : __kayo_fn_entry_pat_malts_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem entry_pat_malts_request_eval {ε : Type} (__k : Nat) (es : (List (String × KPat))) :
    KayoProg.eval (__kayo_req_entry_pat_malts (ε := ε) es) (runFuel kayo_tuple_malts_step __k) =
      match __kayo_fn_entry_pat_malts_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_entry_pat_malts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, entry_pat_malts_dispatch]
  cases __kayo_fn_entry_pat_malts_fuel __k es <;> rfl

theorem entry_pat_malts_request_run (__k : Nat) (es : (List (String × KPat))) :
    KayoProg.run (__kayo_req_entry_pat_malts (ε := Empty) es) (runFuel kayo_tuple_malts_step __k) = __kayo_fn_entry_pat_malts_fuel __k es := by
  unfold KayoProg.run
  rw [entry_pat_malts_request_eval]
  cases __kayo_fn_entry_pat_malts_fuel __k es <;> rfl


theorem rec_malts_zero (key : String) (fps : KFieldPatList) :
    __kayo_fn_rec_malts_fuel 0 key fps = .timeout := rfl

theorem rec_malts_raw_succ (__k : Nat) (key : String) (fps : KFieldPatList) :
    runFuel kayo_tuple_malts_step (__k + 1) (.call_rec_malts key fps) =
      tagOutcome kayo_tuple_maltsOut.ret_rec_malts (KayoProg.run (__kayo_body_rec_malts key fps) (runFuel kayo_tuple_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rec_malts key fps) (runFuel kayo_tuple_malts_step __k) kayo_tuple_maltsOut.ret_rec_malts

theorem rec_malts_succ (__k : Nat) (key : String) (fps : KFieldPatList) :
    __kayo_fn_rec_malts_fuel (__k + 1) key fps = KayoProg.run (__kayo_body_rec_malts key fps) (runFuel kayo_tuple_malts_step __k) := by
  unfold __kayo_fn_rec_malts_fuel
  rw [rec_malts_raw_succ]
  cases KayoProg.run (__kayo_body_rec_malts key fps) (runFuel kayo_tuple_malts_step __k) <;> rfl

theorem rec_malts_dispatch (__k : Nat) (key : String) (fps : KFieldPatList) :
    runFuel kayo_tuple_malts_step __k (.call_rec_malts key fps) = tagOutcome kayo_tuple_maltsOut.ret_rec_malts (__kayo_fn_rec_malts_fuel __k key fps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rec_malts_raw_succ, rec_malts_succ]

theorem rec_malts_return_tag (__k : Nat) (key : String) (fps : KFieldPatList) (__out : kayo_tuple_maltsOut)
    (__h : runFuel kayo_tuple_malts_step __k (.call_rec_malts key fps) = .ok __out) :
    ∃ __v : (List (MPat × ((List String) × Bool))), __out = .ret_rec_malts __v ∧ __kayo_fn_rec_malts_fuel __k key fps = .ok __v := by
  rw [rec_malts_dispatch] at __h
  cases __r : __kayo_fn_rec_malts_fuel __k key fps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rec_malts_request_eval {ε : Type} (__k : Nat) (key : String) (fps : KFieldPatList) :
    KayoProg.eval (__kayo_req_rec_malts (ε := ε) key fps) (runFuel kayo_tuple_malts_step __k) =
      match __kayo_fn_rec_malts_fuel __k key fps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rec_malts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rec_malts_dispatch]
  cases __kayo_fn_rec_malts_fuel __k key fps <;> rfl

theorem rec_malts_request_run (__k : Nat) (key : String) (fps : KFieldPatList) :
    KayoProg.run (__kayo_req_rec_malts (ε := Empty) key fps) (runFuel kayo_tuple_malts_step __k) = __kayo_fn_rec_malts_fuel __k key fps := by
  unfold KayoProg.run
  rw [rec_malts_request_eval]
  cases __kayo_fn_rec_malts_fuel __k key fps <;> rfl


theorem pats_malts_zero (ps : (List KPat)) :
    __kayo_fn_pats_malts_fuel 0 ps = .timeout := rfl

theorem pats_malts_raw_succ (__k : Nat) (ps : (List KPat)) :
    runFuel kayo_tuple_malts_step (__k + 1) (.call_pats_malts ps) =
      tagOutcome kayo_tuple_maltsOut.ret_pats_malts (KayoProg.run (__kayo_body_pats_malts ps) (runFuel kayo_tuple_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pats_malts ps) (runFuel kayo_tuple_malts_step __k) kayo_tuple_maltsOut.ret_pats_malts

theorem pats_malts_succ (__k : Nat) (ps : (List KPat)) :
    __kayo_fn_pats_malts_fuel (__k + 1) ps = KayoProg.run (__kayo_body_pats_malts ps) (runFuel kayo_tuple_malts_step __k) := by
  unfold __kayo_fn_pats_malts_fuel
  rw [pats_malts_raw_succ]
  cases KayoProg.run (__kayo_body_pats_malts ps) (runFuel kayo_tuple_malts_step __k) <;> rfl

theorem pats_malts_dispatch (__k : Nat) (ps : (List KPat)) :
    runFuel kayo_tuple_malts_step __k (.call_pats_malts ps) = tagOutcome kayo_tuple_maltsOut.ret_pats_malts (__kayo_fn_pats_malts_fuel __k ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pats_malts_raw_succ, pats_malts_succ]

theorem pats_malts_return_tag (__k : Nat) (ps : (List KPat)) (__out : kayo_tuple_maltsOut)
    (__h : runFuel kayo_tuple_malts_step __k (.call_pats_malts ps) = .ok __out) :
    ∃ __v : (List (List (MPat × ((List String) × Bool)))), __out = .ret_pats_malts __v ∧ __kayo_fn_pats_malts_fuel __k ps = .ok __v := by
  rw [pats_malts_dispatch] at __h
  cases __r : __kayo_fn_pats_malts_fuel __k ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pats_malts_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) :
    KayoProg.eval (__kayo_req_pats_malts (ε := ε) ps) (runFuel kayo_tuple_malts_step __k) =
      match __kayo_fn_pats_malts_fuel __k ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pats_malts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pats_malts_dispatch]
  cases __kayo_fn_pats_malts_fuel __k ps <;> rfl

theorem pats_malts_request_run (__k : Nat) (ps : (List KPat)) :
    KayoProg.run (__kayo_req_pats_malts (ε := Empty) ps) (runFuel kayo_tuple_malts_step __k) = __kayo_fn_pats_malts_fuel __k ps := by
  unfold KayoProg.run
  rw [pats_malts_request_eval]
  cases __kayo_fn_pats_malts_fuel __k ps <;> rfl


theorem list_malts_zero (es : (List KListPatElem)) :
    __kayo_fn_list_malts_fuel 0 es = .timeout := rfl

theorem list_malts_raw_succ (__k : Nat) (es : (List KListPatElem)) :
    runFuel kayo_tuple_malts_step (__k + 1) (.call_list_malts es) =
      tagOutcome kayo_tuple_maltsOut.ret_list_malts (KayoProg.run (__kayo_body_list_malts es) (runFuel kayo_tuple_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_list_malts es) (runFuel kayo_tuple_malts_step __k) kayo_tuple_maltsOut.ret_list_malts

theorem list_malts_succ (__k : Nat) (es : (List KListPatElem)) :
    __kayo_fn_list_malts_fuel (__k + 1) es = KayoProg.run (__kayo_body_list_malts es) (runFuel kayo_tuple_malts_step __k) := by
  unfold __kayo_fn_list_malts_fuel
  rw [list_malts_raw_succ]
  cases KayoProg.run (__kayo_body_list_malts es) (runFuel kayo_tuple_malts_step __k) <;> rfl

theorem list_malts_dispatch (__k : Nat) (es : (List KListPatElem)) :
    runFuel kayo_tuple_malts_step __k (.call_list_malts es) = tagOutcome kayo_tuple_maltsOut.ret_list_malts (__kayo_fn_list_malts_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [list_malts_raw_succ, list_malts_succ]

theorem list_malts_return_tag (__k : Nat) (es : (List KListPatElem)) (__out : kayo_tuple_maltsOut)
    (__h : runFuel kayo_tuple_malts_step __k (.call_list_malts es) = .ok __out) :
    ∃ __v : (List (MPat × ((List String) × Bool))), __out = .ret_list_malts __v ∧ __kayo_fn_list_malts_fuel __k es = .ok __v := by
  rw [list_malts_dispatch] at __h
  cases __r : __kayo_fn_list_malts_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem list_malts_request_eval {ε : Type} (__k : Nat) (es : (List KListPatElem)) :
    KayoProg.eval (__kayo_req_list_malts (ε := ε) es) (runFuel kayo_tuple_malts_step __k) =
      match __kayo_fn_list_malts_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_list_malts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, list_malts_dispatch]
  cases __kayo_fn_list_malts_fuel __k es <;> rfl

theorem list_malts_request_run (__k : Nat) (es : (List KListPatElem)) :
    KayoProg.run (__kayo_req_list_malts (ε := Empty) es) (runFuel kayo_tuple_malts_step __k) = __kayo_fn_list_malts_fuel __k es := by
  unfold KayoProg.run
  rw [list_malts_request_eval]
  cases __kayo_fn_list_malts_fuel __k es <;> rfl


theorem normalize_pat_zero (p : KPat) :
    __kayo_fn_normalize_pat_fuel 0 p = .timeout := rfl

theorem normalize_pat_raw_succ (__k : Nat) (p : KPat) :
    runFuel kayo_tuple_malts_step (__k + 1) (.call_normalize_pat p) =
      tagOutcome kayo_tuple_maltsOut.ret_normalize_pat (KayoProg.run (__kayo_body_normalize_pat p) (runFuel kayo_tuple_malts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_normalize_pat p) (runFuel kayo_tuple_malts_step __k) kayo_tuple_maltsOut.ret_normalize_pat

theorem normalize_pat_succ (__k : Nat) (p : KPat) :
    __kayo_fn_normalize_pat_fuel (__k + 1) p = KayoProg.run (__kayo_body_normalize_pat p) (runFuel kayo_tuple_malts_step __k) := by
  unfold __kayo_fn_normalize_pat_fuel
  rw [normalize_pat_raw_succ]
  cases KayoProg.run (__kayo_body_normalize_pat p) (runFuel kayo_tuple_malts_step __k) <;> rfl

theorem normalize_pat_dispatch (__k : Nat) (p : KPat) :
    runFuel kayo_tuple_malts_step __k (.call_normalize_pat p) = tagOutcome kayo_tuple_maltsOut.ret_normalize_pat (__kayo_fn_normalize_pat_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [normalize_pat_raw_succ, normalize_pat_succ]

theorem normalize_pat_return_tag (__k : Nat) (p : KPat) (__out : kayo_tuple_maltsOut)
    (__h : runFuel kayo_tuple_malts_step __k (.call_normalize_pat p) = .ok __out) :
    ∃ __v : (List (MPat × ((List String) × Bool))), __out = .ret_normalize_pat __v ∧ __kayo_fn_normalize_pat_fuel __k p = .ok __v := by
  rw [normalize_pat_dispatch] at __h
  cases __r : __kayo_fn_normalize_pat_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem normalize_pat_request_eval {ε : Type} (__k : Nat) (p : KPat) :
    KayoProg.eval (__kayo_req_normalize_pat (ε := ε) p) (runFuel kayo_tuple_malts_step __k) =
      match __kayo_fn_normalize_pat_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_normalize_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, normalize_pat_dispatch]
  cases __kayo_fn_normalize_pat_fuel __k p <;> rfl

theorem normalize_pat_request_run (__k : Nat) (p : KPat) :
    KayoProg.run (__kayo_req_normalize_pat (ε := Empty) p) (runFuel kayo_tuple_malts_step __k) = __kayo_fn_normalize_pat_fuel __k p := by
  unfold KayoProg.run
  rw [normalize_pat_request_eval]
  cases __kayo_fn_normalize_pat_fuel __k p <;> rfl


theorem replace_any_with_conflict_zero (t : KType) :
    __kayo_fn_replace_any_with_conflict_fuel 0 t = .timeout := rfl

theorem replace_any_with_conflict_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_replace_any_with_conflict_step (__k + 1) (.call_replace_any_with_conflict t) =
      tagOutcome kayo_replace_any_with_conflictOut.ret_replace_any_with_conflict (KayoProg.run (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k) kayo_replace_any_with_conflictOut.ret_replace_any_with_conflict

theorem replace_any_with_conflict_succ (__k : Nat) (t : KType) :
    __kayo_fn_replace_any_with_conflict_fuel (__k + 1) t = KayoProg.run (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k) := by
  unfold __kayo_fn_replace_any_with_conflict_fuel
  rw [replace_any_with_conflict_raw_succ]
  cases KayoProg.run (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k) <;> rfl

theorem replace_any_with_conflict_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_replace_any_with_conflict_step __k (.call_replace_any_with_conflict t) = tagOutcome kayo_replace_any_with_conflictOut.ret_replace_any_with_conflict (__kayo_fn_replace_any_with_conflict_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [replace_any_with_conflict_raw_succ, replace_any_with_conflict_succ]

theorem replace_any_with_conflict_return_tag (__k : Nat) (t : KType) (__out : kayo_replace_any_with_conflictOut)
    (__h : runFuel kayo_replace_any_with_conflict_step __k (.call_replace_any_with_conflict t) = .ok __out) :
    ∃ __v : KType, __out = .ret_replace_any_with_conflict __v ∧ __kayo_fn_replace_any_with_conflict_fuel __k t = .ok __v := by
  rw [replace_any_with_conflict_dispatch] at __h
  cases __r : __kayo_fn_replace_any_with_conflict_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem replace_any_with_conflict_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_replace_any_with_conflict (ε := ε) t) (runFuel kayo_replace_any_with_conflict_step __k) =
      match __kayo_fn_replace_any_with_conflict_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_replace_any_with_conflict KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, replace_any_with_conflict_dispatch]
  cases __kayo_fn_replace_any_with_conflict_fuel __k t <;> rfl

theorem replace_any_with_conflict_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_replace_any_with_conflict (ε := Empty) t) (runFuel kayo_replace_any_with_conflict_step __k) = __kayo_fn_replace_any_with_conflict_fuel __k t := by
  unfold KayoProg.run
  rw [replace_any_with_conflict_request_eval]
  cases __kayo_fn_replace_any_with_conflict_fuel __k t <;> rfl


theorem check_match_arms_static_zero (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_match_arms_static_fuel 0 arms scr_ty env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_match_arms_static_raw_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step (__k + 1) (.call_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_match_arms_staticOut.ret_check_match_arms_static (KayoProg.run (__kayo_body_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) kayo_check_match_arms_staticOut.ret_check_match_arms_static

theorem check_match_arms_static_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_match_arms_static_fuel (__k + 1) arms scr_ty env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) := by
  unfold __kayo_fn_check_match_arms_static_fuel
  rw [check_match_arms_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) <;> rfl

theorem check_match_arms_static_dispatch (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step __k (.call_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_match_arms_staticOut.ret_check_match_arms_static (__kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_match_arms_static_raw_succ, check_match_arms_static_succ]

theorem check_match_arms_static_return_tag (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_match_arms_staticOut)
    (__h : runFuel kayo_check_match_arms_static_step __k (.call_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_match_arms_static __v ∧ __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_match_arms_static_dispatch] at __h
  cases __r : __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_match_arms_static_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_match_arms_static (ε := ε) arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) =
      match __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_match_arms_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_match_arms_static_dispatch]
  cases __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_match_arms_static_request_run (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_match_arms_static (ε := Empty) arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) = __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_match_arms_static_request_eval]
  cases __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_list_elems_static_zero (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_list_elems_static_fuel 0 es env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_list_elems_static_raw_succ (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step (__k + 1) (.call_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_match_arms_staticOut.ret_check_list_elems_static (KayoProg.run (__kayo_body_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) kayo_check_match_arms_staticOut.ret_check_list_elems_static

theorem check_list_elems_static_succ (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_list_elems_static_fuel (__k + 1) es env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) := by
  unfold __kayo_fn_check_list_elems_static_fuel
  rw [check_list_elems_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) <;> rfl

theorem check_list_elems_static_dispatch (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step __k (.call_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_match_arms_staticOut.ret_check_list_elems_static (__kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_list_elems_static_raw_succ, check_list_elems_static_succ]

theorem check_list_elems_static_return_tag (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_match_arms_staticOut)
    (__h : runFuel kayo_check_match_arms_static_step __k (.call_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_list_elems_static __v ∧ __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_list_elems_static_dispatch] at __h
  cases __r : __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_list_elems_static_request_eval {ε : Type} (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_list_elems_static (ε := ε) es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) =
      match __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_list_elems_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_list_elems_static_dispatch]
  cases __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_list_elems_static_request_run (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_list_elems_static (ε := Empty) es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) = __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_list_elems_static_request_eval]
  cases __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_handle_arms_static_zero (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_handle_arms_static_fuel 0 arms env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_handle_arms_static_raw_succ (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step (__k + 1) (.call_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_match_arms_staticOut.ret_check_handle_arms_static (KayoProg.run (__kayo_body_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) kayo_check_match_arms_staticOut.ret_check_handle_arms_static

theorem check_handle_arms_static_succ (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_handle_arms_static_fuel (__k + 1) arms env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) := by
  unfold __kayo_fn_check_handle_arms_static_fuel
  rw [check_handle_arms_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) <;> rfl

theorem check_handle_arms_static_dispatch (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step __k (.call_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_match_arms_staticOut.ret_check_handle_arms_static (__kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_handle_arms_static_raw_succ, check_handle_arms_static_succ]

theorem check_handle_arms_static_return_tag (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_match_arms_staticOut)
    (__h : runFuel kayo_check_match_arms_static_step __k (.call_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_handle_arms_static __v ∧ __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_handle_arms_static_dispatch] at __h
  cases __r : __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_handle_arms_static_request_eval {ε : Type} (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_handle_arms_static (ε := ε) arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) =
      match __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_handle_arms_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_handle_arms_static_dispatch]
  cases __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_handle_arms_static_request_run (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_handle_arms_static (ε := Empty) arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) = __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_handle_arms_static_request_eval]
  cases __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_field_inits_static_zero (fs : (List KFieldInit)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_field_inits_static_fuel 0 fs env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_field_inits_static_raw_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step (__k + 1) (.call_check_field_inits_static fs env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_match_arms_staticOut.ret_check_field_inits_static (KayoProg.run (__kayo_body_check_field_inits_static fs env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_inits_static fs env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) kayo_check_match_arms_staticOut.ret_check_field_inits_static

theorem check_field_inits_static_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_field_inits_static_fuel (__k + 1) fs env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_field_inits_static fs env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) := by
  unfold __kayo_fn_check_field_inits_static_fuel
  rw [check_field_inits_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_inits_static fs env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) <;> rfl

theorem check_field_inits_static_dispatch (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step __k (.call_check_field_inits_static fs env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_match_arms_staticOut.ret_check_field_inits_static (__kayo_fn_check_field_inits_static_fuel __k fs env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_inits_static_raw_succ, check_field_inits_static_succ]

theorem check_field_inits_static_return_tag (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_match_arms_staticOut)
    (__h : runFuel kayo_check_match_arms_static_step __k (.call_check_field_inits_static fs env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_inits_static __v ∧ __kayo_fn_check_field_inits_static_fuel __k fs env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_field_inits_static_dispatch] at __h
  cases __r : __kayo_fn_check_field_inits_static_fuel __k fs env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_inits_static_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_field_inits_static (ε := ε) fs env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) =
      match __kayo_fn_check_field_inits_static_fuel __k fs env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_inits_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_inits_static_dispatch]
  cases __kayo_fn_check_field_inits_static_fuel __k fs env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_field_inits_static_request_run (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_field_inits_static (ε := Empty) fs env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) = __kayo_fn_check_field_inits_static_fuel __k fs env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_field_inits_static_request_eval]
  cases __kayo_fn_check_field_inits_static_fuel __k fs env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_exprs_static_zero (es : (List KExpr)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_exprs_static_fuel 0 es env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_exprs_static_raw_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step (__k + 1) (.call_check_exprs_static es env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_match_arms_staticOut.ret_check_exprs_static (KayoProg.run (__kayo_body_check_exprs_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_exprs_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) kayo_check_match_arms_staticOut.ret_check_exprs_static

theorem check_exprs_static_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_exprs_static_fuel (__k + 1) es env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_exprs_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) := by
  unfold __kayo_fn_check_exprs_static_fuel
  rw [check_exprs_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_exprs_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) <;> rfl

theorem check_exprs_static_dispatch (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step __k (.call_check_exprs_static es env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_match_arms_staticOut.ret_check_exprs_static (__kayo_fn_check_exprs_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_exprs_static_raw_succ, check_exprs_static_succ]

theorem check_exprs_static_return_tag (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_match_arms_staticOut)
    (__h : runFuel kayo_check_match_arms_static_step __k (.call_check_exprs_static es env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_exprs_static __v ∧ __kayo_fn_check_exprs_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_exprs_static_dispatch] at __h
  cases __r : __kayo_fn_check_exprs_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_exprs_static_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_exprs_static (ε := ε) es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) =
      match __kayo_fn_check_exprs_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_exprs_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_exprs_static_dispatch]
  cases __kayo_fn_check_exprs_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_exprs_static_request_run (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_exprs_static (ε := Empty) es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) = __kayo_fn_check_exprs_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_exprs_static_request_eval]
  cases __kayo_fn_check_exprs_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_block_static_env_zero (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_block_static_env_fuel 0 b env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_block_static_env_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step (__k + 1) (.call_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_match_arms_staticOut.ret_check_block_static_env (KayoProg.run (__kayo_body_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) kayo_check_match_arms_staticOut.ret_check_block_static_env

theorem check_block_static_env_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_block_static_env_fuel (__k + 1) b env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) := by
  unfold __kayo_fn_check_block_static_env_fuel
  rw [check_block_static_env_raw_succ]
  cases KayoProg.run (__kayo_body_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) <;> rfl

theorem check_block_static_env_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step __k (.call_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_match_arms_staticOut.ret_check_block_static_env (__kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_block_static_env_raw_succ, check_block_static_env_succ]

theorem check_block_static_env_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_match_arms_staticOut)
    (__h : runFuel kayo_check_match_arms_static_step __k (.call_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_check_block_static_env __v ∧ __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_block_static_env_dispatch] at __h
  cases __r : __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_block_static_env_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_block_static_env (ε := ε) b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) =
      match __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_block_static_env KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_block_static_env_dispatch]
  cases __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_block_static_env_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_block_static_env (ε := Empty) b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) = __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_block_static_env_request_eval]
  cases __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_block_static_zero (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_block_static_fuel 0 b env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_block_static_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step (__k + 1) (.call_check_block_static b env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_match_arms_staticOut.ret_check_block_static (KayoProg.run (__kayo_body_check_block_static b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_block_static b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) kayo_check_match_arms_staticOut.ret_check_block_static

theorem check_block_static_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_block_static_fuel (__k + 1) b env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_block_static b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) := by
  unfold __kayo_fn_check_block_static_fuel
  rw [check_block_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_block_static b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) <;> rfl

theorem check_block_static_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step __k (.call_check_block_static b env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_match_arms_staticOut.ret_check_block_static (__kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_block_static_raw_succ, check_block_static_succ]

theorem check_block_static_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_match_arms_staticOut)
    (__h : runFuel kayo_check_match_arms_static_step __k (.call_check_block_static b env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_block_static __v ∧ __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_block_static_dispatch] at __h
  cases __r : __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_block_static_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_block_static (ε := ε) b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) =
      match __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_block_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_block_static_dispatch]
  cases __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_block_static_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_block_static (ε := Empty) b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) = __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_block_static_request_eval]
  cases __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_expr_static_zero (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_expr_static_fuel 0 e env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_expr_static_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step (__k + 1) (.call_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_match_arms_staticOut.ret_check_expr_static (KayoProg.run (__kayo_body_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) kayo_check_match_arms_staticOut.ret_check_expr_static

theorem check_expr_static_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_expr_static_fuel (__k + 1) e env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) := by
  unfold __kayo_fn_check_expr_static_fuel
  rw [check_expr_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) <;> rfl

theorem check_expr_static_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_match_arms_static_step __k (.call_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_match_arms_staticOut.ret_check_expr_static (__kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_expr_static_raw_succ, check_expr_static_succ]

theorem check_expr_static_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_match_arms_staticOut)
    (__h : runFuel kayo_check_match_arms_static_step __k (.call_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_expr_static __v ∧ __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_expr_static_dispatch] at __h
  cases __r : __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_expr_static_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_expr_static (ε := ε) e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) =
      match __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_expr_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_expr_static_dispatch]
  cases __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_expr_static_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_expr_static (ε := Empty) e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_match_arms_static_step __k) = __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_expr_static_request_eval]
  cases __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_field_borrow_list_zero (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_list_fuel 0 es env var_tys = .timeout := rfl

theorem check_field_borrow_list_raw_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step (__k + 1) (.call_check_field_borrow_list es env var_tys) =
      tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_list (KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_list_step __k) kayo_check_field_borrow_listOut.ret_check_field_borrow_list

theorem check_field_borrow_list_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_list_fuel (__k + 1) es env var_tys = KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_list_step __k) := by
  unfold __kayo_fn_check_field_borrow_list_fuel
  rw [check_field_borrow_list_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_list_step __k) <;> rfl

theorem check_field_borrow_list_dispatch (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_list es env var_tys) = tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_list (__kayo_fn_check_field_borrow_list_fuel __k es env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_list_raw_succ, check_field_borrow_list_succ]

theorem check_field_borrow_list_return_tag (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_listOut)
    (__h : runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_list es env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_list __v ∧ __kayo_fn_check_field_borrow_list_fuel __k es env var_tys = .ok __v := by
  rw [check_field_borrow_list_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_list_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_list (ε := ε) es env var_tys) (runFuel kayo_check_field_borrow_list_step __k) =
      match __kayo_fn_check_field_borrow_list_fuel __k es env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_list_dispatch]
  cases __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rfl

theorem check_field_borrow_list_request_run (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_list (ε := Empty) es env var_tys) (runFuel kayo_check_field_borrow_list_step __k) = __kayo_fn_check_field_borrow_list_fuel __k es env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_list_request_eval]
  cases __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rfl


theorem check_field_borrow_inits_zero (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_inits_fuel 0 fs env var_tys = .timeout := rfl

theorem check_field_borrow_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step (__k + 1) (.call_check_field_borrow_inits fs env var_tys) =
      tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_inits (KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k) kayo_check_field_borrow_listOut.ret_check_field_borrow_inits

theorem check_field_borrow_inits_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_inits_fuel (__k + 1) fs env var_tys = KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k) := by
  unfold __kayo_fn_check_field_borrow_inits_fuel
  rw [check_field_borrow_inits_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k) <;> rfl

theorem check_field_borrow_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_inits fs env var_tys) = tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_inits (__kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_inits_raw_succ, check_field_borrow_inits_succ]

theorem check_field_borrow_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_listOut)
    (__h : runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_inits fs env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_inits __v ∧ __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys = .ok __v := by
  rw [check_field_borrow_inits_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_inits (ε := ε) fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k) =
      match __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_inits_dispatch]
  cases __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rfl

theorem check_field_borrow_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_inits (ε := Empty) fs env var_tys) (runFuel kayo_check_field_borrow_list_step __k) = __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_inits_request_eval]
  cases __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rfl


theorem check_field_borrow_expr_zero (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_expr_fuel 0 e env var_tys = .timeout := rfl

theorem check_field_borrow_expr_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step (__k + 1) (.call_check_field_borrow_expr e env var_tys) =
      tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_expr (KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_list_step __k) kayo_check_field_borrow_listOut.ret_check_field_borrow_expr

theorem check_field_borrow_expr_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_expr_fuel (__k + 1) e env var_tys = KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_list_step __k) := by
  unfold __kayo_fn_check_field_borrow_expr_fuel
  rw [check_field_borrow_expr_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_list_step __k) <;> rfl

theorem check_field_borrow_expr_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_expr e env var_tys) = tagOutcome kayo_check_field_borrow_listOut.ret_check_field_borrow_expr (__kayo_fn_check_field_borrow_expr_fuel __k e env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_expr_raw_succ, check_field_borrow_expr_succ]

theorem check_field_borrow_expr_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_listOut)
    (__h : runFuel kayo_check_field_borrow_list_step __k (.call_check_field_borrow_expr e env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_expr __v ∧ __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys = .ok __v := by
  rw [check_field_borrow_expr_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_expr (ε := ε) e env var_tys) (runFuel kayo_check_field_borrow_list_step __k) =
      match __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_expr_dispatch]
  cases __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rfl

theorem check_field_borrow_expr_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_expr (ε := Empty) e env var_tys) (runFuel kayo_check_field_borrow_list_step __k) = __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_expr_request_eval]
  cases __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rfl


theorem consume_field_inits_zero (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_field_inits_fuel 0 fs res var_tys env = .timeout := rfl

theorem consume_field_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_consume_field_inits_step (__k + 1) (.call_consume_field_inits fs res var_tys env) =
      tagOutcome kayo_consume_field_initsOut.ret_consume_field_inits (KayoProg.run (__kayo_body_consume_field_inits fs res var_tys env) (runFuel kayo_consume_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_field_inits fs res var_tys env) (runFuel kayo_consume_field_inits_step __k) kayo_consume_field_initsOut.ret_consume_field_inits

theorem consume_field_inits_succ (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_field_inits_fuel (__k + 1) fs res var_tys env = KayoProg.run (__kayo_body_consume_field_inits fs res var_tys env) (runFuel kayo_consume_field_inits_step __k) := by
  unfold __kayo_fn_consume_field_inits_fuel
  rw [consume_field_inits_raw_succ]
  cases KayoProg.run (__kayo_body_consume_field_inits fs res var_tys env) (runFuel kayo_consume_field_inits_step __k) <;> rfl

theorem consume_field_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_consume_field_inits_step __k (.call_consume_field_inits fs res var_tys env) = tagOutcome kayo_consume_field_initsOut.ret_consume_field_inits (__kayo_fn_consume_field_inits_fuel __k fs res var_tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_field_inits_raw_succ, consume_field_inits_succ]

theorem consume_field_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_consume_field_initsOut)
    (__h : runFuel kayo_consume_field_inits_step __k (.call_consume_field_inits fs res var_tys env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_field_inits __v ∧ __kayo_fn_consume_field_inits_fuel __k fs res var_tys env = .ok __v := by
  rw [consume_field_inits_dispatch] at __h
  cases __r : __kayo_fn_consume_field_inits_fuel __k fs res var_tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_field_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_field_inits (ε := ε) fs res var_tys env) (runFuel kayo_consume_field_inits_step __k) =
      match __kayo_fn_consume_field_inits_fuel __k fs res var_tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_field_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_field_inits_dispatch]
  cases __kayo_fn_consume_field_inits_fuel __k fs res var_tys env <;> rfl

theorem consume_field_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_field_inits (ε := Empty) fs res var_tys env) (runFuel kayo_consume_field_inits_step __k) = __kayo_fn_consume_field_inits_fuel __k fs res var_tys env := by
  unfold KayoProg.run
  rw [consume_field_inits_request_eval]
  cases __kayo_fn_consume_field_inits_fuel __k fs res var_tys env <;> rfl


theorem consume_expr_list_zero (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_expr_list_fuel 0 es res var_tys env = .timeout := rfl

theorem consume_expr_list_raw_succ (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_consume_field_inits_step (__k + 1) (.call_consume_expr_list es res var_tys env) =
      tagOutcome kayo_consume_field_initsOut.ret_consume_expr_list (KayoProg.run (__kayo_body_consume_expr_list es res var_tys env) (runFuel kayo_consume_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_expr_list es res var_tys env) (runFuel kayo_consume_field_inits_step __k) kayo_consume_field_initsOut.ret_consume_expr_list

theorem consume_expr_list_succ (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_expr_list_fuel (__k + 1) es res var_tys env = KayoProg.run (__kayo_body_consume_expr_list es res var_tys env) (runFuel kayo_consume_field_inits_step __k) := by
  unfold __kayo_fn_consume_expr_list_fuel
  rw [consume_expr_list_raw_succ]
  cases KayoProg.run (__kayo_body_consume_expr_list es res var_tys env) (runFuel kayo_consume_field_inits_step __k) <;> rfl

theorem consume_expr_list_dispatch (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_consume_field_inits_step __k (.call_consume_expr_list es res var_tys env) = tagOutcome kayo_consume_field_initsOut.ret_consume_expr_list (__kayo_fn_consume_expr_list_fuel __k es res var_tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_expr_list_raw_succ, consume_expr_list_succ]

theorem consume_expr_list_return_tag (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_consume_field_initsOut)
    (__h : runFuel kayo_consume_field_inits_step __k (.call_consume_expr_list es res var_tys env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_expr_list __v ∧ __kayo_fn_consume_expr_list_fuel __k es res var_tys env = .ok __v := by
  rw [consume_expr_list_dispatch] at __h
  cases __r : __kayo_fn_consume_expr_list_fuel __k es res var_tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_expr_list_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_expr_list (ε := ε) es res var_tys env) (runFuel kayo_consume_field_inits_step __k) =
      match __kayo_fn_consume_expr_list_fuel __k es res var_tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_expr_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_expr_list_dispatch]
  cases __kayo_fn_consume_expr_list_fuel __k es res var_tys env <;> rfl

theorem consume_expr_list_request_run (__k : Nat) (es : (List KExpr)) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_expr_list (ε := Empty) es res var_tys env) (runFuel kayo_consume_field_inits_step __k) = __kayo_fn_consume_expr_list_fuel __k es res var_tys env := by
  unfold KayoProg.run
  rw [consume_expr_list_request_eval]
  cases __kayo_fn_consume_expr_list_fuel __k es res var_tys env <;> rfl


theorem consume_callback_zero (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    __kayo_fn_consume_callback_fuel 0 pats types body res locals env moved = .timeout := rfl

theorem consume_callback_raw_succ (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    runFuel kayo_consume_field_inits_step (__k + 1) (.call_consume_callback pats types body res locals env moved) =
      tagOutcome kayo_consume_field_initsOut.ret_consume_callback (KayoProg.run (__kayo_body_consume_callback pats types body res locals env moved) (runFuel kayo_consume_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_callback pats types body res locals env moved) (runFuel kayo_consume_field_inits_step __k) kayo_consume_field_initsOut.ret_consume_callback

theorem consume_callback_succ (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    __kayo_fn_consume_callback_fuel (__k + 1) pats types body res locals env moved = KayoProg.run (__kayo_body_consume_callback pats types body res locals env moved) (runFuel kayo_consume_field_inits_step __k) := by
  unfold __kayo_fn_consume_callback_fuel
  rw [consume_callback_raw_succ]
  cases KayoProg.run (__kayo_body_consume_callback pats types body res locals env moved) (runFuel kayo_consume_field_inits_step __k) <;> rfl

theorem consume_callback_dispatch (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    runFuel kayo_consume_field_inits_step __k (.call_consume_callback pats types body res locals env moved) = tagOutcome kayo_consume_field_initsOut.ret_consume_callback (__kayo_fn_consume_callback_fuel __k pats types body res locals env moved) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_callback_raw_succ, consume_callback_succ]

theorem consume_callback_return_tag (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) (__out : kayo_consume_field_initsOut)
    (__h : runFuel kayo_consume_field_inits_step __k (.call_consume_callback pats types body res locals env moved) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_callback __v ∧ __kayo_fn_consume_callback_fuel __k pats types body res locals env moved = .ok __v := by
  rw [consume_callback_dispatch] at __h
  cases __r : __kayo_fn_consume_callback_fuel __k pats types body res locals env moved <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_callback_request_eval {ε : Type} (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    KayoProg.eval (__kayo_req_consume_callback (ε := ε) pats types body res locals env moved) (runFuel kayo_consume_field_inits_step __k) =
      match __kayo_fn_consume_callback_fuel __k pats types body res locals env moved with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_callback KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_callback_dispatch]
  cases __kayo_fn_consume_callback_fuel __k pats types body res locals env moved <;> rfl

theorem consume_callback_request_run (__k : Nat) (pats : (List KPat)) (types : (List KType)) (body : KExpr) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (moved : String) :
    KayoProg.run (__kayo_req_consume_callback (ε := Empty) pats types body res locals env moved) (runFuel kayo_consume_field_inits_step __k) = __kayo_fn_consume_callback_fuel __k pats types body res locals env moved := by
  unfold KayoProg.run
  rw [consume_callback_request_eval]
  cases __kayo_fn_consume_callback_fuel __k pats types body res locals env moved <;> rfl


theorem consume_call_zero (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_call_fuel 0 n op args res locals env = .timeout := rfl

theorem consume_call_raw_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_consume_field_inits_step (__k + 1) (.call_consume_call n op args res locals env) =
      tagOutcome kayo_consume_field_initsOut.ret_consume_call (KayoProg.run (__kayo_body_consume_call n op args res locals env) (runFuel kayo_consume_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_call n op args res locals env) (runFuel kayo_consume_field_inits_step __k) kayo_consume_field_initsOut.ret_consume_call

theorem consume_call_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_call_fuel (__k + 1) n op args res locals env = KayoProg.run (__kayo_body_consume_call n op args res locals env) (runFuel kayo_consume_field_inits_step __k) := by
  unfold __kayo_fn_consume_call_fuel
  rw [consume_call_raw_succ]
  cases KayoProg.run (__kayo_body_consume_call n op args res locals env) (runFuel kayo_consume_field_inits_step __k) <;> rfl

theorem consume_call_dispatch (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_consume_field_inits_step __k (.call_consume_call n op args res locals env) = tagOutcome kayo_consume_field_initsOut.ret_consume_call (__kayo_fn_consume_call_fuel __k n op args res locals env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_call_raw_succ, consume_call_succ]

theorem consume_call_return_tag (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_consume_field_initsOut)
    (__h : runFuel kayo_consume_field_inits_step __k (.call_consume_call n op args res locals env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_call __v ∧ __kayo_fn_consume_call_fuel __k n op args res locals env = .ok __v := by
  rw [consume_call_dispatch] at __h
  cases __r : __kayo_fn_consume_call_fuel __k n op args res locals env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_call_request_eval {ε : Type} (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_call (ε := ε) n op args res locals env) (runFuel kayo_consume_field_inits_step __k) =
      match __kayo_fn_consume_call_fuel __k n op args res locals env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_call_dispatch]
  cases __kayo_fn_consume_call_fuel __k n op args res locals env <;> rfl

theorem consume_call_request_run (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (res : (KayoMap String (String × Bool))) (locals : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_call (ε := Empty) n op args res locals env) (runFuel kayo_consume_field_inits_step __k) = __kayo_fn_consume_call_fuel __k n op args res locals env := by
  unfold KayoProg.run
  rw [consume_call_request_eval]
  cases __kayo_fn_consume_call_fuel __k n op args res locals env <;> rfl


theorem consume_expr_moves_zero (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_expr_moves_fuel 0 e res var_tys env = .timeout := rfl

theorem consume_expr_moves_raw_succ (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_consume_field_inits_step (__k + 1) (.call_consume_expr_moves e res var_tys env) =
      tagOutcome kayo_consume_field_initsOut.ret_consume_expr_moves (KayoProg.run (__kayo_body_consume_expr_moves e res var_tys env) (runFuel kayo_consume_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_consume_expr_moves e res var_tys env) (runFuel kayo_consume_field_inits_step __k) kayo_consume_field_initsOut.ret_consume_expr_moves

theorem consume_expr_moves_succ (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_consume_expr_moves_fuel (__k + 1) e res var_tys env = KayoProg.run (__kayo_body_consume_expr_moves e res var_tys env) (runFuel kayo_consume_field_inits_step __k) := by
  unfold __kayo_fn_consume_expr_moves_fuel
  rw [consume_expr_moves_raw_succ]
  cases KayoProg.run (__kayo_body_consume_expr_moves e res var_tys env) (runFuel kayo_consume_field_inits_step __k) <;> rfl

theorem consume_expr_moves_dispatch (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_consume_field_inits_step __k (.call_consume_expr_moves e res var_tys env) = tagOutcome kayo_consume_field_initsOut.ret_consume_expr_moves (__kayo_fn_consume_expr_moves_fuel __k e res var_tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [consume_expr_moves_raw_succ, consume_expr_moves_succ]

theorem consume_expr_moves_return_tag (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_consume_field_initsOut)
    (__h : runFuel kayo_consume_field_inits_step __k (.call_consume_expr_moves e res var_tys env) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_consume_expr_moves __v ∧ __kayo_fn_consume_expr_moves_fuel __k e res var_tys env = .ok __v := by
  rw [consume_expr_moves_dispatch] at __h
  cases __r : __kayo_fn_consume_expr_moves_fuel __k e res var_tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem consume_expr_moves_request_eval {ε : Type} (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_consume_expr_moves (ε := ε) e res var_tys env) (runFuel kayo_consume_field_inits_step __k) =
      match __kayo_fn_consume_expr_moves_fuel __k e res var_tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_consume_expr_moves KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, consume_expr_moves_dispatch]
  cases __kayo_fn_consume_expr_moves_fuel __k e res var_tys env <;> rfl

theorem consume_expr_moves_request_run (__k : Nat) (e : KExpr) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_consume_expr_moves (ε := Empty) e res var_tys env) (runFuel kayo_consume_field_inits_step __k) = __kayo_fn_consume_expr_moves_fuel __k e res var_tys env := by
  unfold KayoProg.run
  rw [consume_expr_moves_request_eval]
  cases __kayo_fn_consume_expr_moves_fuel __k e res var_tys env <;> rfl


theorem check_match_arms_res_loop_zero (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    __kayo_fn_check_match_arms_res_loop_fuel 0 arms scr_ty moved env base_res var_tys cur_tapes acc_res = .timeout := rfl

theorem check_match_arms_res_loop_raw_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    runFuel kayo_consume_field_inits_step (__k + 1) (.call_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) =
      tagOutcome kayo_consume_field_initsOut.ret_check_match_arms_res_loop (KayoProg.run (__kayo_body_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_consume_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_consume_field_inits_step __k) kayo_consume_field_initsOut.ret_check_match_arms_res_loop

theorem check_match_arms_res_loop_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    __kayo_fn_check_match_arms_res_loop_fuel (__k + 1) arms scr_ty moved env base_res var_tys cur_tapes acc_res = KayoProg.run (__kayo_body_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_consume_field_inits_step __k) := by
  unfold __kayo_fn_check_match_arms_res_loop_fuel
  rw [check_match_arms_res_loop_raw_succ]
  cases KayoProg.run (__kayo_body_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_consume_field_inits_step __k) <;> rfl

theorem check_match_arms_res_loop_dispatch (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    runFuel kayo_consume_field_inits_step __k (.call_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) = tagOutcome kayo_consume_field_initsOut.ret_check_match_arms_res_loop (__kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_match_arms_res_loop_raw_succ, check_match_arms_res_loop_succ]

theorem check_match_arms_res_loop_return_tag (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) (__out : kayo_consume_field_initsOut)
    (__h : runFuel kayo_consume_field_inits_step __k (.call_check_match_arms_res_loop arms scr_ty moved env base_res var_tys cur_tapes acc_res) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_check_match_arms_res_loop __v ∧ __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res = .ok __v := by
  rw [check_match_arms_res_loop_dispatch] at __h
  cases __r : __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_match_arms_res_loop_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    KayoProg.eval (__kayo_req_check_match_arms_res_loop (ε := ε) arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_consume_field_inits_step __k) =
      match __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_match_arms_res_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_match_arms_res_loop_dispatch]
  cases __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res <;> rfl

theorem check_match_arms_res_loop_request_run (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (acc_res : (Option (KayoMap String (String × Bool)))) :
    KayoProg.run (__kayo_req_check_match_arms_res_loop (ε := Empty) arms scr_ty moved env base_res var_tys cur_tapes acc_res) (runFuel kayo_consume_field_inits_step __k) = __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res := by
  unfold KayoProg.run
  rw [check_match_arms_res_loop_request_eval]
  cases __kayo_fn_check_match_arms_res_loop_fuel __k arms scr_ty moved env base_res var_tys cur_tapes acc_res <;> rfl


theorem check_match_arms_resources_zero (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_match_arms_resources_fuel 0 arms scr_ty moved env base_res var_tys cur_tapes = .timeout := rfl

theorem check_match_arms_resources_raw_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_consume_field_inits_step (__k + 1) (.call_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) =
      tagOutcome kayo_consume_field_initsOut.ret_check_match_arms_resources (KayoProg.run (__kayo_body_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) kayo_consume_field_initsOut.ret_check_match_arms_resources

theorem check_match_arms_resources_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_match_arms_resources_fuel (__k + 1) arms scr_ty moved env base_res var_tys cur_tapes = KayoProg.run (__kayo_body_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) := by
  unfold __kayo_fn_check_match_arms_resources_fuel
  rw [check_match_arms_resources_raw_succ]
  cases KayoProg.run (__kayo_body_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) <;> rfl

theorem check_match_arms_resources_dispatch (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_consume_field_inits_step __k (.call_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) = tagOutcome kayo_consume_field_initsOut.ret_check_match_arms_resources (__kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_match_arms_resources_raw_succ, check_match_arms_resources_succ]

theorem check_match_arms_resources_return_tag (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_consume_field_initsOut)
    (__h : runFuel kayo_consume_field_inits_step __k (.call_check_match_arms_resources arms scr_ty moved env base_res var_tys cur_tapes) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_check_match_arms_resources __v ∧ __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes = .ok __v := by
  rw [check_match_arms_resources_dispatch] at __h
  cases __r : __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_match_arms_resources_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_check_match_arms_resources (ε := ε) arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) =
      match __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_match_arms_resources KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_match_arms_resources_dispatch]
  cases __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes <;> rfl

theorem check_match_arms_resources_request_run (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (moved : String) (env : CheckEnv) (base_res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_check_match_arms_resources (ε := Empty) arms scr_ty moved env base_res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) = __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes := by
  unfold KayoProg.run
  rw [check_match_arms_resources_request_eval]
  cases __kayo_fn_check_match_arms_resources_fuel __k arms scr_ty moved env base_res var_tys cur_tapes <;> rfl


theorem check_block_resources_zero (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_block_resources_fuel 0 b env res var_tys cur_tapes = .timeout := rfl

theorem check_block_resources_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_consume_field_inits_step (__k + 1) (.call_check_block_resources b env res var_tys cur_tapes) =
      tagOutcome kayo_consume_field_initsOut.ret_check_block_resources (KayoProg.run (__kayo_body_check_block_resources b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_block_resources b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) kayo_consume_field_initsOut.ret_check_block_resources

theorem check_block_resources_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_block_resources_fuel (__k + 1) b env res var_tys cur_tapes = KayoProg.run (__kayo_body_check_block_resources b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) := by
  unfold __kayo_fn_check_block_resources_fuel
  rw [check_block_resources_raw_succ]
  cases KayoProg.run (__kayo_body_check_block_resources b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) <;> rfl

theorem check_block_resources_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_consume_field_inits_step __k (.call_check_block_resources b env res var_tys cur_tapes) = tagOutcome kayo_consume_field_initsOut.ret_check_block_resources (__kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_block_resources_raw_succ, check_block_resources_succ]

theorem check_block_resources_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_consume_field_initsOut)
    (__h : runFuel kayo_consume_field_inits_step __k (.call_check_block_resources b env res var_tys cur_tapes) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_check_block_resources __v ∧ __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes = .ok __v := by
  rw [check_block_resources_dispatch] at __h
  cases __r : __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_block_resources_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_check_block_resources (ε := ε) b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) =
      match __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_block_resources KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_block_resources_dispatch]
  cases __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes <;> rfl

theorem check_block_resources_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_check_block_resources (ε := Empty) b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) = __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes := by
  unfold KayoProg.run
  rw [check_block_resources_request_eval]
  cases __kayo_fn_check_block_resources_fuel __k b env res var_tys cur_tapes <;> rfl


theorem check_block_res_inner_zero (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_block_res_inner_fuel 0 b env res var_tys cur_tapes = .timeout := rfl

theorem check_block_res_inner_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_consume_field_inits_step (__k + 1) (.call_check_block_res_inner b env res var_tys cur_tapes) =
      tagOutcome kayo_consume_field_initsOut.ret_check_block_res_inner (KayoProg.run (__kayo_body_check_block_res_inner b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_block_res_inner b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) kayo_consume_field_initsOut.ret_check_block_res_inner

theorem check_block_res_inner_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_check_block_res_inner_fuel (__k + 1) b env res var_tys cur_tapes = KayoProg.run (__kayo_body_check_block_res_inner b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) := by
  unfold __kayo_fn_check_block_res_inner_fuel
  rw [check_block_res_inner_raw_succ]
  cases KayoProg.run (__kayo_body_check_block_res_inner b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) <;> rfl

theorem check_block_res_inner_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_consume_field_inits_step __k (.call_check_block_res_inner b env res var_tys cur_tapes) = tagOutcome kayo_consume_field_initsOut.ret_check_block_res_inner (__kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_block_res_inner_raw_succ, check_block_res_inner_succ]

theorem check_block_res_inner_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_consume_field_initsOut)
    (__h : runFuel kayo_consume_field_inits_step __k (.call_check_block_res_inner b env res var_tys cur_tapes) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (String × Bool))), __out = .ret_check_block_res_inner __v ∧ __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes = .ok __v := by
  rw [check_block_res_inner_dispatch] at __h
  cases __r : __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_block_res_inner_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_check_block_res_inner (ε := ε) b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) =
      match __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_block_res_inner KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_block_res_inner_dispatch]
  cases __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes <;> rfl

theorem check_block_res_inner_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) (res : (KayoMap String (String × Bool))) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_check_block_res_inner (ε := Empty) b env res var_tys cur_tapes) (runFuel kayo_consume_field_inits_step __k) = __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes := by
  unfold KayoProg.run
  rw [check_block_res_inner_request_eval]
  cases __kayo_fn_check_block_res_inner_fuel __k b env res var_tys cur_tapes <;> rfl


theorem collect_grammar_ctors_zero (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_collect_grammar_ctors_fuel 0 ds acc = .timeout := rfl

theorem collect_grammar_ctors_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_collect_grammar_ctors_step (__k + 1) (.call_collect_grammar_ctors ds acc) =
      tagOutcome kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors (KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors

theorem collect_grammar_ctors_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_collect_grammar_ctors_fuel (__k + 1) ds acc = KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) := by
  unfold __kayo_fn_collect_grammar_ctors_fuel
  rw [collect_grammar_ctors_raw_succ]
  cases KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) <;> rfl

theorem collect_grammar_ctors_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_collect_grammar_ctors_step __k (.call_collect_grammar_ctors ds acc) = tagOutcome kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors (__kayo_fn_collect_grammar_ctors_fuel __k ds acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_grammar_ctors_raw_succ, collect_grammar_ctors_succ]

theorem collect_grammar_ctors_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) (__out : kayo_collect_grammar_ctorsOut)
    (__h : runFuel kayo_collect_grammar_ctors_step __k (.call_collect_grammar_ctors ds acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_collect_grammar_ctors __v ∧ __kayo_fn_collect_grammar_ctors_fuel __k ds acc = .ok __v := by
  rw [collect_grammar_ctors_dispatch] at __h
  cases __r : __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_grammar_ctors_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_collect_grammar_ctors (ε := ε) ds acc) (runFuel kayo_collect_grammar_ctors_step __k) =
      match __kayo_fn_collect_grammar_ctors_fuel __k ds acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_grammar_ctors KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_grammar_ctors_dispatch]
  cases __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rfl

theorem collect_grammar_ctors_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_collect_grammar_ctors (ε := Empty) ds acc) (runFuel kayo_collect_grammar_ctors_step __k) = __kayo_fn_collect_grammar_ctors_fuel __k ds acc := by
  unfold KayoProg.run
  rw [collect_grammar_ctors_request_eval]
  cases __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rfl


theorem check_hier_match_arms_zero (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    __kayo_fn_check_hier_match_arms_fuel 0 arms scr_var scr_sh env vars acc = .timeout := rfl

theorem check_hier_match_arms_raw_succ (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    runFuel kayo_check_hier_match_arms_step (__k + 1) (.call_check_hier_match_arms arms scr_var scr_sh env vars acc) =
      tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_match_arms (KayoProg.run (__kayo_body_check_hier_match_arms arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_match_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_match_arms arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_match_arms_step __k) kayo_check_hier_match_armsOut.ret_check_hier_match_arms

theorem check_hier_match_arms_succ (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    __kayo_fn_check_hier_match_arms_fuel (__k + 1) arms scr_var scr_sh env vars acc = KayoProg.run (__kayo_body_check_hier_match_arms arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_match_arms_step __k) := by
  unfold __kayo_fn_check_hier_match_arms_fuel
  rw [check_hier_match_arms_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_match_arms arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_match_arms_step __k) <;> rfl

theorem check_hier_match_arms_dispatch (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_match_arms arms scr_var scr_sh env vars acc) = tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_match_arms (__kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_match_arms_raw_succ, check_hier_match_arms_succ]

theorem check_hier_match_arms_return_tag (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) (__out : kayo_check_hier_match_armsOut)
    (__h : runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_match_arms arms scr_var scr_sh env vars acc) = .ok __out) :
    ∃ __v : (Except String SubValShape), __out = .ret_check_hier_match_arms __v ∧ __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc = .ok __v := by
  rw [check_hier_match_arms_dispatch] at __h
  cases __r : __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_match_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    KayoProg.eval (__kayo_req_check_hier_match_arms (ε := ε) arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_match_arms_step __k) =
      match __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_match_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_match_arms_dispatch]
  cases __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc <;> rfl

theorem check_hier_match_arms_request_run (__k : Nat) (arms : (List KMatchArm)) (scr_var : (Option String)) (scr_sh : SubValShape) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (acc : SubValShape) :
    KayoProg.run (__kayo_req_check_hier_match_arms (ε := Empty) arms scr_var scr_sh env vars acc) (runFuel kayo_check_hier_match_arms_step __k) = __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc := by
  unfold KayoProg.run
  rw [check_hier_match_arms_request_eval]
  cases __kayo_fn_check_hier_match_arms_fuel __k arms scr_var scr_sh env vars acc <;> rfl


theorem check_hier_field_inits_zero (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_field_inits_fuel 0 fs env vars = .timeout := rfl

theorem check_hier_field_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_match_arms_step (__k + 1) (.call_check_hier_field_inits fs env vars) =
      tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_field_inits (KayoProg.run (__kayo_body_check_hier_field_inits fs env vars) (runFuel kayo_check_hier_match_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_field_inits fs env vars) (runFuel kayo_check_hier_match_arms_step __k) kayo_check_hier_match_armsOut.ret_check_hier_field_inits

theorem check_hier_field_inits_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_field_inits_fuel (__k + 1) fs env vars = KayoProg.run (__kayo_body_check_hier_field_inits fs env vars) (runFuel kayo_check_hier_match_arms_step __k) := by
  unfold __kayo_fn_check_hier_field_inits_fuel
  rw [check_hier_field_inits_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_field_inits fs env vars) (runFuel kayo_check_hier_match_arms_step __k) <;> rfl

theorem check_hier_field_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_field_inits fs env vars) = tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_field_inits (__kayo_fn_check_hier_field_inits_fuel __k fs env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_field_inits_raw_succ, check_hier_field_inits_succ]

theorem check_hier_field_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_match_armsOut)
    (__h : runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_field_inits fs env vars) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_field_inits __v ∧ __kayo_fn_check_hier_field_inits_fuel __k fs env vars = .ok __v := by
  rw [check_hier_field_inits_dispatch] at __h
  cases __r : __kayo_fn_check_hier_field_inits_fuel __k fs env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_field_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_field_inits (ε := ε) fs env vars) (runFuel kayo_check_hier_match_arms_step __k) =
      match __kayo_fn_check_hier_field_inits_fuel __k fs env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_field_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_field_inits_dispatch]
  cases __kayo_fn_check_hier_field_inits_fuel __k fs env vars <;> rfl

theorem check_hier_field_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_field_inits (ε := Empty) fs env vars) (runFuel kayo_check_hier_match_arms_step __k) = __kayo_fn_check_hier_field_inits_fuel __k fs env vars := by
  unfold KayoProg.run
  rw [check_hier_field_inits_request_eval]
  cases __kayo_fn_check_hier_field_inits_fuel __k fs env vars <;> rfl


theorem check_hier_exprs_zero (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_exprs_fuel 0 es env vars = .timeout := rfl

theorem check_hier_exprs_raw_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_match_arms_step (__k + 1) (.call_check_hier_exprs es env vars) =
      tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_exprs (KayoProg.run (__kayo_body_check_hier_exprs es env vars) (runFuel kayo_check_hier_match_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_exprs es env vars) (runFuel kayo_check_hier_match_arms_step __k) kayo_check_hier_match_armsOut.ret_check_hier_exprs

theorem check_hier_exprs_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_exprs_fuel (__k + 1) es env vars = KayoProg.run (__kayo_body_check_hier_exprs es env vars) (runFuel kayo_check_hier_match_arms_step __k) := by
  unfold __kayo_fn_check_hier_exprs_fuel
  rw [check_hier_exprs_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_exprs es env vars) (runFuel kayo_check_hier_match_arms_step __k) <;> rfl

theorem check_hier_exprs_dispatch (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_exprs es env vars) = tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_exprs (__kayo_fn_check_hier_exprs_fuel __k es env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_exprs_raw_succ, check_hier_exprs_succ]

theorem check_hier_exprs_return_tag (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_match_armsOut)
    (__h : runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_exprs es env vars) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_exprs __v ∧ __kayo_fn_check_hier_exprs_fuel __k es env vars = .ok __v := by
  rw [check_hier_exprs_dispatch] at __h
  cases __r : __kayo_fn_check_hier_exprs_fuel __k es env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_exprs_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_exprs (ε := ε) es env vars) (runFuel kayo_check_hier_match_arms_step __k) =
      match __kayo_fn_check_hier_exprs_fuel __k es env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_exprs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_exprs_dispatch]
  cases __kayo_fn_check_hier_exprs_fuel __k es env vars <;> rfl

theorem check_hier_exprs_request_run (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_exprs (ε := Empty) es env vars) (runFuel kayo_check_hier_match_arms_step __k) = __kayo_fn_check_hier_exprs_fuel __k es env vars := by
  unfold KayoProg.run
  rw [check_hier_exprs_request_eval]
  cases __kayo_fn_check_hier_exprs_fuel __k es env vars <;> rfl


theorem check_hier_expr_shapes_zero (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_expr_shapes_fuel 0 es env vars = .timeout := rfl

theorem check_hier_expr_shapes_raw_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_match_arms_step (__k + 1) (.call_check_hier_expr_shapes es env vars) =
      tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_expr_shapes (KayoProg.run (__kayo_body_check_hier_expr_shapes es env vars) (runFuel kayo_check_hier_match_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_expr_shapes es env vars) (runFuel kayo_check_hier_match_arms_step __k) kayo_check_hier_match_armsOut.ret_check_hier_expr_shapes

theorem check_hier_expr_shapes_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_expr_shapes_fuel (__k + 1) es env vars = KayoProg.run (__kayo_body_check_hier_expr_shapes es env vars) (runFuel kayo_check_hier_match_arms_step __k) := by
  unfold __kayo_fn_check_hier_expr_shapes_fuel
  rw [check_hier_expr_shapes_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_expr_shapes es env vars) (runFuel kayo_check_hier_match_arms_step __k) <;> rfl

theorem check_hier_expr_shapes_dispatch (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_expr_shapes es env vars) = tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_expr_shapes (__kayo_fn_check_hier_expr_shapes_fuel __k es env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_expr_shapes_raw_succ, check_hier_expr_shapes_succ]

theorem check_hier_expr_shapes_return_tag (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_match_armsOut)
    (__h : runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_expr_shapes es env vars) = .ok __out) :
    ∃ __v : (Except String (List SubValShape)), __out = .ret_check_hier_expr_shapes __v ∧ __kayo_fn_check_hier_expr_shapes_fuel __k es env vars = .ok __v := by
  rw [check_hier_expr_shapes_dispatch] at __h
  cases __r : __kayo_fn_check_hier_expr_shapes_fuel __k es env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_expr_shapes_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_expr_shapes (ε := ε) es env vars) (runFuel kayo_check_hier_match_arms_step __k) =
      match __kayo_fn_check_hier_expr_shapes_fuel __k es env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_expr_shapes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_expr_shapes_dispatch]
  cases __kayo_fn_check_hier_expr_shapes_fuel __k es env vars <;> rfl

theorem check_hier_expr_shapes_request_run (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_expr_shapes (ε := Empty) es env vars) (runFuel kayo_check_hier_match_arms_step __k) = __kayo_fn_check_hier_expr_shapes_fuel __k es env vars := by
  unfold KayoProg.run
  rw [check_hier_expr_shapes_request_eval]
  cases __kayo_fn_check_hier_expr_shapes_fuel __k es env vars <;> rfl


theorem check_hier_expr_zero (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_expr_fuel 0 e env vars = .timeout := rfl

theorem check_hier_expr_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_match_arms_step (__k + 1) (.call_check_hier_expr e env vars) =
      tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_expr (KayoProg.run (__kayo_body_check_hier_expr e env vars) (runFuel kayo_check_hier_match_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_expr e env vars) (runFuel kayo_check_hier_match_arms_step __k) kayo_check_hier_match_armsOut.ret_check_hier_expr

theorem check_hier_expr_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_expr_fuel (__k + 1) e env vars = KayoProg.run (__kayo_body_check_hier_expr e env vars) (runFuel kayo_check_hier_match_arms_step __k) := by
  unfold __kayo_fn_check_hier_expr_fuel
  rw [check_hier_expr_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_expr e env vars) (runFuel kayo_check_hier_match_arms_step __k) <;> rfl

theorem check_hier_expr_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_expr e env vars) = tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_expr (__kayo_fn_check_hier_expr_fuel __k e env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_expr_raw_succ, check_hier_expr_succ]

theorem check_hier_expr_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_match_armsOut)
    (__h : runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_expr e env vars) = .ok __out) :
    ∃ __v : (Except String SubValShape), __out = .ret_check_hier_expr __v ∧ __kayo_fn_check_hier_expr_fuel __k e env vars = .ok __v := by
  rw [check_hier_expr_dispatch] at __h
  cases __r : __kayo_fn_check_hier_expr_fuel __k e env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_expr (ε := ε) e env vars) (runFuel kayo_check_hier_match_arms_step __k) =
      match __kayo_fn_check_hier_expr_fuel __k e env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_expr_dispatch]
  cases __kayo_fn_check_hier_expr_fuel __k e env vars <;> rfl

theorem check_hier_expr_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_expr (ε := Empty) e env vars) (runFuel kayo_check_hier_match_arms_step __k) = __kayo_fn_check_hier_expr_fuel __k e env vars := by
  unfold KayoProg.run
  rw [check_hier_expr_request_eval]
  cases __kayo_fn_check_hier_expr_fuel __k e env vars <;> rfl


theorem check_hier_block_zero (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_block_fuel 0 b env vars = .timeout := rfl

theorem check_hier_block_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_match_arms_step (__k + 1) (.call_check_hier_block b env vars) =
      tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_block (KayoProg.run (__kayo_body_check_hier_block b env vars) (runFuel kayo_check_hier_match_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_block b env vars) (runFuel kayo_check_hier_match_arms_step __k) kayo_check_hier_match_armsOut.ret_check_hier_block

theorem check_hier_block_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_block_fuel (__k + 1) b env vars = KayoProg.run (__kayo_body_check_hier_block b env vars) (runFuel kayo_check_hier_match_arms_step __k) := by
  unfold __kayo_fn_check_hier_block_fuel
  rw [check_hier_block_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_block b env vars) (runFuel kayo_check_hier_match_arms_step __k) <;> rfl

theorem check_hier_block_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_block b env vars) = tagOutcome kayo_check_hier_match_armsOut.ret_check_hier_block (__kayo_fn_check_hier_block_fuel __k b env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_block_raw_succ, check_hier_block_succ]

theorem check_hier_block_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_match_armsOut)
    (__h : runFuel kayo_check_hier_match_arms_step __k (.call_check_hier_block b env vars) = .ok __out) :
    ∃ __v : (Except String SubValShape), __out = .ret_check_hier_block __v ∧ __kayo_fn_check_hier_block_fuel __k b env vars = .ok __v := by
  rw [check_hier_block_dispatch] at __h
  cases __r : __kayo_fn_check_hier_block_fuel __k b env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_block (ε := ε) b env vars) (runFuel kayo_check_hier_match_arms_step __k) =
      match __kayo_fn_check_hier_block_fuel __k b env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_block_dispatch]
  cases __kayo_fn_check_hier_block_fuel __k b env vars <;> rfl

theorem check_hier_block_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_block (ε := Empty) b env vars) (runFuel kayo_check_hier_match_arms_step __k) = __kayo_fn_check_hier_block_fuel __k b env vars := by
  unfold KayoProg.run
  rw [check_hier_block_request_eval]
  cases __kayo_fn_check_hier_block_fuel __k b env vars <;> rfl


theorem check_hier_state_arms_zero (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_state_arms_fuel 0 arms env vars = .timeout := rfl

theorem check_hier_state_arms_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_state_arms_step (__k + 1) (.call_check_hier_state_arms arms env vars) =
      tagOutcome kayo_check_hier_state_armsOut.ret_check_hier_state_arms (KayoProg.run (__kayo_body_check_hier_state_arms arms env vars) (runFuel kayo_check_hier_state_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_state_arms arms env vars) (runFuel kayo_check_hier_state_arms_step __k) kayo_check_hier_state_armsOut.ret_check_hier_state_arms

theorem check_hier_state_arms_succ (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_state_arms_fuel (__k + 1) arms env vars = KayoProg.run (__kayo_body_check_hier_state_arms arms env vars) (runFuel kayo_check_hier_state_arms_step __k) := by
  unfold __kayo_fn_check_hier_state_arms_fuel
  rw [check_hier_state_arms_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_state_arms arms env vars) (runFuel kayo_check_hier_state_arms_step __k) <;> rfl

theorem check_hier_state_arms_dispatch (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_state_arms_step __k (.call_check_hier_state_arms arms env vars) = tagOutcome kayo_check_hier_state_armsOut.ret_check_hier_state_arms (__kayo_fn_check_hier_state_arms_fuel __k arms env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_state_arms_raw_succ, check_hier_state_arms_succ]

theorem check_hier_state_arms_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_state_armsOut)
    (__h : runFuel kayo_check_hier_state_arms_step __k (.call_check_hier_state_arms arms env vars) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_state_arms __v ∧ __kayo_fn_check_hier_state_arms_fuel __k arms env vars = .ok __v := by
  rw [check_hier_state_arms_dispatch] at __h
  cases __r : __kayo_fn_check_hier_state_arms_fuel __k arms env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_state_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_state_arms (ε := ε) arms env vars) (runFuel kayo_check_hier_state_arms_step __k) =
      match __kayo_fn_check_hier_state_arms_fuel __k arms env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_state_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_state_arms_dispatch]
  cases __kayo_fn_check_hier_state_arms_fuel __k arms env vars <;> rfl

theorem check_hier_state_arms_request_run (__k : Nat) (arms : (List KStateMatchArm)) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_state_arms (ε := Empty) arms env vars) (runFuel kayo_check_hier_state_arms_step __k) = __kayo_fn_check_hier_state_arms_fuel __k arms env vars := by
  unfold KayoProg.run
  rw [check_hier_state_arms_request_eval]
  cases __kayo_fn_check_hier_state_arms_fuel __k arms env vars <;> rfl


theorem check_hier_state_expr_zero (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_state_expr_fuel 0 se env vars = .timeout := rfl

theorem check_hier_state_expr_raw_succ (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_state_arms_step (__k + 1) (.call_check_hier_state_expr se env vars) =
      tagOutcome kayo_check_hier_state_armsOut.ret_check_hier_state_expr (KayoProg.run (__kayo_body_check_hier_state_expr se env vars) (runFuel kayo_check_hier_state_arms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_state_expr se env vars) (runFuel kayo_check_hier_state_arms_step __k) kayo_check_hier_state_armsOut.ret_check_hier_state_expr

theorem check_hier_state_expr_succ (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_check_hier_state_expr_fuel (__k + 1) se env vars = KayoProg.run (__kayo_body_check_hier_state_expr se env vars) (runFuel kayo_check_hier_state_arms_step __k) := by
  unfold __kayo_fn_check_hier_state_expr_fuel
  rw [check_hier_state_expr_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_state_expr se env vars) (runFuel kayo_check_hier_state_arms_step __k) <;> rfl

theorem check_hier_state_expr_dispatch (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_check_hier_state_arms_step __k (.call_check_hier_state_expr se env vars) = tagOutcome kayo_check_hier_state_armsOut.ret_check_hier_state_expr (__kayo_fn_check_hier_state_expr_fuel __k se env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_state_expr_raw_succ, check_hier_state_expr_succ]

theorem check_hier_state_expr_return_tag (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_check_hier_state_armsOut)
    (__h : runFuel kayo_check_hier_state_arms_step __k (.call_check_hier_state_expr se env vars) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_state_expr __v ∧ __kayo_fn_check_hier_state_expr_fuel __k se env vars = .ok __v := by
  rw [check_hier_state_expr_dispatch] at __h
  cases __r : __kayo_fn_check_hier_state_expr_fuel __k se env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_state_expr_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_check_hier_state_expr (ε := ε) se env vars) (runFuel kayo_check_hier_state_arms_step __k) =
      match __kayo_fn_check_hier_state_expr_fuel __k se env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_state_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_state_expr_dispatch]
  cases __kayo_fn_check_hier_state_expr_fuel __k se env vars <;> rfl

theorem check_hier_state_expr_request_run (__k : Nat) (se : KStateExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_check_hier_state_expr (ε := Empty) se env vars) (runFuel kayo_check_hier_state_arms_step __k) = __kayo_fn_check_hier_state_expr_fuel __k se env vars := by
  unfold KayoProg.run
  rw [check_hier_state_expr_request_eval]
  cases __kayo_fn_check_hier_state_expr_fuel __k se env vars <;> rfl


theorem state_match_arms_targets_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_targets_fuel 0 arms = .timeout := rfl

theorem state_match_arms_targets_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_targets_step (__k + 1) (.call_state_match_arms_targets arms) =
      tagOutcome kayo_state_match_arms_targetsOut.ret_state_match_arms_targets (KayoProg.run (__kayo_body_state_match_arms_targets arms) (runFuel kayo_state_match_arms_targets_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_match_arms_targets arms) (runFuel kayo_state_match_arms_targets_step __k) kayo_state_match_arms_targetsOut.ret_state_match_arms_targets

theorem state_match_arms_targets_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_targets_fuel (__k + 1) arms = KayoProg.run (__kayo_body_state_match_arms_targets arms) (runFuel kayo_state_match_arms_targets_step __k) := by
  unfold __kayo_fn_state_match_arms_targets_fuel
  rw [state_match_arms_targets_raw_succ]
  cases KayoProg.run (__kayo_body_state_match_arms_targets arms) (runFuel kayo_state_match_arms_targets_step __k) <;> rfl

theorem state_match_arms_targets_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_targets_step __k (.call_state_match_arms_targets arms) = tagOutcome kayo_state_match_arms_targetsOut.ret_state_match_arms_targets (__kayo_fn_state_match_arms_targets_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_match_arms_targets_raw_succ, state_match_arms_targets_succ]

theorem state_match_arms_targets_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_state_match_arms_targetsOut)
    (__h : runFuel kayo_state_match_arms_targets_step __k (.call_state_match_arms_targets arms) = .ok __out) :
    ∃ __v : (List String), __out = .ret_state_match_arms_targets __v ∧ __kayo_fn_state_match_arms_targets_fuel __k arms = .ok __v := by
  rw [state_match_arms_targets_dispatch] at __h
  cases __r : __kayo_fn_state_match_arms_targets_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_match_arms_targets_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_state_match_arms_targets (ε := ε) arms) (runFuel kayo_state_match_arms_targets_step __k) =
      match __kayo_fn_state_match_arms_targets_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_match_arms_targets KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_match_arms_targets_dispatch]
  cases __kayo_fn_state_match_arms_targets_fuel __k arms <;> rfl

theorem state_match_arms_targets_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_state_match_arms_targets (ε := Empty) arms) (runFuel kayo_state_match_arms_targets_step __k) = __kayo_fn_state_match_arms_targets_fuel __k arms := by
  unfold KayoProg.run
  rw [state_match_arms_targets_request_eval]
  cases __kayo_fn_state_match_arms_targets_fuel __k arms <;> rfl


theorem state_expr_targets_zero (se : KStateExpr) :
    __kayo_fn_state_expr_targets_fuel 0 se = .timeout := rfl

theorem state_expr_targets_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_state_match_arms_targets_step (__k + 1) (.call_state_expr_targets se) =
      tagOutcome kayo_state_match_arms_targetsOut.ret_state_expr_targets (KayoProg.run (__kayo_body_state_expr_targets se) (runFuel kayo_state_match_arms_targets_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_expr_targets se) (runFuel kayo_state_match_arms_targets_step __k) kayo_state_match_arms_targetsOut.ret_state_expr_targets

theorem state_expr_targets_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_state_expr_targets_fuel (__k + 1) se = KayoProg.run (__kayo_body_state_expr_targets se) (runFuel kayo_state_match_arms_targets_step __k) := by
  unfold __kayo_fn_state_expr_targets_fuel
  rw [state_expr_targets_raw_succ]
  cases KayoProg.run (__kayo_body_state_expr_targets se) (runFuel kayo_state_match_arms_targets_step __k) <;> rfl

theorem state_expr_targets_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_state_match_arms_targets_step __k (.call_state_expr_targets se) = tagOutcome kayo_state_match_arms_targetsOut.ret_state_expr_targets (__kayo_fn_state_expr_targets_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_expr_targets_raw_succ, state_expr_targets_succ]

theorem state_expr_targets_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_state_match_arms_targetsOut)
    (__h : runFuel kayo_state_match_arms_targets_step __k (.call_state_expr_targets se) = .ok __out) :
    ∃ __v : (List String), __out = .ret_state_expr_targets __v ∧ __kayo_fn_state_expr_targets_fuel __k se = .ok __v := by
  rw [state_expr_targets_dispatch] at __h
  cases __r : __kayo_fn_state_expr_targets_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_expr_targets_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_state_expr_targets (ε := ε) se) (runFuel kayo_state_match_arms_targets_step __k) =
      match __kayo_fn_state_expr_targets_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_expr_targets KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_expr_targets_dispatch]
  cases __kayo_fn_state_expr_targets_fuel __k se <;> rfl

theorem state_expr_targets_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_state_expr_targets (ε := Empty) se) (runFuel kayo_state_match_arms_targets_step __k) = __kayo_fn_state_expr_targets_fuel __k se := by
  unfold KayoProg.run
  rw [state_expr_targets_request_eval]
  cases __kayo_fn_state_expr_targets_fuel __k se <;> rfl


theorem check_hier_fixpoint_zero (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    __kayo_fn_check_hier_fixpoint_fuel 0 rls tps env ts_by_state iters = .timeout := rfl

theorem check_hier_fixpoint_raw_succ (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    runFuel kayo_check_hier_fixpoint_step (__k + 1) (.call_check_hier_fixpoint rls tps env ts_by_state iters) =
      tagOutcome kayo_check_hier_fixpointOut.ret_check_hier_fixpoint (KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) kayo_check_hier_fixpointOut.ret_check_hier_fixpoint

theorem check_hier_fixpoint_succ (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    __kayo_fn_check_hier_fixpoint_fuel (__k + 1) rls tps env ts_by_state iters = KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) := by
  unfold __kayo_fn_check_hier_fixpoint_fuel
  rw [check_hier_fixpoint_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) <;> rfl

theorem check_hier_fixpoint_dispatch (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    runFuel kayo_check_hier_fixpoint_step __k (.call_check_hier_fixpoint rls tps env ts_by_state iters) = tagOutcome kayo_check_hier_fixpointOut.ret_check_hier_fixpoint (__kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_fixpoint_raw_succ, check_hier_fixpoint_succ]

theorem check_hier_fixpoint_return_tag (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) (__out : kayo_check_hier_fixpointOut)
    (__h : runFuel kayo_check_hier_fixpoint_step __k (.call_check_hier_fixpoint rls tps env ts_by_state iters) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_fixpoint __v ∧ __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters = .ok __v := by
  rw [check_hier_fixpoint_dispatch] at __h
  cases __r : __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_fixpoint_request_eval {ε : Type} (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    KayoProg.eval (__kayo_req_check_hier_fixpoint (ε := ε) rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) =
      match __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_fixpoint KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_fixpoint_dispatch]
  cases __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters <;> rfl

theorem check_hier_fixpoint_request_run (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    KayoProg.run (__kayo_req_check_hier_fixpoint (ε := Empty) rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) = __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters := by
  unfold KayoProg.run
  rw [check_hier_fixpoint_request_eval]
  cases __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters <;> rfl


theorem expand_tapes_zero (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    __kayo_fn_expand_tapes_fuel 0 ts env acc check_pools = .timeout := rfl

theorem expand_tapes_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    runFuel kayo_expand_tapes_step (__k + 1) (.call_expand_tapes ts env acc check_pools) =
      tagOutcome kayo_expand_tapesOut.ret_expand_tapes (KayoProg.run (__kayo_body_expand_tapes ts env acc check_pools) (runFuel kayo_expand_tapes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expand_tapes ts env acc check_pools) (runFuel kayo_expand_tapes_step __k) kayo_expand_tapesOut.ret_expand_tapes

theorem expand_tapes_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    __kayo_fn_expand_tapes_fuel (__k + 1) ts env acc check_pools = KayoProg.run (__kayo_body_expand_tapes ts env acc check_pools) (runFuel kayo_expand_tapes_step __k) := by
  unfold __kayo_fn_expand_tapes_fuel
  rw [expand_tapes_raw_succ]
  cases KayoProg.run (__kayo_body_expand_tapes ts env acc check_pools) (runFuel kayo_expand_tapes_step __k) <;> rfl

theorem expand_tapes_dispatch (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    runFuel kayo_expand_tapes_step __k (.call_expand_tapes ts env acc check_pools) = tagOutcome kayo_expand_tapesOut.ret_expand_tapes (__kayo_fn_expand_tapes_fuel __k ts env acc check_pools) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expand_tapes_raw_succ, expand_tapes_succ]

theorem expand_tapes_return_tag (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (__out : kayo_expand_tapesOut)
    (__h : runFuel kayo_expand_tapes_step __k (.call_expand_tapes ts env acc check_pools) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (Bool × KType))), __out = .ret_expand_tapes __v ∧ __kayo_fn_expand_tapes_fuel __k ts env acc check_pools = .ok __v := by
  rw [expand_tapes_dispatch] at __h
  cases __r : __kayo_fn_expand_tapes_fuel __k ts env acc check_pools <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expand_tapes_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    KayoProg.eval (__kayo_req_expand_tapes (ε := ε) ts env acc check_pools) (runFuel kayo_expand_tapes_step __k) =
      match __kayo_fn_expand_tapes_fuel __k ts env acc check_pools with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expand_tapes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expand_tapes_dispatch]
  cases __kayo_fn_expand_tapes_fuel __k ts env acc check_pools <;> rfl

theorem expand_tapes_request_run (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) :
    KayoProg.run (__kayo_req_expand_tapes (ε := Empty) ts env acc check_pools) (runFuel kayo_expand_tapes_step __k) = __kayo_fn_expand_tapes_fuel __k ts env acc check_pools := by
  unfold KayoProg.run
  rw [expand_tapes_request_eval]
  cases __kayo_fn_expand_tapes_fuel __k ts env acc check_pools <;> rfl


theorem state_match_arms_value_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_value_fuel 0 arms = .timeout := rfl

theorem state_match_arms_value_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_value_step (__k + 1) (.call_state_match_arms_value arms) =
      tagOutcome kayo_state_match_arms_valueOut.ret_state_match_arms_value (KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) kayo_state_match_arms_valueOut.ret_state_match_arms_value

theorem state_match_arms_value_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_value_fuel (__k + 1) arms = KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) := by
  unfold __kayo_fn_state_match_arms_value_fuel
  rw [state_match_arms_value_raw_succ]
  cases KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) <;> rfl

theorem state_match_arms_value_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_value_step __k (.call_state_match_arms_value arms) = tagOutcome kayo_state_match_arms_valueOut.ret_state_match_arms_value (__kayo_fn_state_match_arms_value_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_match_arms_value_raw_succ, state_match_arms_value_succ]

theorem state_match_arms_value_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_state_match_arms_valueOut)
    (__h : runFuel kayo_state_match_arms_value_step __k (.call_state_match_arms_value arms) = .ok __out) :
    ∃ __v : (List KMatchArm), __out = .ret_state_match_arms_value __v ∧ __kayo_fn_state_match_arms_value_fuel __k arms = .ok __v := by
  rw [state_match_arms_value_dispatch] at __h
  cases __r : __kayo_fn_state_match_arms_value_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_match_arms_value_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_state_match_arms_value (ε := ε) arms) (runFuel kayo_state_match_arms_value_step __k) =
      match __kayo_fn_state_match_arms_value_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_match_arms_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_match_arms_value_dispatch]
  cases __kayo_fn_state_match_arms_value_fuel __k arms <;> rfl

theorem state_match_arms_value_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_state_match_arms_value (ε := Empty) arms) (runFuel kayo_state_match_arms_value_step __k) = __kayo_fn_state_match_arms_value_fuel __k arms := by
  unfold KayoProg.run
  rw [state_match_arms_value_request_eval]
  cases __kayo_fn_state_match_arms_value_fuel __k arms <;> rfl


theorem state_value_zero (s : KStateExpr) :
    __kayo_fn_state_value_fuel 0 s = .timeout := rfl

theorem state_value_raw_succ (__k : Nat) (s : KStateExpr) :
    runFuel kayo_state_match_arms_value_step (__k + 1) (.call_state_value s) =
      tagOutcome kayo_state_match_arms_valueOut.ret_state_value (KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) kayo_state_match_arms_valueOut.ret_state_value

theorem state_value_succ (__k : Nat) (s : KStateExpr) :
    __kayo_fn_state_value_fuel (__k + 1) s = KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) := by
  unfold __kayo_fn_state_value_fuel
  rw [state_value_raw_succ]
  cases KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) <;> rfl

theorem state_value_dispatch (__k : Nat) (s : KStateExpr) :
    runFuel kayo_state_match_arms_value_step __k (.call_state_value s) = tagOutcome kayo_state_match_arms_valueOut.ret_state_value (__kayo_fn_state_value_fuel __k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_value_raw_succ, state_value_succ]

theorem state_value_return_tag (__k : Nat) (s : KStateExpr) (__out : kayo_state_match_arms_valueOut)
    (__h : runFuel kayo_state_match_arms_value_step __k (.call_state_value s) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_state_value __v ∧ __kayo_fn_state_value_fuel __k s = .ok __v := by
  rw [state_value_dispatch] at __h
  cases __r : __kayo_fn_state_value_fuel __k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_value_request_eval {ε : Type} (__k : Nat) (s : KStateExpr) :
    KayoProg.eval (__kayo_req_state_value (ε := ε) s) (runFuel kayo_state_match_arms_value_step __k) =
      match __kayo_fn_state_value_fuel __k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_value_dispatch]
  cases __kayo_fn_state_value_fuel __k s <;> rfl

theorem state_value_request_run (__k : Nat) (s : KStateExpr) :
    KayoProg.run (__kayo_req_state_value (ε := Empty) s) (runFuel kayo_state_match_arms_value_step __k) = __kayo_fn_state_value_fuel __k s := by
  unfold KayoProg.run
  rw [state_value_request_eval]
  cases __kayo_fn_state_value_fuel __k s <;> rfl


theorem diff_scope_zero (ds : (List KTapeDiff)) (env : CheckEnv) :
    __kayo_fn_diff_scope_fuel 0 ds env = .timeout := rfl

theorem diff_scope_raw_succ (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    runFuel kayo_diff_scope_step (__k + 1) (.call_diff_scope ds env) =
      tagOutcome kayo_diff_scopeOut.ret_diff_scope (KayoProg.run (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k) kayo_diff_scopeOut.ret_diff_scope

theorem diff_scope_succ (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    __kayo_fn_diff_scope_fuel (__k + 1) ds env = KayoProg.run (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k) := by
  unfold __kayo_fn_diff_scope_fuel
  rw [diff_scope_raw_succ]
  cases KayoProg.run (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k) <;> rfl

theorem diff_scope_dispatch (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    runFuel kayo_diff_scope_step __k (.call_diff_scope ds env) = tagOutcome kayo_diff_scopeOut.ret_diff_scope (__kayo_fn_diff_scope_fuel __k ds env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [diff_scope_raw_succ, diff_scope_succ]

theorem diff_scope_return_tag (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) (__out : kayo_diff_scopeOut)
    (__h : runFuel kayo_diff_scope_step __k (.call_diff_scope ds env) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_diff_scope __v ∧ __kayo_fn_diff_scope_fuel __k ds env = .ok __v := by
  rw [diff_scope_dispatch] at __h
  cases __r : __kayo_fn_diff_scope_fuel __k ds env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem diff_scope_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_diff_scope (ε := ε) ds env) (runFuel kayo_diff_scope_step __k) =
      match __kayo_fn_diff_scope_fuel __k ds env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_diff_scope KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, diff_scope_dispatch]
  cases __kayo_fn_diff_scope_fuel __k ds env <;> rfl

theorem diff_scope_request_run (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_diff_scope (ε := Empty) ds env) (runFuel kayo_diff_scope_step __k) = __kayo_fn_diff_scope_fuel __k ds env := by
  unfold KayoProg.run
  rw [diff_scope_request_eval]
  cases __kayo_fn_diff_scope_fuel __k ds env <;> rfl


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


theorem resolve_field_inits_typed_zero (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_resolve_field_inits_typed_fuel 0 fs ftys env = .timeout := rfl

theorem resolve_field_inits_typed_raw_succ (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_resolve_field_inits_typed_step (__k + 1) (.call_resolve_field_inits_typed fs ftys env) =
      tagOutcome kayo_resolve_field_inits_typedOut.ret_resolve_field_inits_typed (KayoProg.run (__kayo_body_resolve_field_inits_typed fs ftys env) (runFuel kayo_resolve_field_inits_typed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_field_inits_typed fs ftys env) (runFuel kayo_resolve_field_inits_typed_step __k) kayo_resolve_field_inits_typedOut.ret_resolve_field_inits_typed

theorem resolve_field_inits_typed_succ (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_resolve_field_inits_typed_fuel (__k + 1) fs ftys env = KayoProg.run (__kayo_body_resolve_field_inits_typed fs ftys env) (runFuel kayo_resolve_field_inits_typed_step __k) := by
  unfold __kayo_fn_resolve_field_inits_typed_fuel
  rw [resolve_field_inits_typed_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_field_inits_typed fs ftys env) (runFuel kayo_resolve_field_inits_typed_step __k) <;> rfl

theorem resolve_field_inits_typed_dispatch (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_resolve_field_inits_typed_step __k (.call_resolve_field_inits_typed fs ftys env) = tagOutcome kayo_resolve_field_inits_typedOut.ret_resolve_field_inits_typed (__kayo_fn_resolve_field_inits_typed_fuel __k fs ftys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_field_inits_typed_raw_succ, resolve_field_inits_typed_succ]

theorem resolve_field_inits_typed_return_tag (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_resolve_field_inits_typedOut)
    (__h : runFuel kayo_resolve_field_inits_typed_step __k (.call_resolve_field_inits_typed fs ftys env) = .ok __out) :
    ∃ __v : (List KFieldInit), __out = .ret_resolve_field_inits_typed __v ∧ __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys env = .ok __v := by
  rw [resolve_field_inits_typed_dispatch] at __h
  cases __r : __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_field_inits_typed_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_field_inits_typed (ε := ε) fs ftys env) (runFuel kayo_resolve_field_inits_typed_step __k) =
      match __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_field_inits_typed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_field_inits_typed_dispatch]
  cases __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys env <;> rfl

theorem resolve_field_inits_typed_request_run (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_field_inits_typed (ε := Empty) fs ftys env) (runFuel kayo_resolve_field_inits_typed_step __k) = __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys env := by
  unfold KayoProg.run
  rw [resolve_field_inits_typed_request_eval]
  cases __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys env <;> rfl


theorem resolve_args_with_types_zero (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    __kayo_fn_resolve_args_with_types_fuel 0 args tys env = .timeout := rfl

theorem resolve_args_with_types_raw_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    runFuel kayo_resolve_field_inits_typed_step (__k + 1) (.call_resolve_args_with_types args tys env) =
      tagOutcome kayo_resolve_field_inits_typedOut.ret_resolve_args_with_types (KayoProg.run (__kayo_body_resolve_args_with_types args tys env) (runFuel kayo_resolve_field_inits_typed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_args_with_types args tys env) (runFuel kayo_resolve_field_inits_typed_step __k) kayo_resolve_field_inits_typedOut.ret_resolve_args_with_types

theorem resolve_args_with_types_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    __kayo_fn_resolve_args_with_types_fuel (__k + 1) args tys env = KayoProg.run (__kayo_body_resolve_args_with_types args tys env) (runFuel kayo_resolve_field_inits_typed_step __k) := by
  unfold __kayo_fn_resolve_args_with_types_fuel
  rw [resolve_args_with_types_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_args_with_types args tys env) (runFuel kayo_resolve_field_inits_typed_step __k) <;> rfl

theorem resolve_args_with_types_dispatch (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    runFuel kayo_resolve_field_inits_typed_step __k (.call_resolve_args_with_types args tys env) = tagOutcome kayo_resolve_field_inits_typedOut.ret_resolve_args_with_types (__kayo_fn_resolve_args_with_types_fuel __k args tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_args_with_types_raw_succ, resolve_args_with_types_succ]

theorem resolve_args_with_types_return_tag (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (__out : kayo_resolve_field_inits_typedOut)
    (__h : runFuel kayo_resolve_field_inits_typed_step __k (.call_resolve_args_with_types args tys env) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_resolve_args_with_types __v ∧ __kayo_fn_resolve_args_with_types_fuel __k args tys env = .ok __v := by
  rw [resolve_args_with_types_dispatch] at __h
  cases __r : __kayo_fn_resolve_args_with_types_fuel __k args tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_args_with_types_request_eval {ε : Type} (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_args_with_types (ε := ε) args tys env) (runFuel kayo_resolve_field_inits_typed_step __k) =
      match __kayo_fn_resolve_args_with_types_fuel __k args tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_args_with_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_args_with_types_dispatch]
  cases __kayo_fn_resolve_args_with_types_fuel __k args tys env <;> rfl

theorem resolve_args_with_types_request_run (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_args_with_types (ε := Empty) args tys env) (runFuel kayo_resolve_field_inits_typed_step __k) = __kayo_fn_resolve_args_with_types_fuel __k args tys env := by
  unfold KayoProg.run
  rw [resolve_args_with_types_request_eval]
  cases __kayo_fn_resolve_args_with_types_fuel __k args tys env <;> rfl


theorem resolve_expr_typed_zero (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    __kayo_fn_resolve_expr_typed_fuel 0 e expected env = .timeout := rfl

theorem resolve_expr_typed_raw_succ (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    runFuel kayo_resolve_field_inits_typed_step (__k + 1) (.call_resolve_expr_typed e expected env) =
      tagOutcome kayo_resolve_field_inits_typedOut.ret_resolve_expr_typed (KayoProg.run (__kayo_body_resolve_expr_typed e expected env) (runFuel kayo_resolve_field_inits_typed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_expr_typed e expected env) (runFuel kayo_resolve_field_inits_typed_step __k) kayo_resolve_field_inits_typedOut.ret_resolve_expr_typed

theorem resolve_expr_typed_succ (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    __kayo_fn_resolve_expr_typed_fuel (__k + 1) e expected env = KayoProg.run (__kayo_body_resolve_expr_typed e expected env) (runFuel kayo_resolve_field_inits_typed_step __k) := by
  unfold __kayo_fn_resolve_expr_typed_fuel
  rw [resolve_expr_typed_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_expr_typed e expected env) (runFuel kayo_resolve_field_inits_typed_step __k) <;> rfl

theorem resolve_expr_typed_dispatch (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    runFuel kayo_resolve_field_inits_typed_step __k (.call_resolve_expr_typed e expected env) = tagOutcome kayo_resolve_field_inits_typedOut.ret_resolve_expr_typed (__kayo_fn_resolve_expr_typed_fuel __k e expected env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_expr_typed_raw_succ, resolve_expr_typed_succ]

theorem resolve_expr_typed_return_tag (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) (__out : kayo_resolve_field_inits_typedOut)
    (__h : runFuel kayo_resolve_field_inits_typed_step __k (.call_resolve_expr_typed e expected env) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_resolve_expr_typed __v ∧ __kayo_fn_resolve_expr_typed_fuel __k e expected env = .ok __v := by
  rw [resolve_expr_typed_dispatch] at __h
  cases __r : __kayo_fn_resolve_expr_typed_fuel __k e expected env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_expr_typed_request_eval {ε : Type} (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_expr_typed (ε := ε) e expected env) (runFuel kayo_resolve_field_inits_typed_step __k) =
      match __kayo_fn_resolve_expr_typed_fuel __k e expected env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_expr_typed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_expr_typed_dispatch]
  cases __kayo_fn_resolve_expr_typed_fuel __k e expected env <;> rfl

theorem resolve_expr_typed_request_run (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_expr_typed (ε := Empty) e expected env) (runFuel kayo_resolve_field_inits_typed_step __k) = __kayo_fn_resolve_expr_typed_fuel __k e expected env := by
  unfold KayoProg.run
  rw [resolve_expr_typed_request_eval]
  cases __kayo_fn_resolve_expr_typed_fuel __k e expected env <;> rfl


theorem resolve_block_typed_zero (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    __kayo_fn_resolve_block_typed_fuel 0 b expected env = .timeout := rfl

theorem resolve_block_typed_raw_succ (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    runFuel kayo_resolve_field_inits_typed_step (__k + 1) (.call_resolve_block_typed b expected env) =
      tagOutcome kayo_resolve_field_inits_typedOut.ret_resolve_block_typed (KayoProg.run (__kayo_body_resolve_block_typed b expected env) (runFuel kayo_resolve_field_inits_typed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_block_typed b expected env) (runFuel kayo_resolve_field_inits_typed_step __k) kayo_resolve_field_inits_typedOut.ret_resolve_block_typed

theorem resolve_block_typed_succ (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    __kayo_fn_resolve_block_typed_fuel (__k + 1) b expected env = KayoProg.run (__kayo_body_resolve_block_typed b expected env) (runFuel kayo_resolve_field_inits_typed_step __k) := by
  unfold __kayo_fn_resolve_block_typed_fuel
  rw [resolve_block_typed_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_block_typed b expected env) (runFuel kayo_resolve_field_inits_typed_step __k) <;> rfl

theorem resolve_block_typed_dispatch (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    runFuel kayo_resolve_field_inits_typed_step __k (.call_resolve_block_typed b expected env) = tagOutcome kayo_resolve_field_inits_typedOut.ret_resolve_block_typed (__kayo_fn_resolve_block_typed_fuel __k b expected env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_block_typed_raw_succ, resolve_block_typed_succ]

theorem resolve_block_typed_return_tag (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) (__out : kayo_resolve_field_inits_typedOut)
    (__h : runFuel kayo_resolve_field_inits_typed_step __k (.call_resolve_block_typed b expected env) = .ok __out) :
    ∃ __v : KBlock, __out = .ret_resolve_block_typed __v ∧ __kayo_fn_resolve_block_typed_fuel __k b expected env = .ok __v := by
  rw [resolve_block_typed_dispatch] at __h
  cases __r : __kayo_fn_resolve_block_typed_fuel __k b expected env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_block_typed_request_eval {ε : Type} (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_block_typed (ε := ε) b expected env) (runFuel kayo_resolve_field_inits_typed_step __k) =
      match __kayo_fn_resolve_block_typed_fuel __k b expected env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_block_typed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_block_typed_dispatch]
  cases __kayo_fn_resolve_block_typed_fuel __k b expected env <;> rfl

theorem resolve_block_typed_request_run (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_block_typed (ε := Empty) b expected env) (runFuel kayo_resolve_field_inits_typed_step __k) = __kayo_fn_resolve_block_typed_fuel __k b expected env := by
  unfold KayoProg.run
  rw [resolve_block_typed_request_eval]
  cases __kayo_fn_resolve_block_typed_fuel __k b expected env <;> rfl


theorem check_expr_static_Unit (k : Nat) (env : CheckEnv) (w r em : Bool) (hs : KayoSet String) :
    __kayo_fn_check_expr_static_fuel (k + 1) .Unit env w r em hs = .ok (.ok ()) := by
  rw [check_expr_static_succ]
  rfl

theorem check_expr_static_Block (k : Nat) (b : KBlock) (env : CheckEnv)
    (w r em : Bool) (hs : KayoSet String) :
    __kayo_fn_check_expr_static_fuel (k + 1) (.Block b) env w r em hs =
      __kayo_fn_check_block_static_fuel k b env w r em hs := by
  rw [check_expr_static_succ]
  simp only [__kayo_body_check_expr_static, KayoBody.finish, KayoProg.run_finish, check_block_static_request_eval]
  cases __kayo_fn_check_block_static_fuel k b env w r em hs <;> rfl

theorem check_expr_static_Unconstrained (k : Nat) (t : KType) (env : CheckEnv)
    (w r em : Bool) (hs : KayoSet String) :
    __kayo_fn_check_expr_static_fuel (k + 1) (.Unconstrained t) env w r em hs =
      __kayo_fn_visible_types [t] env := by
  rw [check_expr_static_succ]
  simp only [__kayo_body_check_expr_static]
  cases __kayo_fn_visible_types [t] env <;> rfl

theorem normalize_pat_Var (k : Nat) (x : String) :
    __kayo_fn_normalize_pat_fuel (k + 1) (.Var x) = .ok [(.Wild, [x], false)] := by
  rw [normalize_pat_succ]
  rfl

theorem normalize_pat_Or (k : Nat) (l r : KPat) :
    __kayo_fn_normalize_pat_fuel (k + 1) (.Or l r) =
      (do let xs ← __kayo_fn_normalize_pat_fuel k l
          let ys ← __kayo_fn_normalize_pat_fuel k r
          pure (xs ++ ys)) := by
  rw [normalize_pat_succ]
  simp only [__kayo_body_normalize_pat, KayoProg.run_bind, normalize_pat_request_run]
  cases __kayo_fn_normalize_pat_fuel k l <;> cases __kayo_fn_normalize_pat_fuel k r <;> rfl

end KayoSpec
