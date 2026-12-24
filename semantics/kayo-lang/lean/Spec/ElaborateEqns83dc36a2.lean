module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bind_var_m9elaborate_zero (n : String) (t : KType) (s : Elab) :
    __kayo_fn_bind_var_m9elaborate_fuel 0 n t s = .timeout := rfl

theorem bind_var_m9elaborate_raw_succ (__k : Nat) (n : String) (t : KType) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step (__k + 1) (.call_bind_var_m9elaborate n t s) =
      tagOutcome kayo_bind_var_m9elaborateOut.ret_bind_var_m9elaborate (KayoProg.run (__kayo_body_bind_var_m9elaborate n t s) (runFuel kayo_bind_var_m9elaborate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_var_m9elaborate n t s) (runFuel kayo_bind_var_m9elaborate_step __k) kayo_bind_var_m9elaborateOut.ret_bind_var_m9elaborate

theorem bind_var_m9elaborate_succ (__k : Nat) (n : String) (t : KType) (s : Elab) :
    __kayo_fn_bind_var_m9elaborate_fuel (__k + 1) n t s = KayoProg.run (__kayo_body_bind_var_m9elaborate n t s) (runFuel kayo_bind_var_m9elaborate_step __k) := by
  unfold __kayo_fn_bind_var_m9elaborate_fuel
  rw [bind_var_m9elaborate_raw_succ]
  cases KayoProg.run (__kayo_body_bind_var_m9elaborate n t s) (runFuel kayo_bind_var_m9elaborate_step __k) <;> rfl

theorem bind_var_m9elaborate_dispatch (__k : Nat) (n : String) (t : KType) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step __k (.call_bind_var_m9elaborate n t s) = tagOutcome kayo_bind_var_m9elaborateOut.ret_bind_var_m9elaborate (__kayo_fn_bind_var_m9elaborate_fuel __k n t s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_var_m9elaborate_raw_succ, bind_var_m9elaborate_succ]

theorem bind_var_m9elaborate_return_tag (__k : Nat) (n : String) (t : KType) (s : Elab) (__out : kayo_bind_var_m9elaborateOut)
    (__h : runFuel kayo_bind_var_m9elaborate_step __k (.call_bind_var_m9elaborate n t s) = .ok __out) :
    ∃ __v : (Except String (KType × Elab)), __out = .ret_bind_var_m9elaborate __v ∧ __kayo_fn_bind_var_m9elaborate_fuel __k n t s = .ok __v := by
  rw [bind_var_m9elaborate_dispatch] at __h
  cases __r : __kayo_fn_bind_var_m9elaborate_fuel __k n t s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_var_m9elaborate_request_eval {ε : Type} (__k : Nat) (n : String) (t : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_bind_var_m9elaborate (ε := ε) n t s) (runFuel kayo_bind_var_m9elaborate_step __k) =
      match __kayo_fn_bind_var_m9elaborate_fuel __k n t s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_var_m9elaborate KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_var_m9elaborate_dispatch]
  cases __kayo_fn_bind_var_m9elaborate_fuel __k n t s <;> rfl

theorem bind_var_m9elaborate_request_run (__k : Nat) (n : String) (t : KType) (s : Elab) :
    KayoProg.run (__kayo_req_bind_var_m9elaborate (ε := Empty) n t s) (runFuel kayo_bind_var_m9elaborate_step __k) = __kayo_fn_bind_var_m9elaborate_fuel __k n t s := by
  unfold KayoProg.run
  rw [bind_var_m9elaborate_request_eval]
  cases __kayo_fn_bind_var_m9elaborate_fuel __k n t s <;> rfl


theorem share_init_zero (n : String) (m : String) (s : Elab) :
    __kayo_fn_share_init_fuel 0 n m s = .timeout := rfl

theorem share_init_raw_succ (__k : Nat) (n : String) (m : String) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step (__k + 1) (.call_share_init n m s) =
      tagOutcome kayo_bind_var_m9elaborateOut.ret_share_init (KayoProg.run (__kayo_body_share_init n m s) (runFuel kayo_bind_var_m9elaborate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_share_init n m s) (runFuel kayo_bind_var_m9elaborate_step __k) kayo_bind_var_m9elaborateOut.ret_share_init

theorem share_init_succ (__k : Nat) (n : String) (m : String) (s : Elab) :
    __kayo_fn_share_init_fuel (__k + 1) n m s = KayoProg.run (__kayo_body_share_init n m s) (runFuel kayo_bind_var_m9elaborate_step __k) := by
  unfold __kayo_fn_share_init_fuel
  rw [share_init_raw_succ]
  cases KayoProg.run (__kayo_body_share_init n m s) (runFuel kayo_bind_var_m9elaborate_step __k) <;> rfl

theorem share_init_dispatch (__k : Nat) (n : String) (m : String) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step __k (.call_share_init n m s) = tagOutcome kayo_bind_var_m9elaborateOut.ret_share_init (__kayo_fn_share_init_fuel __k n m s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [share_init_raw_succ, share_init_succ]

theorem share_init_return_tag (__k : Nat) (n : String) (m : String) (s : Elab) (__out : kayo_bind_var_m9elaborateOut)
    (__h : runFuel kayo_bind_var_m9elaborate_step __k (.call_share_init n m s) = .ok __out) :
    ∃ __v : (Except String Elab), __out = .ret_share_init __v ∧ __kayo_fn_share_init_fuel __k n m s = .ok __v := by
  rw [share_init_dispatch] at __h
  cases __r : __kayo_fn_share_init_fuel __k n m s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem share_init_request_eval {ε : Type} (__k : Nat) (n : String) (m : String) (s : Elab) :
    KayoProg.eval (__kayo_req_share_init (ε := ε) n m s) (runFuel kayo_bind_var_m9elaborate_step __k) =
      match __kayo_fn_share_init_fuel __k n m s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_share_init KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, share_init_dispatch]
  cases __kayo_fn_share_init_fuel __k n m s <;> rfl

theorem share_init_request_run (__k : Nat) (n : String) (m : String) (s : Elab) :
    KayoProg.run (__kayo_req_share_init (ε := Empty) n m s) (runFuel kayo_bind_var_m9elaborate_step __k) = __kayo_fn_share_init_fuel __k n m s := by
  unfold KayoProg.run
  rw [share_init_request_eval]
  cases __kayo_fn_share_init_fuel __k n m s <;> rfl


theorem unify_zero (a0 : KType) (b0 : KType) (s : Elab) :
    __kayo_fn_unify_fuel 0 a0 b0 s = .timeout := rfl

theorem unify_raw_succ (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step (__k + 1) (.call_unify a0 b0 s) =
      tagOutcome kayo_bind_var_m9elaborateOut.ret_unify (KayoProg.run (__kayo_body_unify a0 b0 s) (runFuel kayo_bind_var_m9elaborate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify a0 b0 s) (runFuel kayo_bind_var_m9elaborate_step __k) kayo_bind_var_m9elaborateOut.ret_unify

theorem unify_succ (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    __kayo_fn_unify_fuel (__k + 1) a0 b0 s = KayoProg.run (__kayo_body_unify a0 b0 s) (runFuel kayo_bind_var_m9elaborate_step __k) := by
  unfold __kayo_fn_unify_fuel
  rw [unify_raw_succ]
  cases KayoProg.run (__kayo_body_unify a0 b0 s) (runFuel kayo_bind_var_m9elaborate_step __k) <;> rfl

theorem unify_dispatch (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step __k (.call_unify a0 b0 s) = tagOutcome kayo_bind_var_m9elaborateOut.ret_unify (__kayo_fn_unify_fuel __k a0 b0 s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_raw_succ, unify_succ]

theorem unify_return_tag (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) (__out : kayo_bind_var_m9elaborateOut)
    (__h : runFuel kayo_bind_var_m9elaborate_step __k (.call_unify a0 b0 s) = .ok __out) :
    ∃ __v : (Except String (KType × Elab)), __out = .ret_unify __v ∧ __kayo_fn_unify_fuel __k a0 b0 s = .ok __v := by
  rw [unify_dispatch] at __h
  cases __r : __kayo_fn_unify_fuel __k a0 b0 s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_request_eval {ε : Type} (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_unify (ε := ε) a0 b0 s) (runFuel kayo_bind_var_m9elaborate_step __k) =
      match __kayo_fn_unify_fuel __k a0 b0 s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_dispatch]
  cases __kayo_fn_unify_fuel __k a0 b0 s <;> rfl

theorem unify_request_run (__k : Nat) (a0 : KType) (b0 : KType) (s : Elab) :
    KayoProg.run (__kayo_req_unify (ε := Empty) a0 b0 s) (runFuel kayo_bind_var_m9elaborate_step __k) = __kayo_fn_unify_fuel __k a0 b0 s := by
  unfold KayoProg.run
  rw [unify_request_eval]
  cases __kayo_fn_unify_fuel __k a0 b0 s <;> rfl


theorem unify_all_zero (ts : (List KType)) (us : (List KType)) (s : Elab) :
    __kayo_fn_unify_all_fuel 0 ts us s = .timeout := rfl

theorem unify_all_raw_succ (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step (__k + 1) (.call_unify_all ts us s) =
      tagOutcome kayo_bind_var_m9elaborateOut.ret_unify_all (KayoProg.run (__kayo_body_unify_all ts us s) (runFuel kayo_bind_var_m9elaborate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_all ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) kayo_bind_var_m9elaborateOut.ret_unify_all

theorem unify_all_succ (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    __kayo_fn_unify_all_fuel (__k + 1) ts us s = KayoProg.run (__kayo_body_unify_all ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) := by
  unfold __kayo_fn_unify_all_fuel
  rw [unify_all_raw_succ]
  cases KayoProg.run (__kayo_body_unify_all ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) <;> rfl

theorem unify_all_dispatch (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step __k (.call_unify_all ts us s) = tagOutcome kayo_bind_var_m9elaborateOut.ret_unify_all (__kayo_fn_unify_all_fuel __k ts us s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_all_raw_succ, unify_all_succ]

theorem unify_all_return_tag (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) (__out : kayo_bind_var_m9elaborateOut)
    (__h : runFuel kayo_bind_var_m9elaborate_step __k (.call_unify_all ts us s) = .ok __out) :
    ∃ __v : (Except String ((List KType) × Elab)), __out = .ret_unify_all __v ∧ __kayo_fn_unify_all_fuel __k ts us s = .ok __v := by
  rw [unify_all_dispatch] at __h
  cases __r : __kayo_fn_unify_all_fuel __k ts us s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_all_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_unify_all (ε := ε) ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) =
      match __kayo_fn_unify_all_fuel __k ts us s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_all_dispatch]
  cases __kayo_fn_unify_all_fuel __k ts us s <;> rfl

theorem unify_all_request_run (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    KayoProg.run (__kayo_req_unify_all (ε := Empty) ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) = __kayo_fn_unify_all_fuel __k ts us s := by
  unfold KayoProg.run
  rw [unify_all_request_eval]
  cases __kayo_fn_unify_all_fuel __k ts us s <;> rfl


theorem unify_args_zero (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    __kayo_fn_unify_args_fuel 0 n ts us s = .timeout := rfl

theorem unify_args_raw_succ (__k : Nat) (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step (__k + 1) (.call_unify_args n ts us s) =
      tagOutcome kayo_bind_var_m9elaborateOut.ret_unify_args (KayoProg.run (__kayo_body_unify_args n ts us s) (runFuel kayo_bind_var_m9elaborate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_args n ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) kayo_bind_var_m9elaborateOut.ret_unify_args

theorem unify_args_succ (__k : Nat) (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    __kayo_fn_unify_args_fuel (__k + 1) n ts us s = KayoProg.run (__kayo_body_unify_args n ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) := by
  unfold __kayo_fn_unify_args_fuel
  rw [unify_args_raw_succ]
  cases KayoProg.run (__kayo_body_unify_args n ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) <;> rfl

theorem unify_args_dispatch (__k : Nat) (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step __k (.call_unify_args n ts us s) = tagOutcome kayo_bind_var_m9elaborateOut.ret_unify_args (__kayo_fn_unify_args_fuel __k n ts us s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_args_raw_succ, unify_args_succ]

theorem unify_args_return_tag (__k : Nat) (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) (__out : kayo_bind_var_m9elaborateOut)
    (__h : runFuel kayo_bind_var_m9elaborate_step __k (.call_unify_args n ts us s) = .ok __out) :
    ∃ __v : (Except String ((List KType) × Elab)), __out = .ret_unify_args __v ∧ __kayo_fn_unify_args_fuel __k n ts us s = .ok __v := by
  rw [unify_args_dispatch] at __h
  cases __r : __kayo_fn_unify_args_fuel __k n ts us s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_args_request_eval {ε : Type} (__k : Nat) (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_unify_args (ε := ε) n ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) =
      match __kayo_fn_unify_args_fuel __k n ts us s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_args_dispatch]
  cases __kayo_fn_unify_args_fuel __k n ts us s <;> rfl

theorem unify_args_request_run (__k : Nat) (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    KayoProg.run (__kayo_req_unify_args (ε := Empty) n ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) = __kayo_fn_unify_args_fuel __k n ts us s := by
  unfold KayoProg.run
  rw [unify_args_request_eval]
  cases __kayo_fn_unify_args_fuel __k n ts us s <;> rfl


theorem unify_formers_zero (a : KType) (b : KType) (s : Elab) :
    __kayo_fn_unify_formers_fuel 0 a b s = .timeout := rfl

theorem unify_formers_raw_succ (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step (__k + 1) (.call_unify_formers a b s) =
      tagOutcome kayo_bind_var_m9elaborateOut.ret_unify_formers (KayoProg.run (__kayo_body_unify_formers a b s) (runFuel kayo_bind_var_m9elaborate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_formers a b s) (runFuel kayo_bind_var_m9elaborate_step __k) kayo_bind_var_m9elaborateOut.ret_unify_formers

theorem unify_formers_succ (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    __kayo_fn_unify_formers_fuel (__k + 1) a b s = KayoProg.run (__kayo_body_unify_formers a b s) (runFuel kayo_bind_var_m9elaborate_step __k) := by
  unfold __kayo_fn_unify_formers_fuel
  rw [unify_formers_raw_succ]
  cases KayoProg.run (__kayo_body_unify_formers a b s) (runFuel kayo_bind_var_m9elaborate_step __k) <;> rfl

theorem unify_formers_dispatch (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step __k (.call_unify_formers a b s) = tagOutcome kayo_bind_var_m9elaborateOut.ret_unify_formers (__kayo_fn_unify_formers_fuel __k a b s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_formers_raw_succ, unify_formers_succ]

theorem unify_formers_return_tag (__k : Nat) (a : KType) (b : KType) (s : Elab) (__out : kayo_bind_var_m9elaborateOut)
    (__h : runFuel kayo_bind_var_m9elaborate_step __k (.call_unify_formers a b s) = .ok __out) :
    ∃ __v : (Except String (KType × Elab)), __out = .ret_unify_formers __v ∧ __kayo_fn_unify_formers_fuel __k a b s = .ok __v := by
  rw [unify_formers_dispatch] at __h
  cases __r : __kayo_fn_unify_formers_fuel __k a b s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_formers_request_eval {ε : Type} (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_unify_formers (ε := ε) a b s) (runFuel kayo_bind_var_m9elaborate_step __k) =
      match __kayo_fn_unify_formers_fuel __k a b s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_formers KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_formers_dispatch]
  cases __kayo_fn_unify_formers_fuel __k a b s <;> rfl

theorem unify_formers_request_run (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    KayoProg.run (__kayo_req_unify_formers (ε := Empty) a b s) (runFuel kayo_bind_var_m9elaborate_step __k) = __kayo_fn_unify_formers_fuel __k a b s := by
  unfold KayoProg.run
  rw [unify_formers_request_eval]
  cases __kayo_fn_unify_formers_fuel __k a b s <;> rfl


theorem unify_machines_zero (a : KType) (b : KType) (s : Elab) :
    __kayo_fn_unify_machines_fuel 0 a b s = .timeout := rfl

theorem unify_machines_raw_succ (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step (__k + 1) (.call_unify_machines a b s) =
      tagOutcome kayo_bind_var_m9elaborateOut.ret_unify_machines (KayoProg.run (__kayo_body_unify_machines a b s) (runFuel kayo_bind_var_m9elaborate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_machines a b s) (runFuel kayo_bind_var_m9elaborate_step __k) kayo_bind_var_m9elaborateOut.ret_unify_machines

theorem unify_machines_succ (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    __kayo_fn_unify_machines_fuel (__k + 1) a b s = KayoProg.run (__kayo_body_unify_machines a b s) (runFuel kayo_bind_var_m9elaborate_step __k) := by
  unfold __kayo_fn_unify_machines_fuel
  rw [unify_machines_raw_succ]
  cases KayoProg.run (__kayo_body_unify_machines a b s) (runFuel kayo_bind_var_m9elaborate_step __k) <;> rfl

theorem unify_machines_dispatch (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step __k (.call_unify_machines a b s) = tagOutcome kayo_bind_var_m9elaborateOut.ret_unify_machines (__kayo_fn_unify_machines_fuel __k a b s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_machines_raw_succ, unify_machines_succ]

theorem unify_machines_return_tag (__k : Nat) (a : KType) (b : KType) (s : Elab) (__out : kayo_bind_var_m9elaborateOut)
    (__h : runFuel kayo_bind_var_m9elaborate_step __k (.call_unify_machines a b s) = .ok __out) :
    ∃ __v : (Except String (KType × Elab)), __out = .ret_unify_machines __v ∧ __kayo_fn_unify_machines_fuel __k a b s = .ok __v := by
  rw [unify_machines_dispatch] at __h
  cases __r : __kayo_fn_unify_machines_fuel __k a b s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_machines_request_eval {ε : Type} (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_unify_machines (ε := ε) a b s) (runFuel kayo_bind_var_m9elaborate_step __k) =
      match __kayo_fn_unify_machines_fuel __k a b s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_machines KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_machines_dispatch]
  cases __kayo_fn_unify_machines_fuel __k a b s <;> rfl

theorem unify_machines_request_run (__k : Nat) (a : KType) (b : KType) (s : Elab) :
    KayoProg.run (__kayo_req_unify_machines (ε := Empty) a b s) (runFuel kayo_bind_var_m9elaborate_step __k) = __kayo_fn_unify_machines_fuel __k a b s := by
  unfold KayoProg.run
  rw [unify_machines_request_eval]
  cases __kayo_fn_unify_machines_fuel __k a b s <;> rfl


theorem unify_same_zero (ts : (List KType)) (us : (List KType)) (s : Elab) :
    __kayo_fn_unify_same_fuel 0 ts us s = .timeout := rfl

theorem unify_same_raw_succ (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step (__k + 1) (.call_unify_same ts us s) =
      tagOutcome kayo_bind_var_m9elaborateOut.ret_unify_same (KayoProg.run (__kayo_body_unify_same ts us s) (runFuel kayo_bind_var_m9elaborate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_same ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) kayo_bind_var_m9elaborateOut.ret_unify_same

theorem unify_same_succ (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    __kayo_fn_unify_same_fuel (__k + 1) ts us s = KayoProg.run (__kayo_body_unify_same ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) := by
  unfold __kayo_fn_unify_same_fuel
  rw [unify_same_raw_succ]
  cases KayoProg.run (__kayo_body_unify_same ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) <;> rfl

theorem unify_same_dispatch (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    runFuel kayo_bind_var_m9elaborate_step __k (.call_unify_same ts us s) = tagOutcome kayo_bind_var_m9elaborateOut.ret_unify_same (__kayo_fn_unify_same_fuel __k ts us s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_same_raw_succ, unify_same_succ]

theorem unify_same_return_tag (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) (__out : kayo_bind_var_m9elaborateOut)
    (__h : runFuel kayo_bind_var_m9elaborate_step __k (.call_unify_same ts us s) = .ok __out) :
    ∃ __v : (Except String ((List KType) × Elab)), __out = .ret_unify_same __v ∧ __kayo_fn_unify_same_fuel __k ts us s = .ok __v := by
  rw [unify_same_dispatch] at __h
  cases __r : __kayo_fn_unify_same_fuel __k ts us s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_same_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_unify_same (ε := ε) ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) =
      match __kayo_fn_unify_same_fuel __k ts us s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_same KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_same_dispatch]
  cases __kayo_fn_unify_same_fuel __k ts us s <;> rfl

theorem unify_same_request_run (__k : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    KayoProg.run (__kayo_req_unify_same (ε := Empty) ts us s) (runFuel kayo_bind_var_m9elaborate_step __k) = __kayo_fn_unify_same_fuel __k ts us s := by
  unfold KayoProg.run
  rw [unify_same_request_eval]
  cases __kayo_fn_unify_same_fuel __k ts us s <;> rfl


end KayoSpec
