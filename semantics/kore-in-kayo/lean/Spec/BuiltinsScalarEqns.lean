module
public import Spec.BuiltinsScalar
public import Spec.BuiltinsBytesEqns
public import Spec.BuiltinsIntEqns
public import Spec.BuiltinsTextEqns
public import Spec.DomainEqns
public import Spec.FaultsEqns
public import Spec.HelpersEqns
public import Spec.HookViewsEqns
public import Spec.MintWidthEqns
public import Spec.NormalizeEqns
public import Spec.OverloadEqns
public import Spec.PrettyEqns
public import Spec.SignatureEqns
public import Spec.SymbolicEqns
public import Spec.TheoryEqns
public import Spec.ValidateEqns
public import Spec.ValuesEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem sorts_are_zero (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String)) :
    __kayo_fn_sorts_are_fuel 0 sort_hooks ss ws = .timeout := rfl

theorem sorts_are_raw_succ (__k : Nat) (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String)) :
    runFuel kayo_sorts_are_step (__k + 1) (.call_sorts_are sort_hooks ss ws) =
      tagOutcome kayo_sorts_areOut.ret_sorts_are (KayoProg.run (__kayo_body_sorts_are sort_hooks ss ws) (runFuel kayo_sorts_are_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sorts_are sort_hooks ss ws) (runFuel kayo_sorts_are_step __k) kayo_sorts_areOut.ret_sorts_are

theorem sorts_are_succ (__k : Nat) (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String)) :
    __kayo_fn_sorts_are_fuel (__k + 1) sort_hooks ss ws = KayoProg.run (__kayo_body_sorts_are sort_hooks ss ws) (runFuel kayo_sorts_are_step __k) := by
  unfold __kayo_fn_sorts_are_fuel
  rw [sorts_are_raw_succ]
  cases KayoProg.run (__kayo_body_sorts_are sort_hooks ss ws) (runFuel kayo_sorts_are_step __k) <;> rfl

theorem sorts_are_dispatch (__k : Nat) (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String)) :
    runFuel kayo_sorts_are_step __k (.call_sorts_are sort_hooks ss ws) = tagOutcome kayo_sorts_areOut.ret_sorts_are (__kayo_fn_sorts_are_fuel __k sort_hooks ss ws) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sorts_are_raw_succ, sorts_are_succ]

theorem sorts_are_return_tag (__k : Nat) (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String)) (__out : kayo_sorts_areOut)
    (__h : runFuel kayo_sorts_are_step __k (.call_sorts_are sort_hooks ss ws) = .ok __out) :
    ∃ __v : Bool, __out = .ret_sorts_are __v ∧ __kayo_fn_sorts_are_fuel __k sort_hooks ss ws = .ok __v := by
  rw [sorts_are_dispatch] at __h
  cases __r : __kayo_fn_sorts_are_fuel __k sort_hooks ss ws <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sorts_are_request_eval {ε : Type} (__k : Nat) (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String)) :
    KayoProg.eval (__kayo_req_sorts_are (ε := ε) sort_hooks ss ws) (runFuel kayo_sorts_are_step __k) =
      match __kayo_fn_sorts_are_fuel __k sort_hooks ss ws with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sorts_are KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sorts_are_dispatch]
  cases __kayo_fn_sorts_are_fuel __k sort_hooks ss ws <;> rfl

theorem sorts_are_request_run (__k : Nat) (sort_hooks : (KayoMap String String)) (ss : (List KoreSort)) (ws : (List String)) :
    KayoProg.run (__kayo_req_sorts_are (ε := Empty) sort_hooks ss ws) (runFuel kayo_sorts_are_step __k) = __kayo_fn_sorts_are_fuel __k sort_hooks ss ws := by
  unfold KayoProg.run
  rw [sorts_are_request_eval]
  cases __kayo_fn_sorts_are_fuel __k sort_hooks ss ws <;> rfl


theorem enum_sorts_named_zero (ws : (List String)) (args : (List KoreSort)) :
    __kayo_fn_enum_sorts_named_fuel 0 ws args = .timeout := rfl

theorem enum_sorts_named_raw_succ (__k : Nat) (ws : (List String)) (args : (List KoreSort)) :
    runFuel kayo_enum_sorts_named_step (__k + 1) (.call_enum_sorts_named ws args) =
      tagOutcome kayo_enum_sorts_namedOut.ret_enum_sorts_named (KayoProg.run (__kayo_body_enum_sorts_named ws args) (runFuel kayo_enum_sorts_named_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_enum_sorts_named ws args) (runFuel kayo_enum_sorts_named_step __k) kayo_enum_sorts_namedOut.ret_enum_sorts_named

theorem enum_sorts_named_succ (__k : Nat) (ws : (List String)) (args : (List KoreSort)) :
    __kayo_fn_enum_sorts_named_fuel (__k + 1) ws args = KayoProg.run (__kayo_body_enum_sorts_named ws args) (runFuel kayo_enum_sorts_named_step __k) := by
  unfold __kayo_fn_enum_sorts_named_fuel
  rw [enum_sorts_named_raw_succ]
  cases KayoProg.run (__kayo_body_enum_sorts_named ws args) (runFuel kayo_enum_sorts_named_step __k) <;> rfl

theorem enum_sorts_named_dispatch (__k : Nat) (ws : (List String)) (args : (List KoreSort)) :
    runFuel kayo_enum_sorts_named_step __k (.call_enum_sorts_named ws args) = tagOutcome kayo_enum_sorts_namedOut.ret_enum_sorts_named (__kayo_fn_enum_sorts_named_fuel __k ws args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [enum_sorts_named_raw_succ, enum_sorts_named_succ]

theorem enum_sorts_named_return_tag (__k : Nat) (ws : (List String)) (args : (List KoreSort)) (__out : kayo_enum_sorts_namedOut)
    (__h : runFuel kayo_enum_sorts_named_step __k (.call_enum_sorts_named ws args) = .ok __out) :
    ∃ __v : Bool, __out = .ret_enum_sorts_named __v ∧ __kayo_fn_enum_sorts_named_fuel __k ws args = .ok __v := by
  rw [enum_sorts_named_dispatch] at __h
  cases __r : __kayo_fn_enum_sorts_named_fuel __k ws args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem enum_sorts_named_request_eval {ε : Type} (__k : Nat) (ws : (List String)) (args : (List KoreSort)) :
    KayoProg.eval (__kayo_req_enum_sorts_named (ε := ε) ws args) (runFuel kayo_enum_sorts_named_step __k) =
      match __kayo_fn_enum_sorts_named_fuel __k ws args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_enum_sorts_named KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, enum_sorts_named_dispatch]
  cases __kayo_fn_enum_sorts_named_fuel __k ws args <;> rfl

theorem enum_sorts_named_request_run (__k : Nat) (ws : (List String)) (args : (List KoreSort)) :
    KayoProg.run (__kayo_req_enum_sorts_named (ε := Empty) ws args) (runFuel kayo_enum_sorts_named_step __k) = __kayo_fn_enum_sorts_named_fuel __k ws args := by
  unfold KayoProg.run
  rw [enum_sorts_named_request_eval]
  cases __kayo_fn_enum_sorts_named_fuel __k ws args <;> rfl


theorem read_typed_zero (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    __kayo_fn_read_typed_fuel 0 funcs hooks sort_hooks ws ps = .timeout := rfl

theorem read_typed_raw_succ (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    runFuel kayo_read_typed_step (__k + 1) (.call_read_typed funcs hooks sort_hooks ws ps) =
      tagOutcome kayo_read_typedOut.ret_read_typed (KayoProg.run (__kayo_body_read_typed funcs hooks sort_hooks ws ps) (runFuel kayo_read_typed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_read_typed funcs hooks sort_hooks ws ps) (runFuel kayo_read_typed_step __k) kayo_read_typedOut.ret_read_typed

theorem read_typed_succ (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    __kayo_fn_read_typed_fuel (__k + 1) funcs hooks sort_hooks ws ps = KayoProg.run (__kayo_body_read_typed funcs hooks sort_hooks ws ps) (runFuel kayo_read_typed_step __k) := by
  unfold __kayo_fn_read_typed_fuel
  rw [read_typed_raw_succ]
  cases KayoProg.run (__kayo_body_read_typed funcs hooks sort_hooks ws ps) (runFuel kayo_read_typed_step __k) <;> rfl

theorem read_typed_dispatch (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    runFuel kayo_read_typed_step __k (.call_read_typed funcs hooks sort_hooks ws ps) = tagOutcome kayo_read_typedOut.ret_read_typed (__kayo_fn_read_typed_fuel __k funcs hooks sort_hooks ws ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [read_typed_raw_succ, read_typed_succ]

theorem read_typed_return_tag (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) (__out : kayo_read_typedOut)
    (__h : runFuel kayo_read_typed_step __k (.call_read_typed funcs hooks sort_hooks ws ps) = .ok __out) :
    ∃ __v : (List Arg), __out = .ret_read_typed __v ∧ __kayo_fn_read_typed_fuel __k funcs hooks sort_hooks ws ps = .ok __v := by
  rw [read_typed_dispatch] at __h
  cases __r : __kayo_fn_read_typed_fuel __k funcs hooks sort_hooks ws ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem read_typed_request_eval {ε : Type} (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_read_typed (ε := ε) funcs hooks sort_hooks ws ps) (runFuel kayo_read_typed_step __k) =
      match __kayo_fn_read_typed_fuel __k funcs hooks sort_hooks ws ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_read_typed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, read_typed_dispatch]
  cases __kayo_fn_read_typed_fuel __k funcs hooks sort_hooks ws ps <;> rfl

theorem read_typed_request_run (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (sort_hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_read_typed (ε := Empty) funcs hooks sort_hooks ws ps) (runFuel kayo_read_typed_step __k) = __kayo_fn_read_typed_fuel __k funcs hooks sort_hooks ws ps := by
  unfold KayoProg.run
  rw [read_typed_request_eval]
  cases __kayo_fn_read_typed_fuel __k funcs hooks sort_hooks ws ps <;> rfl


theorem settle_zero (readings : (KayoMap String String)) (a : Answer) :
    __kayo_fn_settle_fuel 0 readings a = .timeout := rfl

theorem settle_raw_succ (__k : Nat) (readings : (KayoMap String String)) (a : Answer) :
    runFuel kayo_settle_step (__k + 1) (.call_settle readings a) =
      tagOutcome kayo_settleOut.ret_settle (KayoProg.run (__kayo_body_settle readings a) (runFuel kayo_settle_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle readings a) (runFuel kayo_settle_step __k) kayo_settleOut.ret_settle

theorem settle_succ (__k : Nat) (readings : (KayoMap String String)) (a : Answer) :
    __kayo_fn_settle_fuel (__k + 1) readings a = KayoProg.run (__kayo_body_settle readings a) (runFuel kayo_settle_step __k) := by
  unfold __kayo_fn_settle_fuel
  rw [settle_raw_succ]
  cases KayoProg.run (__kayo_body_settle readings a) (runFuel kayo_settle_step __k) <;> rfl

theorem settle_dispatch (__k : Nat) (readings : (KayoMap String String)) (a : Answer) :
    runFuel kayo_settle_step __k (.call_settle readings a) = tagOutcome kayo_settleOut.ret_settle (__kayo_fn_settle_fuel __k readings a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_raw_succ, settle_succ]

theorem settle_return_tag (__k : Nat) (readings : (KayoMap String String)) (a : Answer) (__out : kayo_settleOut)
    (__h : runFuel kayo_settle_step __k (.call_settle readings a) = .ok __out) :
    ∃ __v : Answer, __out = .ret_settle __v ∧ __kayo_fn_settle_fuel __k readings a = .ok __v := by
  rw [settle_dispatch] at __h
  cases __r : __kayo_fn_settle_fuel __k readings a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_request_eval {ε : Type} (__k : Nat) (readings : (KayoMap String String)) (a : Answer) :
    KayoProg.eval (__kayo_req_settle (ε := ε) readings a) (runFuel kayo_settle_step __k) =
      match __kayo_fn_settle_fuel __k readings a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_dispatch]
  cases __kayo_fn_settle_fuel __k readings a <;> rfl

theorem settle_request_run (__k : Nat) (readings : (KayoMap String String)) (a : Answer) :
    KayoProg.run (__kayo_req_settle (ε := Empty) readings a) (runFuel kayo_settle_step __k) = __kayo_fn_settle_fuel __k readings a := by
  unfold KayoProg.run
  rw [settle_request_eval]
  cases __kayo_fn_settle_fuel __k readings a <;> rfl


theorem silent_enum_zero (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    __kayo_fn_silent_enum_fuel 0 funcs hooks ws ps = .timeout := rfl

theorem silent_enum_raw_succ (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    runFuel kayo_silent_enum_step (__k + 1) (.call_silent_enum funcs hooks ws ps) =
      tagOutcome kayo_silent_enumOut.ret_silent_enum (KayoProg.run (__kayo_body_silent_enum funcs hooks ws ps) (runFuel kayo_silent_enum_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_silent_enum funcs hooks ws ps) (runFuel kayo_silent_enum_step __k) kayo_silent_enumOut.ret_silent_enum

theorem silent_enum_succ (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    __kayo_fn_silent_enum_fuel (__k + 1) funcs hooks ws ps = KayoProg.run (__kayo_body_silent_enum funcs hooks ws ps) (runFuel kayo_silent_enum_step __k) := by
  unfold __kayo_fn_silent_enum_fuel
  rw [silent_enum_raw_succ]
  cases KayoProg.run (__kayo_body_silent_enum funcs hooks ws ps) (runFuel kayo_silent_enum_step __k) <;> rfl

theorem silent_enum_dispatch (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    runFuel kayo_silent_enum_step __k (.call_silent_enum funcs hooks ws ps) = tagOutcome kayo_silent_enumOut.ret_silent_enum (__kayo_fn_silent_enum_fuel __k funcs hooks ws ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [silent_enum_raw_succ, silent_enum_succ]

theorem silent_enum_return_tag (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) (__out : kayo_silent_enumOut)
    (__h : runFuel kayo_silent_enum_step __k (.call_silent_enum funcs hooks ws ps) = .ok __out) :
    ∃ __v : Bool, __out = .ret_silent_enum __v ∧ __kayo_fn_silent_enum_fuel __k funcs hooks ws ps = .ok __v := by
  rw [silent_enum_dispatch] at __h
  cases __r : __kayo_fn_silent_enum_fuel __k funcs hooks ws ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem silent_enum_request_eval {ε : Type} (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_silent_enum (ε := ε) funcs hooks ws ps) (runFuel kayo_silent_enum_step __k) =
      match __kayo_fn_silent_enum_fuel __k funcs hooks ws ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_silent_enum KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, silent_enum_dispatch]
  cases __kayo_fn_silent_enum_fuel __k funcs hooks ws ps <;> rfl

theorem silent_enum_request_run (__k : Nat) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ws : (List String)) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_silent_enum (ε := Empty) funcs hooks ws ps) (runFuel kayo_silent_enum_step __k) = __kayo_fn_silent_enum_fuel __k funcs hooks ws ps := by
  unfold KayoProg.run
  rw [silent_enum_request_eval]
  cases __kayo_fn_silent_enum_fuel __k funcs hooks ws ps <;> rfl


end KayoSpec
