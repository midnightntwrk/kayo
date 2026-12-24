module
public import Spec.MintWidth
public import Spec.BuiltinsIntEqns
public import Spec.DomainEqns
public import Spec.HelpersEqns
public import Spec.HookViewsEqns
public import Spec.PrettyEqns
public import Spec.SignatureEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem word_key_zero (s : KoreSort) :
    __kayo_fn_word_key_fuel 0 s = .timeout := rfl

theorem word_key_raw_succ (__k : Nat) (s : KoreSort) :
    runFuel kayo_word_key_step (__k + 1) (.call_word_key s) =
      tagOutcome kayo_word_keyOut.ret_word_key (KayoProg.run (__kayo_body_word_key s) (runFuel kayo_word_key_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_word_key s) (runFuel kayo_word_key_step __k) kayo_word_keyOut.ret_word_key

theorem word_key_succ (__k : Nat) (s : KoreSort) :
    __kayo_fn_word_key_fuel (__k + 1) s = KayoProg.run (__kayo_body_word_key s) (runFuel kayo_word_key_step __k) := by
  unfold __kayo_fn_word_key_fuel
  rw [word_key_raw_succ]
  cases KayoProg.run (__kayo_body_word_key s) (runFuel kayo_word_key_step __k) <;> rfl

theorem word_key_dispatch (__k : Nat) (s : KoreSort) :
    runFuel kayo_word_key_step __k (.call_word_key s) = tagOutcome kayo_word_keyOut.ret_word_key (__kayo_fn_word_key_fuel __k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [word_key_raw_succ, word_key_succ]

theorem word_key_return_tag (__k : Nat) (s : KoreSort) (__out : kayo_word_keyOut)
    (__h : runFuel kayo_word_key_step __k (.call_word_key s) = .ok __out) :
    ∃ __v : String, __out = .ret_word_key __v ∧ __kayo_fn_word_key_fuel __k s = .ok __v := by
  rw [word_key_dispatch] at __h
  cases __r : __kayo_fn_word_key_fuel __k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem word_key_request_eval {ε : Type} (__k : Nat) (s : KoreSort) :
    KayoProg.eval (__kayo_req_word_key (ε := ε) s) (runFuel kayo_word_key_step __k) =
      match __kayo_fn_word_key_fuel __k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_word_key KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, word_key_dispatch]
  cases __kayo_fn_word_key_fuel __k s <;> rfl

theorem word_key_request_run (__k : Nat) (s : KoreSort) :
    KayoProg.run (__kayo_req_word_key (ε := Empty) s) (runFuel kayo_word_key_step __k) = __kayo_fn_word_key_fuel __k s := by
  unfold KayoProg.run
  rw [word_key_request_eval]
  cases __kayo_fn_word_key_fuel __k s <;> rfl


theorem word_markers_zero (s : String) (i : UInt64) («at» : UInt64) (n : Int) (__prev : Option Int) :
    __kayo_worker_word_markers 0 s i «at» n __prev = .timeout := rfl

theorem word_markers_raw_succ (__k : Nat) (s : String) (i : UInt64) («at» : UInt64) (n : Int) (__prev : Option Int) :
    runFuel kayo_word_markers_step (__k + 1) (.call_word_markers s i «at» n __prev) =
      tagOutcome kayo_word_markersOut.ret_word_markers (KayoProg.run (__kayo_body_word_markers s i «at» n __prev) (runFuel kayo_word_markers_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_word_markers s i «at» n __prev) (runFuel kayo_word_markers_step __k) kayo_word_markersOut.ret_word_markers

theorem word_markers_succ (__k : Nat) (s : String) (i : UInt64) («at» : UInt64) (n : Int) (__prev : Option Int) :
    __kayo_worker_word_markers (__k + 1) s i «at» n __prev = KayoProg.run (__kayo_body_word_markers s i «at» n __prev) (runFuel kayo_word_markers_step __k) := by
  unfold __kayo_worker_word_markers
  rw [word_markers_raw_succ]
  cases KayoProg.run (__kayo_body_word_markers s i «at» n __prev) (runFuel kayo_word_markers_step __k) <;> rfl

theorem word_markers_dispatch (__k : Nat) (s : String) (i : UInt64) («at» : UInt64) (n : Int) (__prev : Option Int) :
    runFuel kayo_word_markers_step __k (.call_word_markers s i «at» n __prev) = tagOutcome kayo_word_markersOut.ret_word_markers (__kayo_worker_word_markers __k s i «at» n __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [word_markers_raw_succ, word_markers_succ]

theorem word_markers_return_tag (__k : Nat) (s : String) (i : UInt64) («at» : UInt64) (n : Int) (__prev : Option Int) (__out : kayo_word_markersOut)
    (__h : runFuel kayo_word_markers_step __k (.call_word_markers s i «at» n __prev) = .ok __out) :
    ∃ __v : (UInt64 × Int), __out = .ret_word_markers __v ∧ __kayo_worker_word_markers __k s i «at» n __prev = .ok __v := by
  rw [word_markers_dispatch] at __h
  cases __r : __kayo_worker_word_markers __k s i «at» n __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem word_markers_request_eval {ε : Type} (__k : Nat) (s : String) (i : UInt64) («at» : UInt64) (n : Int) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_word_markers (ε := ε) s i «at» n __prev) (runFuel kayo_word_markers_step __k) =
      match __kayo_worker_word_markers __k s i «at» n __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_word_markers KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, word_markers_dispatch]
  cases __kayo_worker_word_markers __k s i «at» n __prev <;> rfl

theorem word_markers_request_run (__k : Nat) (s : String) (i : UInt64) («at» : UInt64) (n : Int) (__prev : Option Int) :
    KayoProg.run (__kayo_req_word_markers (ε := Empty) s i «at» n __prev) (runFuel kayo_word_markers_step __k) = __kayo_worker_word_markers __k s i «at» n __prev := by
  unfold KayoProg.run
  rw [word_markers_request_eval]
  cases __kayo_worker_word_markers __k s i «at» n __prev <;> rfl


theorem word_dvs_of_zero (p : KorePattern) (acc : (List (KoreSort × String))) :
    __kayo_fn_word_dvs_of_fuel 0 p acc = .timeout := rfl

theorem word_dvs_of_raw_succ (__k : Nat) (p : KorePattern) (acc : (List (KoreSort × String))) :
    runFuel kayo_word_dvs_of_step (__k + 1) (.call_word_dvs_of p acc) =
      tagOutcome kayo_word_dvs_ofOut.ret_word_dvs_of (KayoProg.run (__kayo_body_word_dvs_of p acc) (runFuel kayo_word_dvs_of_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_word_dvs_of p acc) (runFuel kayo_word_dvs_of_step __k) kayo_word_dvs_ofOut.ret_word_dvs_of

theorem word_dvs_of_succ (__k : Nat) (p : KorePattern) (acc : (List (KoreSort × String))) :
    __kayo_fn_word_dvs_of_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_word_dvs_of p acc) (runFuel kayo_word_dvs_of_step __k) := by
  unfold __kayo_fn_word_dvs_of_fuel
  rw [word_dvs_of_raw_succ]
  cases KayoProg.run (__kayo_body_word_dvs_of p acc) (runFuel kayo_word_dvs_of_step __k) <;> rfl

theorem word_dvs_of_dispatch (__k : Nat) (p : KorePattern) (acc : (List (KoreSort × String))) :
    runFuel kayo_word_dvs_of_step __k (.call_word_dvs_of p acc) = tagOutcome kayo_word_dvs_ofOut.ret_word_dvs_of (__kayo_fn_word_dvs_of_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [word_dvs_of_raw_succ, word_dvs_of_succ]

theorem word_dvs_of_return_tag (__k : Nat) (p : KorePattern) (acc : (List (KoreSort × String))) (__out : kayo_word_dvs_ofOut)
    (__h : runFuel kayo_word_dvs_of_step __k (.call_word_dvs_of p acc) = .ok __out) :
    ∃ __v : (List (KoreSort × String)), __out = .ret_word_dvs_of __v ∧ __kayo_fn_word_dvs_of_fuel __k p acc = .ok __v := by
  rw [word_dvs_of_dispatch] at __h
  cases __r : __kayo_fn_word_dvs_of_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem word_dvs_of_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List (KoreSort × String))) :
    KayoProg.eval (__kayo_req_word_dvs_of (ε := ε) p acc) (runFuel kayo_word_dvs_of_step __k) =
      match __kayo_fn_word_dvs_of_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_word_dvs_of KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, word_dvs_of_dispatch]
  cases __kayo_fn_word_dvs_of_fuel __k p acc <;> rfl

theorem word_dvs_of_request_run (__k : Nat) (p : KorePattern) (acc : (List (KoreSort × String))) :
    KayoProg.run (__kayo_req_word_dvs_of (ε := Empty) p acc) (runFuel kayo_word_dvs_of_step __k) = __kayo_fn_word_dvs_of_fuel __k p acc := by
  unfold KayoProg.run
  rw [word_dvs_of_request_eval]
  cases __kayo_fn_word_dvs_of_fuel __k p acc <;> rfl


theorem word_first_ticket_zero (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern)) :
    __kayo_fn_word_first_ticket_fuel 0 ws rs ps = .timeout := rfl

theorem word_first_ticket_raw_succ (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern)) :
    runFuel kayo_word_first_ticket_step (__k + 1) (.call_word_first_ticket ws rs ps) =
      tagOutcome kayo_word_first_ticketOut.ret_word_first_ticket (KayoProg.run (__kayo_body_word_first_ticket ws rs ps) (runFuel kayo_word_first_ticket_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_word_first_ticket ws rs ps) (runFuel kayo_word_first_ticket_step __k) kayo_word_first_ticketOut.ret_word_first_ticket

theorem word_first_ticket_succ (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern)) :
    __kayo_fn_word_first_ticket_fuel (__k + 1) ws rs ps = KayoProg.run (__kayo_body_word_first_ticket ws rs ps) (runFuel kayo_word_first_ticket_step __k) := by
  unfold __kayo_fn_word_first_ticket_fuel
  rw [word_first_ticket_raw_succ]
  cases KayoProg.run (__kayo_body_word_first_ticket ws rs ps) (runFuel kayo_word_first_ticket_step __k) <;> rfl

theorem word_first_ticket_dispatch (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern)) :
    runFuel kayo_word_first_ticket_step __k (.call_word_first_ticket ws rs ps) = tagOutcome kayo_word_first_ticketOut.ret_word_first_ticket (__kayo_fn_word_first_ticket_fuel __k ws rs ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [word_first_ticket_raw_succ, word_first_ticket_succ]

theorem word_first_ticket_return_tag (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern)) (__out : kayo_word_first_ticketOut)
    (__h : runFuel kayo_word_first_ticket_step __k (.call_word_first_ticket ws rs ps) = .ok __out) :
    ∃ __v : (Option String), __out = .ret_word_first_ticket __v ∧ __kayo_fn_word_first_ticket_fuel __k ws rs ps = .ok __v := by
  rw [word_first_ticket_dispatch] at __h
  cases __r : __kayo_fn_word_first_ticket_fuel __k ws rs ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem word_first_ticket_request_eval {ε : Type} (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_word_first_ticket (ε := ε) ws rs ps) (runFuel kayo_word_first_ticket_step __k) =
      match __kayo_fn_word_first_ticket_fuel __k ws rs ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_word_first_ticket KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, word_first_ticket_dispatch]
  cases __kayo_fn_word_first_ticket_fuel __k ws rs ps <;> rfl

theorem word_first_ticket_request_run (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_word_first_ticket (ε := Empty) ws rs ps) (runFuel kayo_word_first_ticket_step __k) = __kayo_fn_word_first_ticket_fuel __k ws rs ps := by
  unfold KayoProg.run
  rw [word_first_ticket_request_eval]
  cases __kayo_fn_word_first_ticket_fuel __k ws rs ps <;> rfl


theorem word_respell_zero (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) :
    __kayo_fn_word_respell_fuel 0 ws rs p = .timeout := rfl

theorem word_respell_raw_succ (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) :
    runFuel kayo_word_respell_step (__k + 1) (.call_word_respell ws rs p) =
      tagOutcome kayo_word_respellOut.ret_word_respell (KayoProg.run (__kayo_body_word_respell ws rs p) (runFuel kayo_word_respell_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_word_respell ws rs p) (runFuel kayo_word_respell_step __k) kayo_word_respellOut.ret_word_respell

theorem word_respell_succ (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) :
    __kayo_fn_word_respell_fuel (__k + 1) ws rs p = KayoProg.run (__kayo_body_word_respell ws rs p) (runFuel kayo_word_respell_step __k) := by
  unfold __kayo_fn_word_respell_fuel
  rw [word_respell_raw_succ]
  cases KayoProg.run (__kayo_body_word_respell ws rs p) (runFuel kayo_word_respell_step __k) <;> rfl

theorem word_respell_dispatch (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) :
    runFuel kayo_word_respell_step __k (.call_word_respell ws rs p) = tagOutcome kayo_word_respellOut.ret_word_respell (__kayo_fn_word_respell_fuel __k ws rs p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [word_respell_raw_succ, word_respell_succ]

theorem word_respell_return_tag (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) (__out : kayo_word_respellOut)
    (__h : runFuel kayo_word_respell_step __k (.call_word_respell ws rs p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_word_respell __v ∧ __kayo_fn_word_respell_fuel __k ws rs p = .ok __v := by
  rw [word_respell_dispatch] at __h
  cases __r : __kayo_fn_word_respell_fuel __k ws rs p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem word_respell_request_eval {ε : Type} (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_word_respell (ε := ε) ws rs p) (runFuel kayo_word_respell_step __k) =
      match __kayo_fn_word_respell_fuel __k ws rs p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_word_respell KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, word_respell_dispatch]
  cases __kayo_fn_word_respell_fuel __k ws rs p <;> rfl

theorem word_respell_request_run (__k : Nat) (ws : Words) (rs : (KayoMap String String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_word_respell (ε := Empty) ws rs p) (runFuel kayo_word_respell_step __k) = __kayo_fn_word_respell_fuel __k ws rs p := by
  unfold KayoProg.run
  rw [word_respell_request_eval]
  cases __kayo_fn_word_respell_fuel __k ws rs p <;> rfl


end KayoSpec
