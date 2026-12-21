module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem format_val_list_zero (xs : (List KVal)) :
    __kayo_fn_format_val_list_fuel 0 xs = .timeout := rfl

theorem format_val_list_raw_succ (__k : Nat) (xs : (List KVal)) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_val_list xs) =
      tagOutcome kayo_format_val_listOut.ret_format_val_list (KayoProg.run (__kayo_body_format_val_list xs) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_val_list xs) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_val_list

theorem format_val_list_succ (__k : Nat) (xs : (List KVal)) :
    __kayo_fn_format_val_list_fuel (__k + 1) xs = KayoProg.run (__kayo_body_format_val_list xs) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_val_list_fuel
  rw [format_val_list_raw_succ]
  cases KayoProg.run (__kayo_body_format_val_list xs) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_val_list_dispatch (__k : Nat) (xs : (List KVal)) :
    runFuel kayo_format_val_list_step __k (.call_format_val_list xs) = tagOutcome kayo_format_val_listOut.ret_format_val_list (__kayo_fn_format_val_list_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_val_list_raw_succ, format_val_list_succ]

theorem format_val_list_return_tag (__k : Nat) (xs : (List KVal)) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_val_list xs) = .ok __out) :
    ∃ __v : String, __out = .ret_format_val_list __v ∧ __kayo_fn_format_val_list_fuel __k xs = .ok __v := by
  rw [format_val_list_dispatch] at __h
  cases __r : __kayo_fn_format_val_list_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_val_list_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) :
    KayoProg.eval (__kayo_req_format_val_list (ε := ε) xs) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_val_list_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_val_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_val_list_dispatch]
  cases __kayo_fn_format_val_list_fuel __k xs <;> rfl

theorem format_val_list_request_run (__k : Nat) (xs : (List KVal)) :
    KayoProg.run (__kayo_req_format_val_list (ε := Empty) xs) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_val_list_fuel __k xs := by
  unfold KayoProg.run
  rw [format_val_list_request_eval]
  cases __kayo_fn_format_val_list_fuel __k xs <;> rfl


theorem format_set_entries_zero (entries : (List (KVal × Bool))) :
    __kayo_fn_format_set_entries_fuel 0 entries = .timeout := rfl

theorem format_set_entries_raw_succ (__k : Nat) (entries : (List (KVal × Bool))) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_set_entries entries) =
      tagOutcome kayo_format_val_listOut.ret_format_set_entries (KayoProg.run (__kayo_body_format_set_entries entries) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_set_entries entries) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_set_entries

theorem format_set_entries_succ (__k : Nat) (entries : (List (KVal × Bool))) :
    __kayo_fn_format_set_entries_fuel (__k + 1) entries = KayoProg.run (__kayo_body_format_set_entries entries) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_set_entries_fuel
  rw [format_set_entries_raw_succ]
  cases KayoProg.run (__kayo_body_format_set_entries entries) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_set_entries_dispatch (__k : Nat) (entries : (List (KVal × Bool))) :
    runFuel kayo_format_val_list_step __k (.call_format_set_entries entries) = tagOutcome kayo_format_val_listOut.ret_format_set_entries (__kayo_fn_format_set_entries_fuel __k entries) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_set_entries_raw_succ, format_set_entries_succ]

theorem format_set_entries_return_tag (__k : Nat) (entries : (List (KVal × Bool))) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_set_entries entries) = .ok __out) :
    ∃ __v : String, __out = .ret_format_set_entries __v ∧ __kayo_fn_format_set_entries_fuel __k entries = .ok __v := by
  rw [format_set_entries_dispatch] at __h
  cases __r : __kayo_fn_format_set_entries_fuel __k entries <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_set_entries_request_eval {ε : Type} (__k : Nat) (entries : (List (KVal × Bool))) :
    KayoProg.eval (__kayo_req_format_set_entries (ε := ε) entries) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_set_entries_fuel __k entries with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_set_entries KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_set_entries_dispatch]
  cases __kayo_fn_format_set_entries_fuel __k entries <;> rfl

theorem format_set_entries_request_run (__k : Nat) (entries : (List (KVal × Bool))) :
    KayoProg.run (__kayo_req_format_set_entries (ε := Empty) entries) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_set_entries_fuel __k entries := by
  unfold KayoProg.run
  rw [format_set_entries_request_eval]
  cases __kayo_fn_format_set_entries_fuel __k entries <;> rfl


theorem format_struct_fields_zero (entries : (List (String × KVal))) :
    __kayo_fn_format_struct_fields_fuel 0 entries = .timeout := rfl

theorem format_struct_fields_raw_succ (__k : Nat) (entries : (List (String × KVal))) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_struct_fields entries) =
      tagOutcome kayo_format_val_listOut.ret_format_struct_fields (KayoProg.run (__kayo_body_format_struct_fields entries) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_struct_fields entries) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_struct_fields

theorem format_struct_fields_succ (__k : Nat) (entries : (List (String × KVal))) :
    __kayo_fn_format_struct_fields_fuel (__k + 1) entries = KayoProg.run (__kayo_body_format_struct_fields entries) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_struct_fields_fuel
  rw [format_struct_fields_raw_succ]
  cases KayoProg.run (__kayo_body_format_struct_fields entries) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_struct_fields_dispatch (__k : Nat) (entries : (List (String × KVal))) :
    runFuel kayo_format_val_list_step __k (.call_format_struct_fields entries) = tagOutcome kayo_format_val_listOut.ret_format_struct_fields (__kayo_fn_format_struct_fields_fuel __k entries) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_struct_fields_raw_succ, format_struct_fields_succ]

theorem format_struct_fields_return_tag (__k : Nat) (entries : (List (String × KVal))) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_struct_fields entries) = .ok __out) :
    ∃ __v : String, __out = .ret_format_struct_fields __v ∧ __kayo_fn_format_struct_fields_fuel __k entries = .ok __v := by
  rw [format_struct_fields_dispatch] at __h
  cases __r : __kayo_fn_format_struct_fields_fuel __k entries <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_struct_fields_request_eval {ε : Type} (__k : Nat) (entries : (List (String × KVal))) :
    KayoProg.eval (__kayo_req_format_struct_fields (ε := ε) entries) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_struct_fields_fuel __k entries with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_struct_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_struct_fields_dispatch]
  cases __kayo_fn_format_struct_fields_fuel __k entries <;> rfl

theorem format_struct_fields_request_run (__k : Nat) (entries : (List (String × KVal))) :
    KayoProg.run (__kayo_req_format_struct_fields (ε := Empty) entries) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_struct_fields_fuel __k entries := by
  unfold KayoProg.run
  rw [format_struct_fields_request_eval]
  cases __kayo_fn_format_struct_fields_fuel __k entries <;> rfl


theorem format_pool_item_zero (v : KVal) :
    __kayo_fn_format_pool_item_fuel 0 v = .timeout := rfl

theorem format_pool_item_raw_succ (__k : Nat) (v : KVal) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_pool_item v) =
      tagOutcome kayo_format_val_listOut.ret_format_pool_item (KayoProg.run (__kayo_body_format_pool_item v) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_pool_item v) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_pool_item

theorem format_pool_item_succ (__k : Nat) (v : KVal) :
    __kayo_fn_format_pool_item_fuel (__k + 1) v = KayoProg.run (__kayo_body_format_pool_item v) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_pool_item_fuel
  rw [format_pool_item_raw_succ]
  cases KayoProg.run (__kayo_body_format_pool_item v) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_pool_item_dispatch (__k : Nat) (v : KVal) :
    runFuel kayo_format_val_list_step __k (.call_format_pool_item v) = tagOutcome kayo_format_val_listOut.ret_format_pool_item (__kayo_fn_format_pool_item_fuel __k v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_pool_item_raw_succ, format_pool_item_succ]

theorem format_pool_item_return_tag (__k : Nat) (v : KVal) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_pool_item v) = .ok __out) :
    ∃ __v : String, __out = .ret_format_pool_item __v ∧ __kayo_fn_format_pool_item_fuel __k v = .ok __v := by
  rw [format_pool_item_dispatch] at __h
  cases __r : __kayo_fn_format_pool_item_fuel __k v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_pool_item_request_eval {ε : Type} (__k : Nat) (v : KVal) :
    KayoProg.eval (__kayo_req_format_pool_item (ε := ε) v) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_pool_item_fuel __k v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_pool_item KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_pool_item_dispatch]
  cases __kayo_fn_format_pool_item_fuel __k v <;> rfl

theorem format_pool_item_request_run (__k : Nat) (v : KVal) :
    KayoProg.run (__kayo_req_format_pool_item (ε := Empty) v) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_pool_item_fuel __k v := by
  unfold KayoProg.run
  rw [format_pool_item_request_eval]
  cases __kayo_fn_format_pool_item_fuel __k v <;> rfl


theorem format_pool_entries_zero (entries : (List (Int × KVal))) :
    __kayo_fn_format_pool_entries_fuel 0 entries = .timeout := rfl

theorem format_pool_entries_raw_succ (__k : Nat) (entries : (List (Int × KVal))) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_pool_entries entries) =
      tagOutcome kayo_format_val_listOut.ret_format_pool_entries (KayoProg.run (__kayo_body_format_pool_entries entries) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_pool_entries entries) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_pool_entries

theorem format_pool_entries_succ (__k : Nat) (entries : (List (Int × KVal))) :
    __kayo_fn_format_pool_entries_fuel (__k + 1) entries = KayoProg.run (__kayo_body_format_pool_entries entries) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_pool_entries_fuel
  rw [format_pool_entries_raw_succ]
  cases KayoProg.run (__kayo_body_format_pool_entries entries) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_pool_entries_dispatch (__k : Nat) (entries : (List (Int × KVal))) :
    runFuel kayo_format_val_list_step __k (.call_format_pool_entries entries) = tagOutcome kayo_format_val_listOut.ret_format_pool_entries (__kayo_fn_format_pool_entries_fuel __k entries) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_pool_entries_raw_succ, format_pool_entries_succ]

theorem format_pool_entries_return_tag (__k : Nat) (entries : (List (Int × KVal))) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_pool_entries entries) = .ok __out) :
    ∃ __v : String, __out = .ret_format_pool_entries __v ∧ __kayo_fn_format_pool_entries_fuel __k entries = .ok __v := by
  rw [format_pool_entries_dispatch] at __h
  cases __r : __kayo_fn_format_pool_entries_fuel __k entries <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_pool_entries_request_eval {ε : Type} (__k : Nat) (entries : (List (Int × KVal))) :
    KayoProg.eval (__kayo_req_format_pool_entries (ε := ε) entries) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_pool_entries_fuel __k entries with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_pool_entries KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_pool_entries_dispatch]
  cases __kayo_fn_format_pool_entries_fuel __k entries <;> rfl

theorem format_pool_entries_request_run (__k : Nat) (entries : (List (Int × KVal))) :
    KayoProg.run (__kayo_req_format_pool_entries (ε := Empty) entries) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_pool_entries_fuel __k entries := by
  unfold KayoProg.run
  rw [format_pool_entries_request_eval]
  cases __kayo_fn_format_pool_entries_fuel __k entries <;> rfl


theorem format_ntuple_zero (xs : (List KVal)) :
    __kayo_fn_format_ntuple_fuel 0 xs = .timeout := rfl

theorem format_ntuple_raw_succ (__k : Nat) (xs : (List KVal)) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_ntuple xs) =
      tagOutcome kayo_format_val_listOut.ret_format_ntuple (KayoProg.run (__kayo_body_format_ntuple xs) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_ntuple xs) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_ntuple

theorem format_ntuple_succ (__k : Nat) (xs : (List KVal)) :
    __kayo_fn_format_ntuple_fuel (__k + 1) xs = KayoProg.run (__kayo_body_format_ntuple xs) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_ntuple_fuel
  rw [format_ntuple_raw_succ]
  cases KayoProg.run (__kayo_body_format_ntuple xs) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_ntuple_dispatch (__k : Nat) (xs : (List KVal)) :
    runFuel kayo_format_val_list_step __k (.call_format_ntuple xs) = tagOutcome kayo_format_val_listOut.ret_format_ntuple (__kayo_fn_format_ntuple_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_ntuple_raw_succ, format_ntuple_succ]

theorem format_ntuple_return_tag (__k : Nat) (xs : (List KVal)) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_ntuple xs) = .ok __out) :
    ∃ __v : String, __out = .ret_format_ntuple __v ∧ __kayo_fn_format_ntuple_fuel __k xs = .ok __v := by
  rw [format_ntuple_dispatch] at __h
  cases __r : __kayo_fn_format_ntuple_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_ntuple_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) :
    KayoProg.eval (__kayo_req_format_ntuple (ε := ε) xs) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_ntuple_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_ntuple KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_ntuple_dispatch]
  cases __kayo_fn_format_ntuple_fuel __k xs <;> rfl

theorem format_ntuple_request_run (__k : Nat) (xs : (List KVal)) :
    KayoProg.run (__kayo_req_format_ntuple (ε := Empty) xs) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_ntuple_fuel __k xs := by
  unfold KayoProg.run
  rw [format_ntuple_request_eval]
  cases __kayo_fn_format_ntuple_fuel __k xs <;> rfl


theorem format_map_entries_zero (entries : (List (KVal × KVal))) :
    __kayo_fn_format_map_entries_fuel 0 entries = .timeout := rfl

theorem format_map_entries_raw_succ (__k : Nat) (entries : (List (KVal × KVal))) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_map_entries entries) =
      tagOutcome kayo_format_val_listOut.ret_format_map_entries (KayoProg.run (__kayo_body_format_map_entries entries) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_map_entries entries) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_map_entries

theorem format_map_entries_succ (__k : Nat) (entries : (List (KVal × KVal))) :
    __kayo_fn_format_map_entries_fuel (__k + 1) entries = KayoProg.run (__kayo_body_format_map_entries entries) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_map_entries_fuel
  rw [format_map_entries_raw_succ]
  cases KayoProg.run (__kayo_body_format_map_entries entries) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_map_entries_dispatch (__k : Nat) (entries : (List (KVal × KVal))) :
    runFuel kayo_format_val_list_step __k (.call_format_map_entries entries) = tagOutcome kayo_format_val_listOut.ret_format_map_entries (__kayo_fn_format_map_entries_fuel __k entries) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_map_entries_raw_succ, format_map_entries_succ]

theorem format_map_entries_return_tag (__k : Nat) (entries : (List (KVal × KVal))) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_map_entries entries) = .ok __out) :
    ∃ __v : String, __out = .ret_format_map_entries __v ∧ __kayo_fn_format_map_entries_fuel __k entries = .ok __v := by
  rw [format_map_entries_dispatch] at __h
  cases __r : __kayo_fn_format_map_entries_fuel __k entries <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_map_entries_request_eval {ε : Type} (__k : Nat) (entries : (List (KVal × KVal))) :
    KayoProg.eval (__kayo_req_format_map_entries (ε := ε) entries) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_map_entries_fuel __k entries with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_map_entries KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_map_entries_dispatch]
  cases __kayo_fn_format_map_entries_fuel __k entries <;> rfl

theorem format_map_entries_request_run (__k : Nat) (entries : (List (KVal × KVal))) :
    KayoProg.run (__kayo_req_format_map_entries (ε := Empty) entries) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_map_entries_fuel __k entries := by
  unfold KayoProg.run
  rw [format_map_entries_request_eval]
  cases __kayo_fn_format_map_entries_fuel __k entries <;> rfl


theorem format_val_zero (v : KVal) :
    __kayo_fn_format_val_fuel 0 v = .timeout := rfl

theorem format_val_raw_succ (__k : Nat) (v : KVal) :
    runFuel kayo_format_val_list_step (__k + 1) (.call_format_val v) =
      tagOutcome kayo_format_val_listOut.ret_format_val (KayoProg.run (__kayo_body_format_val v) (runFuel kayo_format_val_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_format_val v) (runFuel kayo_format_val_list_step __k) kayo_format_val_listOut.ret_format_val

theorem format_val_succ (__k : Nat) (v : KVal) :
    __kayo_fn_format_val_fuel (__k + 1) v = KayoProg.run (__kayo_body_format_val v) (runFuel kayo_format_val_list_step __k) := by
  unfold __kayo_fn_format_val_fuel
  rw [format_val_raw_succ]
  cases KayoProg.run (__kayo_body_format_val v) (runFuel kayo_format_val_list_step __k) <;> rfl

theorem format_val_dispatch (__k : Nat) (v : KVal) :
    runFuel kayo_format_val_list_step __k (.call_format_val v) = tagOutcome kayo_format_val_listOut.ret_format_val (__kayo_fn_format_val_fuel __k v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [format_val_raw_succ, format_val_succ]

theorem format_val_return_tag (__k : Nat) (v : KVal) (__out : kayo_format_val_listOut)
    (__h : runFuel kayo_format_val_list_step __k (.call_format_val v) = .ok __out) :
    ∃ __v : String, __out = .ret_format_val __v ∧ __kayo_fn_format_val_fuel __k v = .ok __v := by
  rw [format_val_dispatch] at __h
  cases __r : __kayo_fn_format_val_fuel __k v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem format_val_request_eval {ε : Type} (__k : Nat) (v : KVal) :
    KayoProg.eval (__kayo_req_format_val (ε := ε) v) (runFuel kayo_format_val_list_step __k) =
      match __kayo_fn_format_val_fuel __k v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_format_val KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, format_val_dispatch]
  cases __kayo_fn_format_val_fuel __k v <;> rfl

theorem format_val_request_run (__k : Nat) (v : KVal) :
    KayoProg.run (__kayo_req_format_val (ε := Empty) v) (runFuel kayo_format_val_list_step __k) = __kayo_fn_format_val_fuel __k v := by
  unfold KayoProg.run
  rw [format_val_request_eval]
  cases __kayo_fn_format_val_fuel __k v <;> rfl


end KayoSpec
