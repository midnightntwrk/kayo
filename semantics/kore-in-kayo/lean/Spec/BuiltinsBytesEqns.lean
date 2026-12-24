module
public import Spec.BuiltinsBytes
public import Spec.BuiltinsIntEqns
public import Spec.BuiltinsTextEqns
public import Spec.HelpersEqns
public import Spec.PrettyEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bytes2int_zero (b : (List Int)) (e : String) (g : String) :
    __kayo_fn_bytes2int_fuel 0 b e g = .timeout := rfl

theorem bytes2int_raw_succ (__k : Nat) (b : (List Int)) (e : String) (g : String) :
    runFuel kayo_bytes2int_step (__k + 1) (.call_bytes2int b e g) =
      tagOutcome kayo_bytes2intOut.ret_bytes2int (KayoProg.run (__kayo_body_bytes2int b e g) (runFuel kayo_bytes2int_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bytes2int b e g) (runFuel kayo_bytes2int_step __k) kayo_bytes2intOut.ret_bytes2int

theorem bytes2int_succ (__k : Nat) (b : (List Int)) (e : String) (g : String) :
    __kayo_fn_bytes2int_fuel (__k + 1) b e g = KayoProg.run (__kayo_body_bytes2int b e g) (runFuel kayo_bytes2int_step __k) := by
  unfold __kayo_fn_bytes2int_fuel
  rw [bytes2int_raw_succ]
  cases KayoProg.run (__kayo_body_bytes2int b e g) (runFuel kayo_bytes2int_step __k) <;> rfl

theorem bytes2int_dispatch (__k : Nat) (b : (List Int)) (e : String) (g : String) :
    runFuel kayo_bytes2int_step __k (.call_bytes2int b e g) = tagOutcome kayo_bytes2intOut.ret_bytes2int (__kayo_fn_bytes2int_fuel __k b e g) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bytes2int_raw_succ, bytes2int_succ]

theorem bytes2int_return_tag (__k : Nat) (b : (List Int)) (e : String) (g : String) (__out : kayo_bytes2intOut)
    (__h : runFuel kayo_bytes2int_step __k (.call_bytes2int b e g) = .ok __out) :
    ∃ __v : Answer, __out = .ret_bytes2int __v ∧ __kayo_fn_bytes2int_fuel __k b e g = .ok __v := by
  rw [bytes2int_dispatch] at __h
  cases __r : __kayo_fn_bytes2int_fuel __k b e g <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bytes2int_request_eval {ε : Type} (__k : Nat) (b : (List Int)) (e : String) (g : String) :
    KayoProg.eval (__kayo_req_bytes2int (ε := ε) b e g) (runFuel kayo_bytes2int_step __k) =
      match __kayo_fn_bytes2int_fuel __k b e g with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bytes2int KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bytes2int_dispatch]
  cases __kayo_fn_bytes2int_fuel __k b e g <;> rfl

theorem bytes2int_request_run (__k : Nat) (b : (List Int)) (e : String) (g : String) :
    KayoProg.run (__kayo_req_bytes2int (ε := Empty) b e g) (runFuel kayo_bytes2int_step __k) = __kayo_fn_bytes2int_fuel __k b e g := by
  unfold KayoProg.run
  rw [bytes2int_request_eval]
  cases __kayo_fn_bytes2int_fuel __k b e g <;> rfl


theorem le_bytes_zero (i : Int) (n : Int) (acc : (List Int)) :
    __kayo_fn_le_bytes_fuel 0 i n acc = .timeout := rfl

theorem le_bytes_raw_succ (__k : Nat) (i : Int) (n : Int) (acc : (List Int)) :
    runFuel kayo_le_bytes_step (__k + 1) (.call_le_bytes i n acc) =
      tagOutcome kayo_le_bytesOut.ret_le_bytes (KayoProg.run (__kayo_body_le_bytes i n acc) (runFuel kayo_le_bytes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_le_bytes i n acc) (runFuel kayo_le_bytes_step __k) kayo_le_bytesOut.ret_le_bytes

theorem le_bytes_succ (__k : Nat) (i : Int) (n : Int) (acc : (List Int)) :
    __kayo_fn_le_bytes_fuel (__k + 1) i n acc = KayoProg.run (__kayo_body_le_bytes i n acc) (runFuel kayo_le_bytes_step __k) := by
  unfold __kayo_fn_le_bytes_fuel
  rw [le_bytes_raw_succ]
  cases KayoProg.run (__kayo_body_le_bytes i n acc) (runFuel kayo_le_bytes_step __k) <;> rfl

theorem le_bytes_dispatch (__k : Nat) (i : Int) (n : Int) (acc : (List Int)) :
    runFuel kayo_le_bytes_step __k (.call_le_bytes i n acc) = tagOutcome kayo_le_bytesOut.ret_le_bytes (__kayo_fn_le_bytes_fuel __k i n acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [le_bytes_raw_succ, le_bytes_succ]

theorem le_bytes_return_tag (__k : Nat) (i : Int) (n : Int) (acc : (List Int)) (__out : kayo_le_bytesOut)
    (__h : runFuel kayo_le_bytes_step __k (.call_le_bytes i n acc) = .ok __out) :
    ∃ __v : (List Int), __out = .ret_le_bytes __v ∧ __kayo_fn_le_bytes_fuel __k i n acc = .ok __v := by
  rw [le_bytes_dispatch] at __h
  cases __r : __kayo_fn_le_bytes_fuel __k i n acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem le_bytes_request_eval {ε : Type} (__k : Nat) (i : Int) (n : Int) (acc : (List Int)) :
    KayoProg.eval (__kayo_req_le_bytes (ε := ε) i n acc) (runFuel kayo_le_bytes_step __k) =
      match __kayo_fn_le_bytes_fuel __k i n acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_le_bytes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, le_bytes_dispatch]
  cases __kayo_fn_le_bytes_fuel __k i n acc <;> rfl

theorem le_bytes_request_run (__k : Nat) (i : Int) (n : Int) (acc : (List Int)) :
    KayoProg.run (__kayo_req_le_bytes (ε := Empty) i n acc) (runFuel kayo_le_bytes_step __k) = __kayo_fn_le_bytes_fuel __k i n acc := by
  unfold KayoProg.run
  rw [le_bytes_request_eval]
  cases __kayo_fn_le_bytes_fuel __k i n acc <;> rfl


theorem repeat_code_zero (v : Int) (n : Int) (acc : (List Int)) :
    __kayo_fn_repeat_code_fuel 0 v n acc = .timeout := rfl

theorem repeat_code_raw_succ (__k : Nat) (v : Int) (n : Int) (acc : (List Int)) :
    runFuel kayo_repeat_code_step (__k + 1) (.call_repeat_code v n acc) =
      tagOutcome kayo_repeat_codeOut.ret_repeat_code (KayoProg.run (__kayo_body_repeat_code v n acc) (runFuel kayo_repeat_code_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_repeat_code v n acc) (runFuel kayo_repeat_code_step __k) kayo_repeat_codeOut.ret_repeat_code

theorem repeat_code_succ (__k : Nat) (v : Int) (n : Int) (acc : (List Int)) :
    __kayo_fn_repeat_code_fuel (__k + 1) v n acc = KayoProg.run (__kayo_body_repeat_code v n acc) (runFuel kayo_repeat_code_step __k) := by
  unfold __kayo_fn_repeat_code_fuel
  rw [repeat_code_raw_succ]
  cases KayoProg.run (__kayo_body_repeat_code v n acc) (runFuel kayo_repeat_code_step __k) <;> rfl

theorem repeat_code_dispatch (__k : Nat) (v : Int) (n : Int) (acc : (List Int)) :
    runFuel kayo_repeat_code_step __k (.call_repeat_code v n acc) = tagOutcome kayo_repeat_codeOut.ret_repeat_code (__kayo_fn_repeat_code_fuel __k v n acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [repeat_code_raw_succ, repeat_code_succ]

theorem repeat_code_return_tag (__k : Nat) (v : Int) (n : Int) (acc : (List Int)) (__out : kayo_repeat_codeOut)
    (__h : runFuel kayo_repeat_code_step __k (.call_repeat_code v n acc) = .ok __out) :
    ∃ __v : (List Int), __out = .ret_repeat_code __v ∧ __kayo_fn_repeat_code_fuel __k v n acc = .ok __v := by
  rw [repeat_code_dispatch] at __h
  cases __r : __kayo_fn_repeat_code_fuel __k v n acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem repeat_code_request_eval {ε : Type} (__k : Nat) (v : Int) (n : Int) (acc : (List Int)) :
    KayoProg.eval (__kayo_req_repeat_code (ε := ε) v n acc) (runFuel kayo_repeat_code_step __k) =
      match __kayo_fn_repeat_code_fuel __k v n acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_repeat_code KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, repeat_code_dispatch]
  cases __kayo_fn_repeat_code_fuel __k v n acc <;> rfl

theorem repeat_code_request_run (__k : Nat) (v : Int) (n : Int) (acc : (List Int)) :
    KayoProg.run (__kayo_req_repeat_code (ε := Empty) v n acc) (runFuel kayo_repeat_code_step __k) = __kayo_fn_repeat_code_fuel __k v n acc := by
  unfold KayoProg.run
  rw [repeat_code_request_eval]
  cases __kayo_fn_repeat_code_fuel __k v n acc <;> rfl


end KayoSpec
