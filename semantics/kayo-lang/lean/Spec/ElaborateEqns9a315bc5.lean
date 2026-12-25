module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem stable_entries_zero (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) :
    __kayo_fn_stable_entries_fuel 0 env m rds cur = .timeout := rfl

theorem stable_entries_raw_succ (__k : Nat) (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) :
    runFuel kayo_stable_entries_step (__k + 1) (.call_stable_entries env m rds cur) =
      tagOutcome kayo_stable_entriesOut.ret_stable_entries (KayoProg.run (__kayo_body_stable_entries env m rds cur) (runFuel kayo_stable_entries_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_stable_entries env m rds cur) (runFuel kayo_stable_entries_step __k) kayo_stable_entriesOut.ret_stable_entries

theorem stable_entries_succ (__k : Nat) (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) :
    __kayo_fn_stable_entries_fuel (__k + 1) env m rds cur = KayoProg.run (__kayo_body_stable_entries env m rds cur) (runFuel kayo_stable_entries_step __k) := by
  unfold __kayo_fn_stable_entries_fuel
  rw [stable_entries_raw_succ]
  cases KayoProg.run (__kayo_body_stable_entries env m rds cur) (runFuel kayo_stable_entries_step __k) <;> rfl

theorem stable_entries_dispatch (__k : Nat) (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) :
    runFuel kayo_stable_entries_step __k (.call_stable_entries env m rds cur) = tagOutcome kayo_stable_entriesOut.ret_stable_entries (__kayo_fn_stable_entries_fuel __k env m rds cur) := by
  cases __k with
  | zero => rfl
  | succ k => rw [stable_entries_raw_succ, stable_entries_succ]

theorem stable_entries_return_tag (__k : Nat) (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) (__out : kayo_stable_entriesOut)
    (__h : runFuel kayo_stable_entries_step __k (.call_stable_entries env m rds cur) = .ok __out) :
    ∃ __v : (KayoMap String (KayoMap String KType)), __out = .ret_stable_entries __v ∧ __kayo_fn_stable_entries_fuel __k env m rds cur = .ok __v := by
  rw [stable_entries_dispatch] at __h
  cases __r : __kayo_fn_stable_entries_fuel __k env m rds cur <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem stable_entries_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) :
    KayoProg.eval (__kayo_req_stable_entries (ε := ε) env m rds cur) (runFuel kayo_stable_entries_step __k) =
      match __kayo_fn_stable_entries_fuel __k env m rds cur with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_stable_entries KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, stable_entries_dispatch]
  cases __kayo_fn_stable_entries_fuel __k env m rds cur <;> rfl

theorem stable_entries_request_run (__k : Nat) (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) :
    KayoProg.run (__kayo_req_stable_entries (ε := Empty) env m rds cur) (runFuel kayo_stable_entries_step __k) = __kayo_fn_stable_entries_fuel __k env m rds cur := by
  unfold KayoProg.run
  rw [stable_entries_request_eval]
  cases __kayo_fn_stable_entries_fuel __k env m rds cur <;> rfl


theorem widened_zero (t : KType) :
    __kayo_fn_widened_fuel 0 t = .timeout := rfl

theorem widened_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_widened_step (__k + 1) (.call_widened t) =
      tagOutcome kayo_widenedOut.ret_widened (KayoProg.run (__kayo_body_widened t) (runFuel kayo_widened_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_widened t) (runFuel kayo_widened_step __k) kayo_widenedOut.ret_widened

theorem widened_succ (__k : Nat) (t : KType) :
    __kayo_fn_widened_fuel (__k + 1) t = KayoProg.run (__kayo_body_widened t) (runFuel kayo_widened_step __k) := by
  unfold __kayo_fn_widened_fuel
  rw [widened_raw_succ]
  cases KayoProg.run (__kayo_body_widened t) (runFuel kayo_widened_step __k) <;> rfl

theorem widened_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_widened_step __k (.call_widened t) = tagOutcome kayo_widenedOut.ret_widened (__kayo_fn_widened_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [widened_raw_succ, widened_succ]

theorem widened_return_tag (__k : Nat) (t : KType) (__out : kayo_widenedOut)
    (__h : runFuel kayo_widened_step __k (.call_widened t) = .ok __out) :
    ∃ __v : KType, __out = .ret_widened __v ∧ __kayo_fn_widened_fuel __k t = .ok __v := by
  rw [widened_dispatch] at __h
  cases __r : __kayo_fn_widened_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem widened_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_widened (ε := ε) t) (runFuel kayo_widened_step __k) =
      match __kayo_fn_widened_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_widened KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, widened_dispatch]
  cases __kayo_fn_widened_fuel __k t <;> rfl

theorem widened_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_widened (ε := Empty) t) (runFuel kayo_widened_step __k) = __kayo_fn_widened_fuel __k t := by
  unfold KayoProg.run
  rw [widened_request_eval]
  cases __kayo_fn_widened_fuel __k t <;> rfl


theorem plain_type_zero (t : KType) :
    __kayo_fn_plain_type_fuel 0 t = .timeout := rfl

theorem plain_type_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_plain_type_step (__k + 1) (.call_plain_type t) =
      tagOutcome kayo_plain_typeOut.ret_plain_type (KayoProg.run (__kayo_body_plain_type t) (runFuel kayo_plain_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_plain_type t) (runFuel kayo_plain_type_step __k) kayo_plain_typeOut.ret_plain_type

theorem plain_type_succ (__k : Nat) (t : KType) :
    __kayo_fn_plain_type_fuel (__k + 1) t = KayoProg.run (__kayo_body_plain_type t) (runFuel kayo_plain_type_step __k) := by
  unfold __kayo_fn_plain_type_fuel
  rw [plain_type_raw_succ]
  cases KayoProg.run (__kayo_body_plain_type t) (runFuel kayo_plain_type_step __k) <;> rfl

theorem plain_type_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_plain_type_step __k (.call_plain_type t) = tagOutcome kayo_plain_typeOut.ret_plain_type (__kayo_fn_plain_type_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [plain_type_raw_succ, plain_type_succ]

theorem plain_type_return_tag (__k : Nat) (t : KType) (__out : kayo_plain_typeOut)
    (__h : runFuel kayo_plain_type_step __k (.call_plain_type t) = .ok __out) :
    ∃ __v : KType, __out = .ret_plain_type __v ∧ __kayo_fn_plain_type_fuel __k t = .ok __v := by
  rw [plain_type_dispatch] at __h
  cases __r : __kayo_fn_plain_type_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem plain_type_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_plain_type (ε := ε) t) (runFuel kayo_plain_type_step __k) =
      match __kayo_fn_plain_type_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_plain_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, plain_type_dispatch]
  cases __kayo_fn_plain_type_fuel __k t <;> rfl

theorem plain_type_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_plain_type (ε := Empty) t) (runFuel kayo_plain_type_step __k) = __kayo_fn_plain_type_fuel __k t := by
  unfold KayoProg.run
  rw [plain_type_request_eval]
  cases __kayo_fn_plain_type_fuel __k t <;> rfl


end KayoSpec
