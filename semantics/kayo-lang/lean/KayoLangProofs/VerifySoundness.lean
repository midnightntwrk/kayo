import Spec.Check

open KayoSpec
namespace KayoLangProofs.VerifySoundness

abbrev Typed := Except String KType

abbrev States := KayoMap String (List String)

abbrev Sub (ms : States) (w : KType) (t : KType) : Prop := __kayo_fn_ty_sub ms t w = .ok true

abbrev Keeps (env s : VerifyEnv) : Prop := s.machine_states = env.machine_states

def Sound {α : Type} (P : α → Prop) (r : KayoRes (Except String α)) : Prop :=
  ∀ a, r = .ok (.ok a) → P a

def Step {α : Type} (P : α → Prop) (x : KayoErr String (Except String α)) : Prop :=
  ∀ a, x = .ok (.ok a) → P a

variable {α : Type} {P : α → Prop} {ms : States} {w : KType}

theorem Sound.finish {x : KayoErr String (Except String α)} (h : Step P x) :
    Sound P (kayoFinishErr x) := by
  intro t r
  rcases (kayoFinishErr_eq_ok_iff x (.ok t)).mp r with e | ⟨_, _, e⟩
  · exact h t e
  · cases e

theorem Step.bind {β : Type} {x : KayoErr String β} {f : β → KayoErr String (Except String α)}
    (h : ∀ a, x = .ok a → Step P (f a)) : Step P (x >>= f) := by
  intro t r
  obtain ⟨a, xa, fa⟩ := (KayoErr.bind_eq_ok_iff x f _).mp r
  exact h a xa t fa

theorem Step.lift {r : KayoRes (Except String α)} (h : Sound P r) : Step P (KayoLift.kLift r) :=
  fun t e => h t ((KayoErr.kLift_eq_ok_iff r _).mp e)

theorem Step.failed [BEq α] [KayoCanon α] [KayoKeyOrd α] [KayoCmp α] :
    Step P (Pure.pure (__kayo_fn_failed : Except String α)) := nofun

theorem Step.done {a : α} (h : P a) : Step P (Pure.pure (Except.ok a)) := by
  intro b e
  cases e
  exact h

theorem unwrapped_ok {r : KayoRes (Except String α)} {a : α}
    (e : (KayoLift.kLift r >>= kayoUnwrapErr : KayoErr String α) = .ok a) : r = .ok (.ok a) := by
  obtain ⟨b, rb, ub⟩ := (KayoErr.bind_eq_ok_iff _ _ _).mp e
  cases (kayoUnwrapErr_eq_ok_iff b a).mp ub
  exact (KayoErr.kLift_eq_ok_iff r _).mp rb

theorem Step.unwrapped {r : KayoRes (Except String α)} {a : α}
    (e : (KayoLift.kLift r >>= kayoUnwrapErr : KayoErr String α) = .ok a) (h : Sound P r) :
    Step P (pure (Except.ok a)) :=
  Step.done (h a (unwrapped_ok e))

theorem Sound.expect (env : VerifyEnv) (t : KType) :
    Sound (Sub env.machine_states w) (__kayo_fn_expect env t (some w)) := by
  intro u r
  obtain ⟨b, eq, r⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp r
  cases b
  · cases r
  · cases r; exact eq

theorem Sound.joined (env : VerifyEnv) (t u : KType) :
    Sound (Sub env.machine_states w) (__kayo_fn_joined_m6verify env t u (some w)) := by
  apply Sound.finish
  apply Step.bind
  intro _ _
  exact Step.lift (Sound.expect _ _)

theorem Keeps.trans {a b c : VerifyEnv} (h : Keeps b c) (g : Keeps a b) : Keeps a c :=
  Eq.trans h g

theorem Keeps.unwrapped {env mid s : VerifyEnv} {r : KayoRes (Except String VerifyEnv)}
    (e : (KayoLift.kLift r >>= kayoUnwrapErr : KayoErr String VerifyEnv) = .ok s)
    (h : Sound (Keeps mid) r) (keeps : Keeps env mid) : Keeps env s :=
  Keeps.trans (h s (unwrapped_ok e)) keeps

theorem bind_vars_keeps {env s : VerifyEnv} {binds : KayoMap String KType}
    (h : __kayo_fn_bind_vars env binds = .ok s) : Keeps env s := by
  obtain ⟨_, _, h⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
  obtain ⟨_, _, h⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
  cases h
  rfl

theorem subject_env_keeps {env s : VerifyEnv} {x : Option String} {t : KType}
    (h : __kayo_fn_subject_env env x t = .ok s) : Keeps env s := by
  cases x with
  | some x => exact bind_vars_keeps (binds := KayoMap.empty.insert x t) h
  | none =>
    obtain ⟨_, _, h⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
    cases h
    rfl

theorem pat_scope_keeps {env s : VerifyEnv} {p : KPat} {t : KType}
    (h : __kayo_fn_pat_scope env p t = .ok (.ok s)) : Keeps env s := by
  rcases (kayoFinishErr_eq_ok_iff _ _).mp h with e | ⟨_, _, e⟩
  · obtain ⟨_, bound, e⟩ := (KayoErr.bind_eq_ok_iff _ _ _).mp e
    obtain ⟨_, _, bound⟩ := (KayoErr.bind_eq_ok_iff _ _ _).mp bound
    cases e
    exact bind_vars_keeps ((KayoErr.kLift_eq_ok_iff _ _).mp bound)
  · cases e

theorem arm_scope_keeps {env s : VerifyEnv} {x : Option String} {p : KPat} {t : KType}
    (h : __kayo_fn_arm_scope_m6verify env x p t = .ok (.ok s)) : Keeps env s := by
  obtain ⟨_, _, h⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
  obtain ⟨_, subject, h⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
  exact (pat_scope_keeps h).trans (subject_env_keeps subject)

theorem where_true_keeps {env s : VerifyEnv} {e : KExpr}
    (h : __kayo_fn_where_true env e = .ok s) : Keeps env s := by
  obtain ⟨_, _, h⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
  exact bind_vars_keeps h

theorem where_false_keeps {env s : VerifyEnv} {e : KExpr}
    (h : __kayo_fn_where_false env e = .ok s) : Keeps env s := by
  obtain ⟨_, _, h⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
  exact bind_vars_keeps h

theorem lifted_ok {β : Type} {r : KayoRes β} {b : β}
    (e : (KayoLift.kLift r : KayoErr String β) = .ok b) : r = .ok b :=
  (KayoErr.kLift_eq_ok_iff r b).mp e

theorem Step.rescope {env s : VerifyEnv} {r : KayoRes Typed}
    (h : Sound (Sub s.machine_states w) r) (keeps : Keeps env s) :
    Step (Sub env.machine_states w) (KayoLift.kLift r) :=
  Step.lift (keeps ▸ h)

theorem Step.rekeep {env s : VerifyEnv} {r : KayoRes (Except String VerifyEnv)}
    (h : Sound (Keeps s) r) (keeps : Keeps env s) : Step (Keeps env) (KayoLift.kLift r) :=
  Step.lift fun a e => (h a e).trans keeps

syntax "scope_eq" : tactic

macro_rules
  | `(tactic| scope_eq) => `(tactic|
    first
      | exact pat_scope_keeps (unwrapped_ok (by with_reducible assumption))
      | exact arm_scope_keeps (unwrapped_ok (by with_reducible assumption))
      | exact where_true_keeps (lifted_ok (by with_reducible assumption))
      | exact where_false_keeps (lifted_ok (by with_reducible assumption))
      | ((with_reducible (apply Keeps.unwrapped; assumption; solve_by_elim)); scope_eq))

macro "mode_step" : tactic => `(tactic|
  first
    | exact Step.failed
    | exact Step.done (P := Keeps _) rfl
    | exact Step.lift (Sound.expect _ _)
    | exact Step.lift (Sound.joined _ _ _)
    | with_reducible (apply Step.lift; solve_by_elim)
    | with_reducible (apply Step.unwrapped; assumption; solve_by_elim)
    | (with_reducible (apply Step.rescope; solve_by_elim)); scope_eq
    | (with_reducible (apply Step.rekeep; solve_by_elim)); scope_eq
    | with_reducible (apply Step.bind; intro _ _)
    | split)

macro "mode_case" : tactic => `(tactic|
  (intros
   first
     | (rename_i w eq
        subst eq
        simp only [__kayo_fn_verify_expr, __kayo_fn_verify_arms, __kayo_fn_verify_inst,
          __kayo_fn_verify_block, *]
        refine Sound.finish (P := Sub _ _) ?_)
     | (simp only [__kayo_fn_verify_where, *]
        refine Sound.finish (P := Keeps _) ?_)
   repeat' mode_step))

theorem verify_modes :
    (VerifyEnv → List KExpr → List KType → True) ∧
    (∀ env e want, ∀ w, want = some w →
      Sound (Sub env.machine_states w) (__kayo_fn_verify_expr env e want)) ∧
    (∀ env arms x t want, ∀ w, want = some w →
      Sound (Sub env.machine_states w) (__kayo_fn_verify_arms env arms x t want)) ∧
    (∀ env b ret, Sound (Keeps env) (__kayo_fn_verify_where env b ret)) ∧
    (VerifyEnv → List KHandleArm → KType → True) ∧
    (∀ env ts x want, ∀ w, want = some w →
      Sound (Sub env.machine_states w) (__kayo_fn_verify_inst env ts x want)) ∧
    (VerifyEnv → List KExpr → True) ∧
    (VerifyEnv → List KFieldInit → List KFieldDecl → KType → True) ∧
    (VerifyEnv → List KListElem → KType → True) ∧
    (∀ env b want, ∀ w, want = some w →
      Sound (Sub env.machine_states w) (__kayo_fn_verify_block env b want)) := by
  apply kayo_verify_expr_mutual_induct
    (motive_1 := fun _ _ _ => True)
    (motive_2 := fun env e want => ∀ w, want = some w →
      Sound (Sub env.machine_states w) (__kayo_fn_verify_expr env e want))
    (motive_3 := fun env arms x t want => ∀ w, want = some w →
      Sound (Sub env.machine_states w) (__kayo_fn_verify_arms env arms x t want))
    (motive_4 := fun env b ret => Sound (Keeps env) (__kayo_fn_verify_where env b ret))
    (motive_5 := fun _ _ _ => True)
    (motive_6 := fun env ts x want => ∀ w, want = some w →
      Sound (Sub env.machine_states w) (__kayo_fn_verify_inst env ts x want))
    (motive_7 := fun _ _ => True)
    (motive_8 := fun _ _ _ _ => True)
    (motive_9 := fun _ _ _ => True)
    (motive_10 := fun env b want => ∀ w, want = some w →
      Sound (Sub env.machine_states w) (__kayo_fn_verify_block env b want))
  all_goals first | (intros; trivial) | skip
  all_goals mode_case

theorem verify_expr_mode_correct {env e want t}
    (h : __kayo_fn_verify_expr env e (some want) = .ok (.ok t)) :
    __kayo_fn_ty_sub env.machine_states t want = .ok true :=
  verify_modes.2.1 env e _ want rfl t h

theorem verify_arms_mode_correct {env arms x scrutinee want t}
    (h : __kayo_fn_verify_arms env arms x scrutinee (some want) = .ok (.ok t)) :
    __kayo_fn_ty_sub env.machine_states t want = .ok true :=
  verify_modes.2.2.1 env arms x scrutinee _ want rfl t h

theorem verify_inst_mode_correct {env ts x want t}
    (h : __kayo_fn_verify_inst env ts x (some want) = .ok (.ok t)) :
    __kayo_fn_ty_sub env.machine_states t want = .ok true :=
  verify_modes.2.2.2.2.2.1 env ts x _ want rfl t h

theorem verify_where_keeps_states {env b ret scope}
    (h : __kayo_fn_verify_where env b ret = .ok (.ok scope)) :
    scope.machine_states = env.machine_states :=
  verify_modes.2.2.2.1 env b ret scope h

theorem verify_block_mode_correct {env b want t}
    (h : __kayo_fn_verify_block env b (some want) = .ok (.ok t)) :
    __kayo_fn_ty_sub env.machine_states t want = .ok true :=
  verify_modes.2.2.2.2.2.2.2.2.2 env b _ want rfl t h

section Program

variable {σ τ ε α β : Type} {f : σ → Outcome τ}

theorem eval_bind_ok {x : KayoProg σ τ ε α} {k : α → KayoProg σ τ ε β} {b : β}
    (h : (x >>= k).eval f = .ok (.ok b)) :
    ∃ a, x.eval f = .ok (.ok a) ∧ (k a).eval f = .ok (.ok b) := by
  rw [KayoProg.eval_bind_op] at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  all_goals cases h

theorem eval_lift_err_ok {v : Outcome (Except ε α)} {a : α}
    (h : (KayoProg.lift v >>= KayoProg.err : KayoProg σ τ ε α).eval f = .ok (.ok a)) :
    v = .ok (.ok a) := by
  obtain ⟨r, lifted, unwrapped⟩ := eval_bind_ok h
  rw [KayoProg.eval_lift] at lifted
  rw [KayoProg.eval_err] at unwrapped
  split at lifted <;> cases lifted
  split at unwrapped <;> cases unwrapped
  rfl

theorem eval_lift_ok {v : Outcome α} {a : α}
    (h : (KayoProg.lift v : KayoProg σ τ ε α).eval f = .ok (.ok a)) : v = .ok a := by
  rw [KayoProg.eval_lift] at h
  split at h <;> cases h
  rfl

theorem eval_kLift_ok {v : KayoRes α} {a : α}
    (h : (KayoLift.kLift v : KayoProg σ τ ε α).eval f = .ok (.ok a)) : v = .ok a := by
  rw [KayoProg.eval_kLift] at h
  split at h <;> cases h
  rfl

theorem eval_kLift_err_ok {v : KayoRes (Except ε α)} {a : α}
    (h : (KayoLift.kLift v >>= KayoProg.err : KayoProg σ τ ε α).eval f = .ok (.ok a)) :
    v = .ok (.ok a) := by
  obtain ⟨r, lifted, unwrapped⟩ := eval_bind_ok h
  cases eval_kLift_ok lifted
  rw [KayoProg.eval_err] at unwrapped
  split at unwrapped <;> cases unwrapped
  rfl

theorem run_finish_ok {x : KayoProg σ τ ε (Except ε α)} {a : α}
    (h : (KayoProg.finish x Except.error).run f = .ok (.ok a)) :
    x.eval f = .ok (.ok (.ok a)) := by
  rw [KayoProg.run_finish] at h
  split at h <;> cases h
  assumption

end Program

theorem verify_elaborated_ok {decls entries e src} :
    __kayo_fn_verify_elaborated decls entries e src = .ok (.ok ()) ↔
      __kayo_fn_agrees_program e src = .ok true ∧
        __kayo_fn_verify_module decls entries e = .ok (.ok ()) := by
  constructor
  · intro h
    obtain ⟨agreed, agrees, verified⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
    cases agreed
    · cases verified
    · exact ⟨agrees, verified⟩
  · rintro ⟨agrees, verified⟩
    exact (KayoRes.bind_eq_ok_iff _ _ _).mpr ⟨true, agrees, verified⟩

theorem accept_elaborated_ok {decls entries e src}
    (h : __kayo_fn_accept_elaborated decls entries e src = .ok (.ok ())) :
    __kayo_fn_verify_elaborated decls entries e src = .ok (.ok ()) ∧
      ∃ env, __kayo_fn_verify_env decls = .ok env ∧ __kayo_fn_program_covered env e = .ok true := by
  unfold __kayo_fn_accept_elaborated at h
  obtain ⟨⟨⟩, verified, h⟩ := eval_bind_ok (run_finish_ok h)
  obtain ⟨covered, checks, h⟩ := eval_bind_ok h
  obtain ⟨env, declared, covers⟩ := eval_bind_ok checks
  cases covered with
  | false => cases h
  | true => exact ⟨eval_kLift_err_ok verified, env, eval_kLift_ok declared, eval_lift_ok covers⟩

/-- Stage 2 accepts `checked` as an elaboration of the module `m` of a program with `decls`: it type
checks, and each of its `match`es covers its subject. -/
def Verified (decls : List (String × List KTopItem)) (m : String × KProgram)
    (checked : KChecked) : Prop :=
  ∃ own scope,
    __kayo_fn_strip_pub (__kayo_fn_program_items m.2) = .ok own ∧
    __kayo_fn_module_scope m.1 own decls = .ok scope ∧
    __kayo_fn_agrees_program checked.prog m.2 = .ok true ∧
    __kayo_fn_verify_module scope checked.env.typing.entries checked.prog = .ok (.ok ()) ∧
    ∃ env, __kayo_fn_verify_env scope = .ok env ∧
      __kayo_fn_program_covered env checked.prog = .ok true

/-- `R` relates the elements of two lists at each position. -/
inductive Pointwise {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pointwise R [] []
  | cons {a b as bs} : R a b → Pointwise R as bs → Pointwise R (a :: as) (b :: bs)

theorem verify_modules_verified {decls mods done}
    (h : __kayo_fn_verify_modules decls mods done = .ok (.ok ())) :
    Pointwise (Verified decls) mods done := by
  induction mods generalizing done with
  | nil =>
    unfold __kayo_fn_verify_modules at h
    cases done with
    | nil => exact .nil
    | cons => cases run_finish_ok h
  | cons m mods ih =>
    unfold __kayo_fn_verify_modules at h
    cases done with
    | nil => cases run_finish_ok h
    | cons c done =>
      obtain ⟨scope, inScope, h⟩ := eval_bind_ok (run_finish_ok h)
      obtain ⟨own, strips, inScope⟩ := eval_bind_ok inScope
      obtain ⟨⟨⟩, verified, h⟩ := eval_bind_ok h
      obtain ⟨verified, covered⟩ := accept_elaborated_ok (eval_lift_err_ok verified)
      obtain ⟨agrees, verified⟩ := verify_elaborated_ok.mp verified
      exact .cons ⟨own, scope, eval_kLift_ok strips, eval_lift_ok inScope, agrees, verified, covered⟩
        (ih (eval_lift_ok h))

theorem check_resolved_modules_verified {mods written done}
    (h : __kayo_fn_check_resolved_modules mods written = .ok (.ok done)) :
    ∃ decls, __kayo_fn_v2_module_decls mods = .ok decls ∧
      Pointwise (Verified decls) mods done := by
  unfold __kayo_fn_check_resolved_modules at h
  obtain ⟨decls, declared, h⟩ := eval_bind_ok (run_finish_ok h)
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨⟨⟩, verified, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  cases h
  exact ⟨decls, eval_kLift_ok declared, verify_modules_verified (eval_lift_err_ok verified)⟩

theorem check_program_typed_verified {p checked}
    (h : __kayo_fn_check_program_typed p = .ok (.ok checked)) :
    ∃ m mods decls,
      __kayo_fn_resolve_modules [("", p)] = .ok (.ok (m :: mods)) ∧
      __kayo_fn_v2_module_decls (m :: mods) = .ok decls ∧ Verified decls m checked := by
  unfold __kayo_fn_check_program_typed at h
  obtain ⟨_, -, h⟩ := eval_bind_ok (run_finish_ok h)
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨done, checks, h⟩ := eval_bind_ok h
  obtain ⟨_, checks, unwrapped⟩ := eval_bind_ok checks
  obtain ⟨mods, resolves, checks⟩ := eval_bind_ok checks
  rw [KayoProg.eval_err] at unwrapped
  split at unwrapped <;> cases unwrapped
  obtain ⟨decls, declared, verified⟩ := check_resolved_modules_verified (eval_lift_ok checks)
  cases verified with
  | nil => cases h
  | cons first _ =>
    cases h
    exact ⟨_, _, decls, eval_lift_err_ok resolves, declared, first⟩

theorem check_program_verified {p out}
    (h : __kayo_fn_check_program p = .ok (.ok out)) :
    ∃ checked m mods decls,
      __kayo_fn_check_program_typed p = .ok (.ok checked) ∧
      __kayo_fn_resolve_modules [("", p)] = .ok (.ok (m :: mods)) ∧
      __kayo_fn_v2_module_decls (m :: mods) = .ok decls ∧ Verified decls m checked := by
  unfold __kayo_fn_check_program at h
  obtain ⟨_, typed, _⟩ := eval_bind_ok (run_finish_ok h)
  obtain ⟨checked, typed, _⟩ := eval_bind_ok typed
  have accepted := eval_lift_err_ok typed
  exact ⟨checked, let ⟨m, mods, decls, r⟩ := check_program_typed_verified accepted
    ⟨m, mods, decls, accepted, r⟩⟩

section StateSets

theorem state_set_mem_eq (s : String) (xs : List String) :
    __kayo_fn_state_set_mem s xs = .ok (decide (s ∈ xs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [__kayo_fn_state_set_mem]
    by_cases h : s = x
    · simp [h]
    · simp [h, ih]

theorem states_sub_eq (xs ys : List String) :
    __kayo_fn_states_sub xs ys = .ok (xs.all fun x => decide (x ∈ ys)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [__kayo_fn_states_sub]
    by_cases h : x ∈ ys <;> simp [state_set_mem_eq, h, ih]

theorem states_sub_iff {xs ys : List String} :
    __kayo_fn_states_sub xs ys = .ok true ↔ xs ⊆ ys := by
  rw [states_sub_eq]
  simp [List.subset_def]

theorem state_set_sub_top (a : Option (List String)) :
    __kayo_fn_state_set_sub a none = .ok true := by
  cases a <;> rfl

theorem state_set_sub_refl (a : Option (List String)) :
    __kayo_fn_state_set_sub a a = .ok true := by
  cases a with
  | none => rfl
  | some xs => exact states_sub_iff.mpr (List.Subset.refl xs)

theorem state_set_sub_trans {a b c : Option (List String)}
    (ab : __kayo_fn_state_set_sub a b = .ok true) (bc : __kayo_fn_state_set_sub b c = .ok true) :
    __kayo_fn_state_set_sub a c = .ok true := by
  cases c with
  | none => exact state_set_sub_top a
  | some zs =>
    cases b with
    | none => cases bc
    | some ys =>
      cases a with
      | none => cases ab
      | some xs =>
        exact states_sub_iff.mpr (List.Subset.trans (states_sub_iff.mp ab) (states_sub_iff.mp bc))

theorem state_keys_eq (es : List (String × Bool)) :
    __kayo_fn_state_keys es = .ok (es.map Prod.fst) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨n, v⟩ := e
    rw [__kayo_fn_state_keys]
    simp [ih]

theorem state_marks_eq (ns : List String) (acc : KayoMap String Bool) :
    __kayo_fn_state_marks ns acc = .ok (ns.foldl (fun m n => m.insert n true) acc) := by
  induction ns generalizing acc with
  | nil => rfl
  | cons n ns ih =>
    rw [__kayo_fn_state_marks]
    exact ih _

theorem insert_keys (m : KayoMap String Bool) (n k : String) (v : Bool) :
    k ∈ (m.insert n v).entries.map Prod.fst ↔ k = n ∨ k ∈ m.entries.map Prod.fst := by
  obtain ⟨xs⟩ := m
  simp only [KayoMap.insert]
  induction xs with
  | nil => simp [KayoMap.insert.go]
  | cons p xs ih =>
    obtain ⟨x, y⟩ := p
    by_cases e : n = x
    · subst e
      simp [KayoMap.insert.go]
    · by_cases lt : KayoKeyOrd.kLt n x
      · simp [KayoMap.insert.go, e, lt]
      · simp only [KayoMap.insert.go, beq_iff_eq, e, lt, ↓reduceIte, List.map_cons,
          List.mem_cons, ih, Bool.false_eq_true]
        constructor
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)

theorem marks_keys (ns : List String) (acc : KayoMap String Bool) (k : String) :
    k ∈ (ns.foldl (fun m n => m.insert n true) acc).entries.map Prod.fst ↔
      k ∈ ns ∨ k ∈ acc.entries.map Prod.fst := by
  induction ns generalizing acc with
  | nil => simp
  | cons n ns ih =>
    rw [List.foldl_cons, ih, insert_keys, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

theorem state_list_spec (ns : List String) :
    ∃ zs, __kayo_fn_state_list ns = .ok zs ∧ ∀ k, k ∈ zs ↔ k ∈ ns := by
  refine ⟨((ns.foldl (fun m n => m.insert n true) KayoMap.empty).entries.map Prod.fst), ?_,
    fun k => ?_⟩
  · simp only [__kayo_fn_state_list, KayoRes.kLift_eq, state_marks_eq, KayoRes.ok_bind,
      KayoRes.pure_eq_ok, state_keys_eq]
  · rw [marks_keys]
    simp [KayoMap.empty]

theorem state_set_of_eq (all xs : List String) :
    __kayo_fn_state_set_of all xs =
      .ok (if (all.all fun x => decide (x ∈ xs)) then none else some xs) := by
  simp only [__kayo_fn_state_set_of, KayoRes.kLift_eq, states_sub_eq, KayoRes.ok_bind]
  split <;> rfl

theorem state_set_join_total (all : List String) (a b : Option (List String)) :
    ∃ j, __kayo_fn_state_set_join all a b = .ok j := by
  cases a with
  | none => exact ⟨none, rfl⟩
  | some xs =>
    cases b with
    | none => exact ⟨none, rfl⟩
    | some ys =>
      obtain ⟨zs, listed, _⟩ := state_list_spec (xs ++ ys)
      refine ⟨if (all.all fun x => decide (x ∈ zs)) then none else some zs, ?_⟩
      simp only [__kayo_fn_state_set_join, KayoRes.kLift_eq, list_kConcat, listed,
        KayoRes.ok_bind, state_set_of_eq]

theorem state_set_join_some {all xs ys : List String} {j : Option (List String)}
    (h : __kayo_fn_state_set_join all (some xs) (some ys) = .ok j) :
    ∃ zs, (∀ k, k ∈ zs ↔ k ∈ xs ∨ k ∈ ys) ∧
      j = if (all.all fun x => decide (x ∈ zs)) then none else some zs := by
  obtain ⟨zs, listed, mem⟩ := state_list_spec (xs ++ ys)
  simp only [__kayo_fn_state_set_join, KayoRes.kLift_eq, list_kConcat, listed, KayoRes.ok_bind,
    state_set_of_eq] at h
  cases h
  exact ⟨zs, fun k => (mem k).trans List.mem_append, rfl⟩

theorem state_set_join_upper_left {all : List String} {a b j : Option (List String)}
    (h : __kayo_fn_state_set_join all a b = .ok j) : __kayo_fn_state_set_sub a j = .ok true := by
  cases a with
  | none => cases h; rfl
  | some xs =>
    cases b with
    | none => cases h; rfl
    | some ys =>
      obtain ⟨zs, mem, rfl⟩ := state_set_join_some h
      split
      · rfl
      · exact states_sub_iff.mpr fun k hk => (mem k).mpr (.inl hk)

theorem state_set_join_upper_right {all : List String} {a b j : Option (List String)}
    (h : __kayo_fn_state_set_join all a b = .ok j) : __kayo_fn_state_set_sub b j = .ok true := by
  cases a with
  | none => cases h; exact state_set_sub_top b
  | some xs =>
    cases b with
    | none => cases h; rfl
    | some ys =>
      obtain ⟨zs, mem, rfl⟩ := state_set_join_some h
      split
      · rfl
      · exact states_sub_iff.mpr fun k hk => (mem k).mpr (.inr hk)

theorem state_set_join_least {all : List String} {a b c j : Option (List String)}
    (canonical : ∀ zs, c = some zs → ¬ all ⊆ zs)
    (h : __kayo_fn_state_set_join all a b = .ok j)
    (ac : __kayo_fn_state_set_sub a c = .ok true) (bc : __kayo_fn_state_set_sub b c = .ok true) :
    __kayo_fn_state_set_sub j c = .ok true := by
  cases c with
  | none => exact state_set_sub_top j
  | some zs =>
    cases a with
    | none => cases ac
    | some xs =>
      cases b with
      | none => cases bc
      | some ys =>
        obtain ⟨us, mem, rfl⟩ := state_set_join_some h
        have bound : us ⊆ zs := fun k hk =>
          ((mem k).mp hk).elim (fun m => states_sub_iff.mp ac m) (fun m => states_sub_iff.mp bc m)
        split
        · next full =>
          refine absurd (fun k hk => bound ?_) (canonical zs rfl)
          simpa using List.all_eq_true.mp full k hk
        · exact states_sub_iff.mpr bound

theorem written_states_total (ss : KIdList) : ∃ xs, __kayo_fn_written_states ss = .ok xs :=
  (state_list_spec _).imp fun _ h => h.1

theorem type_states_total (machines : States) (t : KType) :
    ∃ s, __kayo_fn_type_states machines t = .ok s := by
  cases t
  case MachineStates m ss =>
    obtain ⟨xs, written⟩ := written_states_total ss
    refine ⟨if ((KayoMap.getOr machines (__kayo_fn_ty_name m) []).all fun x => decide (x ∈ xs))
      then none else some xs, ?_⟩
    simp only [__kayo_fn_type_states, KayoRes.kLift_eq, written, KayoRes.ok_bind, state_set_of_eq]
  all_goals exact ⟨none, rfl⟩

end StateSets

theorem str_cmp_refl (a : String) : compare a a = .eq := Std.ReflCmp.compare_self

theorem int_cmp_refl (a : Int) : compare a a = .eq := Std.ReflCmp.compare_self

theorem ids_cmp_refl : (ss : KIdList) → __kayo_cmp_KIdList ss ss = .eq
  | .Nil => rfl
  | .Single s => str_cmp_refl s
  | .Cons s rest => by
    simp only [__kayo_cmp_KIdList, KayoCmp.kCmp, str_cmp_refl, ids_cmp_refl rest]

theorem type_cmp_refl : (a : KType) → __kayo_cmp_KType a a = .eq
  | .Unit | .Bool | .U8 | .U16 | .U32 | .U64 | .I64 | .U256 | .F32 | .F64 | .Int | .Str
  | .Bytes => rfl
  | .Named n => str_cmp_refl n
  | .NatLit n => int_cmp_refl n
  | .MachineStep a | .MachineTapes a => by simp only [__kayo_cmp_KType, type_cmp_refl a]
  | .MachineStates a ss => by
    simp only [__kayo_cmp_KType, KayoCmp.kCmp, type_cmp_refl a, ids_cmp_refl ss]
  | .Generic _ ts => by
    simp only [__kayo_cmp_KType, KayoCmp.kCmp, str_cmp_refl, list ts]
  | .Tuple a ts => by simp only [__kayo_cmp_KType, type_cmp_refl a, list ts]
  | .NatAdd a b | .NatSub a b | .NatMul a b => by
    simp only [__kayo_cmp_KType, type_cmp_refl a, type_cmp_refl b]
where
  list : (ts : KTypeList) → __kayo_cmp_KTypeList ts ts = .eq
    | .Nil => rfl
    | .Single a => by simp only [__kayo_cmp_KTypeList, type_cmp_refl a]
    | .Cons a ts => by simp only [__kayo_cmp_KTypeList, type_cmp_refl a, list ts]

theorem type_beq_refl (a : KType) : (a == a) = true := by
  show (__kayo_cmp_KType a a == .eq) = true
  rw [type_cmp_refl]
  rfl

theorem list_beq_refl (ts : KTypeList) : (ts == ts) = true := by
  show (__kayo_cmp_KTypeList ts ts == .eq) = true
  rw [type_cmp_refl.list]
  rfl

mutual
def NatRefl : KType → Prop
  | .NatLit n => __kayo_fn_nat_eq (.NatLit n) (.NatLit n) = .ok true
  | .NatAdd a b => __kayo_fn_nat_eq (.NatAdd a b) (.NatAdd a b) = .ok true
  | .NatSub a b => __kayo_fn_nat_eq (.NatSub a b) (.NatSub a b) = .ok true
  | .NatMul a b => __kayo_fn_nat_eq (.NatMul a b) (.NatMul a b) = .ok true
  | .MachineStep a | .MachineTapes a | .MachineStates a _ => NatRefl a
  | .Generic _ ts => NatReflList ts
  | .Tuple a ts => NatRefl a ∧ NatReflList ts
  | _ => True
def NatReflList : KTypeList → Prop
  | .Nil => True
  | .Single a => NatRefl a
  | .Cons a ts => NatRefl a ∧ NatReflList ts
end

theorem ty_eq_refl : (a : KType) → NatRefl a → __kayo_fn_ty_eq a a = .ok true
  | .Unit, _ | .Bool, _ | .U8, _ | .U16, _ | .U32, _ | .U64, _ | .I64, _ | .U256, _ | .F32, _
  | .F64, _ | .Int, _ | .Str, _ | .Bytes, _
  | .Named _, _ => by
    simp only [__kayo_fn_ty_eq, type_beq_refl, ↓reduceIte]
    rfl
  | .NatLit _, h | .NatAdd _ _, h | .NatSub _ _, h | .NatMul _ _, h => h
  | .MachineStep a, h | .MachineTapes a, h => ty_eq_refl a h
  | .MachineStates a ss, h => by
    obtain ⟨xs, written⟩ := written_states_total ss
    simp only [__kayo_fn_ty_eq, KayoRes.kLift_eq, ty_eq_refl a h, KayoRes.ok_bind, ↓reduceIte,
      written, KayoRes.pure_eq_ok, beq_self_eq_true]
  | .Generic _ ts, h => by
    simp only [__kayo_fn_ty_eq, beq_self_eq_true, ↓reduceIte]
    exact list ts h
  | .Tuple a ts, h => by
    simp only [__kayo_fn_ty_eq, KayoRes.kLift_eq, ty_eq_refl a h.1, KayoRes.ok_bind, ↓reduceIte]
    exact list ts h.2
where
  list : (ts : KTypeList) → NatReflList ts → __kayo_fn_ty_list_eq ts ts = .ok true
    | .Nil, _ => rfl
    | .Single a, h => by
      simp only [__kayo_fn_ty_list_eq, __kayo_fn_ty_list_next, KayoRes.kLift_eq, ty_eq_refl a h,
        KayoRes.ok_bind, ↓reduceIte]
      rfl
    | .Cons a ts, h => by
      simp only [__kayo_fn_ty_list_eq, __kayo_fn_ty_list_next, KayoRes.kLift_eq,
        ty_eq_refl a h.1, KayoRes.ok_bind, ↓reduceIte]
      exact list ts h.2

theorem natRefl_plain {a : KType} (h : NatRefl a) : NatRefl (__kayo_fn_plain_machine a) := by
  cases a <;> exact h

theorem ty_flat_sub_refl (machines : States) (a : KType) (h : NatRefl a) :
    __kayo_fn_ty_flat_sub machines a a = .ok true := by
  obtain ⟨s, states⟩ := type_states_total machines a
  simp only [__kayo_fn_ty_flat_sub, KayoRes.kLift_eq, ty_eq_refl _ (natRefl_plain h),
    KayoRes.ok_bind, ↓reduceIte, states]
  exact state_set_sub_refl s

theorem ty_sub_refl_both (machines : States) :
    (∀ xs ys, xs = ys → NatReflList xs → __kayo_fn_ty_list_sub machines xs ys = .ok true) ∧
    (∀ a b, a = b → NatRefl a → __kayo_fn_ty_sub machines a b = .ok true) := by
  apply kayo_ty_sub_mutual_induct
    (motive_1 := fun xs ys =>
      xs = ys → NatReflList xs → __kayo_fn_ty_list_sub machines xs ys = .ok true)
    (motive_2 := fun a b => a = b → NatRefl a → __kayo_fn_ty_sub machines a b = .ok true)
  case case1 =>
    intro x xs y ys ihx ihxs e h
    cases e
    simp only [__kayo_fn_ty_sub, KayoRes.kLift_eq, ihx rfl h.1, KayoRes.ok_bind, ↓reduceIte]
    exact ihxs rfl h.2
  case case2 =>
    intro b x xs other e
    exact (other _ _ e.symm).elim
  case case3 =>
    intro k v j w ih e h
    cases e
    simp only [__kayo_fn_ty_sub, KayoRes.kLift_eq, ty_eq_refl k h.1, KayoRes.ok_bind, ↓reduceIte]
    exact ih rfl h.2
  case case4 =>
    intro b k v other e
    exact (other _ _ e.symm).elim
  case case5 =>
    intro n xs other m ys same covariant ih e h
    cases e
    simp only [__kayo_fn_ty_sub, KayoRes.kLift_eq, beq_self_eq_true, ↓reduceIte, *]
    exact ih rfl h
  case case6 =>
    intro n xs other m ys same invariant e h
    cases e
    simp only [__kayo_fn_ty_sub, KayoRes.kLift_eq, beq_self_eq_true, ↓reduceIte, *]
    exact ty_eq_refl.list xs h
  case case7 =>
    intro n xs other m ys differs e
    cases e
    exact (differs (beq_self_eq_true n)).elim
  case case8 =>
    intro b n xs _ other e
    exact (other _ _ e.symm).elim
  case case9 =>
    intro t b tuple map generic e h
    cases e
    simp only [__kayo_fn_ty_sub, KayoRes.kLift_eq, *]
    exact ty_flat_sub_refl machines t h
  case case10 =>
    intro ys e _
    cases e
    rfl
  case case11 =>
    intro ys t _ y rest next ih e h
    cases e
    have next : __kayo_fn_ty_list_next (.Single t) = some (y, rest) := next
    cases next
    simp only [__kayo_fn_ty_list_sub, __kayo_fn_ty_list_next, KayoRes.kLift_eq, ih rfl h,
      KayoRes.ok_bind, ↓reduceIte]
    rfl
  case case12 =>
    intro ys t _ next e
    cases e
    have next : __kayo_fn_ty_list_next (.Single t) = none := next
    cases next
  case case13 =>
    intro ys t rest _ y rest' next iht ihrest e h
    cases e
    have next : __kayo_fn_ty_list_next (.Cons t rest) = some (y, rest') := next
    cases next
    simp only [__kayo_fn_ty_list_sub, __kayo_fn_ty_list_next, KayoRes.kLift_eq, iht rfl h.1,
      KayoRes.ok_bind, ↓reduceIte]
    exact ihrest rfl h.2
  case case14 =>
    intro ys t rest _ next e
    cases e
    have next : __kayo_fn_ty_list_next (.Cons t rest) = none := next
    cases next

theorem ty_sub_refl (machines : States) (a : KType) (h : NatRefl a) :
    __kayo_fn_ty_sub machines a a = .ok true :=
  (ty_sub_refl_both machines).2 a a rfl h

end KayoLangProofs.VerifySoundness
