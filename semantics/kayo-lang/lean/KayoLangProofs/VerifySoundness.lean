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
      | ((with_reducible (apply Keeps.unwrapped; assumption; apply_assumption <;> rfl)); scope_eq))

macro "mode_step" : tactic => `(tactic|
  first
    | with_reducible (apply Step.bind; intro _ _)
    | with_reducible exact Step.failed
    | exact Step.done (P := Keeps _) rfl
    | with_reducible exact Step.lift (Sound.expect _ _)
    | with_reducible exact Step.lift (Sound.joined _ _ _)
    | with_reducible (apply Step.lift; apply_assumption <;> rfl)
    | with_reducible (apply Step.unwrapped; assumption; apply_assumption <;> rfl)
    | (with_reducible (apply Step.rescope; apply_assumption <;> rfl)); scope_eq
    | (with_reducible (apply Step.rekeep; apply_assumption <;> rfl)); scope_eq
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
  all_goals first | (intros; exact True.intro) | skip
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

section Canonical

/-- `xs` is strictly ascending, the order in which `state_list` emits state names. -/
abbrev Ascending (xs : List String) : Prop := List.Pairwise (fun a b => a < b) xs

/-- A state set is canonical when its written list is strictly ascending. -/
def Canonical (a : Option (List String)) : Prop := ∀ xs, a = some xs → Ascending xs

theorem str_lt_of_not_lt {a b : String} (h : ¬ a < b) (ne : a ≠ b) : b < a :=
  Std.lt_of_le_of_ne (Std.not_lt.mp h) (Ne.symm ne)

theorem insert_go_mem {ν : Type} (k : String) (v : ν) (xs : List (String × ν)) (p : String × ν)
    (h : p ∈ KayoMap.insert.go k v xs) : p = (k, v) ∨ p ∈ xs := by
  induction xs with
  | nil => simpa [KayoMap.insert.go] using h
  | cons q xs ih =>
    obtain ⟨x, y⟩ := q
    rw [List.mem_cons]
    by_cases e : k = x
    · subst e
      simp only [KayoMap.insert.go, beq_self_eq_true, ↓reduceIte, List.mem_cons] at h
      exact h.imp id Or.inr
    · by_cases lt : KayoKeyOrd.kLt k x
      · simp only [KayoMap.insert.go, beq_iff_eq, e, lt, ↓reduceIte, List.mem_cons] at h
        exact h
      · simp only [KayoMap.insert.go, beq_iff_eq, e, lt, ↓reduceIte, List.mem_cons,
          Bool.false_eq_true] at h
        rcases h with h | h
        · exact .inr (.inl h)
        · exact (ih h).imp id Or.inr

theorem insert_wf {ν : Type} (m : KayoMap String ν) (k : String) (v : ν) (h : m.WF) :
    (m.insert k v).WF := by
  obtain ⟨xs⟩ := m
  simp only [KayoMap.WF, KayoMap.insert] at h ⊢
  induction xs with
  | nil => simp [KayoMap.insert.go]
  | cons q xs ih =>
    obtain ⟨x, y⟩ := q
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    by_cases e : k = x
    · subst e
      simp only [KayoMap.insert.go, beq_self_eq_true, ↓reduceIte]
      exact List.pairwise_cons.mpr ⟨head, tail⟩
    · by_cases lt : KayoKeyOrd.kLt k x
      · simp only [KayoMap.insert.go, beq_iff_eq, e, lt, ↓reduceIte]
        refine List.pairwise_cons.mpr ⟨fun p hp => ?_, h⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact lt
        · have a : k < x := of_decide_eq_true lt
          have b : x < p.1 := of_decide_eq_true (head p hp)
          exact decide_eq_true (Std.lt_trans a b)
      · simp only [KayoMap.insert.go, beq_iff_eq, e, lt, ↓reduceIte, Bool.false_eq_true]
        refine List.pairwise_cons.mpr ⟨fun p hp => ?_, ih tail⟩
        rcases insert_go_mem k v xs p hp with rfl | hp
        · exact decide_eq_true (str_lt_of_not_lt (fun a => lt (decide_eq_true a)) e)
        · exact head p hp

theorem marks_wf (ns : List String) (acc : KayoMap String Bool) (h : acc.WF) :
    (ns.foldl (fun m n => m.insert n true) acc).WF := by
  induction ns generalizing acc with
  | nil => exact h
  | cons n ns ih => exact ih _ (insert_wf acc n true h)

theorem state_list_eq (ns : List String) :
    __kayo_fn_state_list ns =
      .ok ((ns.foldl (fun m n => m.insert n true) KayoMap.empty).entries.map Prod.fst) := by
  simp only [__kayo_fn_state_list, KayoRes.kLift_eq, state_marks_eq, KayoRes.ok_bind,
    KayoRes.pure_eq_ok, state_keys_eq]

theorem state_list_ascending {ns zs : List String} (h : __kayo_fn_state_list ns = .ok zs) :
    Ascending zs := by
  rw [state_list_eq] at h
  cases h
  have wf := marks_wf ns KayoMap.empty KayoMap.empty_wf
  exact List.pairwise_map.mpr (wf.imp fun lt => of_decide_eq_true lt)

theorem ascending_ext : ∀ {xs ys : List String}, Ascending xs → Ascending ys →
    xs ⊆ ys → ys ⊆ xs → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], y :: _, _, _, _, sub => by simpa using sub (List.mem_cons_self)
  | x :: _, [], _, _, sub, _ => by simpa using sub (List.mem_cons_self)
  | x :: xs, y :: ys, ax, ay, sub, sup => by
    obtain ⟨hx, tx⟩ := List.pairwise_cons.mp ax
    obtain ⟨hy, ty⟩ := List.pairwise_cons.mp ay
    have same : x = y := by
      rcases List.mem_cons.mp (sub List.mem_cons_self) with e | inY
      · exact e
      · rcases List.mem_cons.mp (sup List.mem_cons_self) with e | inX
        · exact e.symm
        · exact absurd (Std.lt_trans (hy x inY) (hx y inX)) (Std.lt_irrefl)
    subst same
    congr 1
    refine ascending_ext tx ty (fun k hk => ?_) (fun k hk => ?_)
    · rcases List.mem_cons.mp (sub (List.mem_cons_of_mem _ hk)) with e | inY
      · exact absurd (e ▸ hx k hk) Std.lt_irrefl
      · exact inY
    · rcases List.mem_cons.mp (sup (List.mem_cons_of_mem _ hk)) with e | inX
      · exact absurd (e ▸ hy k hk) Std.lt_irrefl
      · exact inX

theorem state_set_antisym {a b : Option (List String)} (ca : Canonical a) (cb : Canonical b)
    (ab : __kayo_fn_state_set_sub a b = .ok true) (ba : __kayo_fn_state_set_sub b a = .ok true) :
    a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some ys => cases ab
  | some xs =>
    cases b with
    | none => cases ba
    | some ys =>
      exact congrArg some
        (ascending_ext (ca xs rfl) (cb ys rfl) (states_sub_iff.mp ab) (states_sub_iff.mp ba))

theorem state_set_of_canonical {all xs zs : List String}
    (h : __kayo_fn_state_set_of all xs = .ok (some zs)) : zs = xs ∧ ¬ all ⊆ zs := by
  rw [state_set_of_eq] at h
  split at h
  · cases h
  · next full =>
    cases h
    exact ⟨rfl, fun sub => full (List.all_eq_true.mpr fun x hx => decide_eq_true (sub hx))⟩

theorem type_states_inv {ms : States} {t : KType} {zs : List String}
    (h : __kayo_fn_type_states ms t = .ok (some zs)) :
    ∃ m ss, t = .MachineStates m ss ∧ __kayo_fn_written_states ss = .ok zs ∧
      ¬ KayoMap.getOr ms (__kayo_fn_ty_name m) [] ⊆ zs := by
  cases t
  case MachineStates m ss =>
    obtain ⟨xs, written⟩ := written_states_total ss
    simp only [__kayo_fn_type_states, KayoRes.kLift_eq, written, KayoRes.ok_bind] at h
    obtain ⟨rfl, proper⟩ := state_set_of_canonical h
    exact ⟨m, ss, rfl, written, proper⟩
  all_goals cases h

/-- A refinement that `type_states` reports never covers every state of its machine. -/
theorem type_states_canonical {ms : States} {t : KType} {zs : List String}
    (h : __kayo_fn_type_states ms t = .ok (some zs)) :
    ¬ KayoMap.getOr ms (__kayo_fn_ty_name (__kayo_fn_plain_machine t)) [] ⊆ zs := by
  obtain ⟨m, ss, rfl, _, proper⟩ := type_states_inv h
  exact proper

theorem type_states_ascending {ms : States} {t : KType} {s : Option (List String)}
    (h : __kayo_fn_type_states ms t = .ok s) : Canonical s := by
  rintro zs rfl
  obtain ⟨m, ss, rfl, written, _⟩ := type_states_inv h
  exact state_list_ascending written

theorem state_set_join_canonical {all : List String} {a b j : Option (List String)}
    (h : __kayo_fn_state_set_join all a b = .ok j) : Canonical j := by
  rintro zs rfl
  cases a with
  | none => cases h
  | some xs =>
    cases b with
    | none => cases h
    | some ys =>
      obtain ⟨us, listed⟩ : ∃ us, __kayo_fn_state_list (xs ++ ys) = .ok us := ⟨_, state_list_eq _⟩
      simp only [__kayo_fn_state_set_join, KayoRes.kLift_eq, list_kConcat, listed,
        KayoRes.ok_bind] at h
      obtain ⟨rfl, _⟩ := state_set_of_canonical h
      exact state_list_ascending listed

/-- Two types of one machine that refine each other carry the same state set. -/
theorem type_states_antisym {ms : States} {t u : KType} {a b : Option (List String)}
    (ta : __kayo_fn_type_states ms t = .ok a) (ub : __kayo_fn_type_states ms u = .ok b)
    (ab : __kayo_fn_state_set_sub a b = .ok true) (ba : __kayo_fn_state_set_sub b a = .ok true) :
    a = b :=
  state_set_antisym (type_states_ascending ta) (type_states_ascending ub) ab ba

/-- The join of two state sets is below every `type_states` bound of the same machine. -/
theorem state_set_join_least_of_type_states {ms : States} {t : KType}
    {a b c j : Option (List String)} (tc : __kayo_fn_type_states ms t = .ok c)
    (h : __kayo_fn_state_set_join
      (KayoMap.getOr ms (__kayo_fn_ty_name (__kayo_fn_plain_machine t)) []) a b = .ok j)
    (ac : __kayo_fn_state_set_sub a c = .ok true) (bc : __kayo_fn_state_set_sub b c = .ok true) :
    __kayo_fn_state_set_sub j c = .ok true :=
  state_set_join_least (fun _ e => type_states_canonical (e ▸ tc)) h ac bc

end Canonical

section Lists

variable {α β γ : Type} {R : α → β → Prop}

@[simp] theorem pointwise_nil_nil : Pointwise R [] [] ↔ True := ⟨fun _ => trivial, fun _ => .nil⟩

@[simp] theorem pointwise_nil_cons {b : β} {bs : List β} : Pointwise R [] (b :: bs) ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem pointwise_cons_nil {a : α} {as : List α} : Pointwise R (a :: as) [] ↔ False :=
  ⟨nofun, False.elim⟩

@[simp] theorem pointwise_cons_cons {a : α} {as : List α} {b : β} {bs : List β} :
    Pointwise R (a :: as) (b :: bs) ↔ R a b ∧ Pointwise R as bs :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .cons h.1 h.2⟩

theorem Pointwise.imp_mem {S : α → β → Prop} {as : List α} {bs : List β} (h : Pointwise R as bs)
    (f : ∀ a ∈ as, ∀ b, R a b → S a b) : Pointwise S as bs := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    exact .cons (f _ List.mem_cons_self _ r) (ih fun a m => f a (List.mem_cons_of_mem _ m))

theorem Pointwise.flip_mem {S : β → α → Prop} {as : List α} {bs : List β} (h : Pointwise R as bs)
    (f : ∀ a ∈ as, ∀ b, R a b → S b a) : Pointwise S bs as := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    exact .cons (f _ List.mem_cons_self _ r) (ih fun a m => f a (List.mem_cons_of_mem _ m))

theorem Pointwise.trans_mem {S : β → γ → Prop} {T : α → γ → Prop} {as : List α} {bs : List β}
    {cs : List γ} (h : Pointwise R as bs) (g : Pointwise S bs cs)
    (f : ∀ a ∈ as, ∀ b c, R a b → S b c → T a c) : Pointwise T as cs := by
  induction h generalizing cs with
  | nil => cases g; exact .nil
  | cons r _ ih =>
    cases g with
    | cons s g =>
      exact .cons (f _ List.mem_cons_self _ _ r s)
        (ih g fun a m => f a (List.mem_cons_of_mem _ m))

/-- The types a `KTypeList` denotes, whichever way its tail is written. -/
def tyArgs : KTypeList → List KType
  | .Nil => []
  | .Single a => [a]
  | .Cons a ts => a :: tyArgs ts

@[simp] theorem pointwise_nil_args {R : α → KType → Prop} (ts : KTypeList) :
    Pointwise R [] (tyArgs ts) ↔ __kayo_fn_ty_list_empty ts = true := by
  cases ts <;> simp [tyArgs, __kayo_fn_ty_list_empty]

@[simp] theorem pointwise_args_nil {R : KType → β → Prop} (ts : KTypeList) :
    Pointwise R (tyArgs ts) [] ↔ __kayo_fn_ty_list_empty ts = true := by
  cases ts <;> simp [tyArgs, __kayo_fn_ty_list_empty]

theorem empty_args (ts : KTypeList) : __kayo_fn_ty_list_empty ts = true ↔ tyArgs ts = [] := by
  cases ts <;> simp [tyArgs, __kayo_fn_ty_list_empty]

theorem both_ok (x y : KayoRes Bool) :
    (x >>= fun r => if r then y else .ok false) = .ok true ↔ x = .ok true ∧ y = .ok true := by
  cases x with
  | refused c => simp
  | ok r => cases r <;> simp

theorem ty_list_eq_iff : ∀ xs ys, __kayo_fn_ty_list_eq xs ys = .ok true ↔
    Pointwise (fun a b => __kayo_fn_ty_eq a b = .ok true) (tyArgs xs) (tyArgs ys)
  | .Nil, ys => by
    cases ys <;> simp [__kayo_fn_ty_list_eq, __kayo_fn_ty_list_empty, tyArgs]
  | .Single x, ys => by
    cases ys <;>
      simp [__kayo_fn_ty_list_eq, __kayo_fn_ty_list_next, __kayo_fn_ty_list_empty, tyArgs, both_ok]
  | .Cons x xr, ys => by
    cases ys with
    | Nil => simp [__kayo_fn_ty_list_eq, __kayo_fn_ty_list_next, tyArgs]
    | Single y =>
      simp [__kayo_fn_ty_list_eq, __kayo_fn_ty_list_next, tyArgs, both_ok, ty_list_eq_iff xr .Nil]
    | Cons y yr =>
      simp [__kayo_fn_ty_list_eq, __kayo_fn_ty_list_next, tyArgs, both_ok, ty_list_eq_iff xr yr]

theorem ty_list_sub_iff (ms : States) : ∀ xs ys, __kayo_fn_ty_list_sub ms xs ys = .ok true ↔
    Pointwise (fun a b => __kayo_fn_ty_sub ms a b = .ok true) (tyArgs xs) (tyArgs ys)
  | .Nil, ys => by
    cases ys <;> simp [__kayo_fn_ty_list_sub, __kayo_fn_ty_list_empty, tyArgs]
  | .Single x, ys => by
    cases ys <;>
      simp [__kayo_fn_ty_list_sub, __kayo_fn_ty_list_next, __kayo_fn_ty_list_empty, tyArgs, both_ok]
  | .Cons x xr, ys => by
    cases ys with
    | Nil => simp [__kayo_fn_ty_list_sub, __kayo_fn_ty_list_next, tyArgs]
    | Single y =>
      simp [__kayo_fn_ty_list_sub, __kayo_fn_ty_list_next, tyArgs, both_ok,
        ty_list_sub_iff ms xr .Nil]
    | Cons y yr =>
      simp [__kayo_fn_ty_list_sub, __kayo_fn_ty_list_next, tyArgs, both_ok,
        ty_list_sub_iff ms xr yr]

end Lists

section Identity

theorem str_cmp_eq {a b : String} (h : compare a b = .eq) : a = b :=
  Std.LawfulEqCmp.eq_of_compare h

theorem int_cmp_eq {a b : Int} (h : compare a b = .eq) : a = b :=
  Std.LawfulEqCmp.eq_of_compare h

/-- Types `ty_eq` compares by identity alone. -/
def Scalar : KType → Prop
  | .Unit | .Bool | .U8 | .U16 | .U32 | .U64 | .I64 | .U256 | .F32 | .F64 | .Int | .Str
  | .Bytes => True
  | _ => False

theorem scalar_beq {a b : KType} (scalar : Scalar a) (h : (a == b) = true) : b = a := by
  have h : __kayo_cmp_KType a b = .eq := by simpa [BEq.beq] using h
  cases a <;> first | exact scalar.elim | skip
  all_goals cases b <;> first | rfl | (exfalso; simp [__kayo_cmp_KType, __kayo_tag_KType] at h; done)

theorem named_beq {n : String} {b : KType} (h : (KType.Named n == b) = true) : b = .Named n := by
  have h : __kayo_cmp_KType (.Named n) b = .eq := by simpa [BEq.beq] using h
  cases b <;>
    first
    | exact congrArg KType.Named (str_cmp_eq h).symm
    | (exfalso; simp [__kayo_cmp_KType, __kayo_tag_KType] at h; done)

theorem cmp_list_eq {α : Type} [KayoCmp α] (ext : ∀ a b : α, KayoCmp.kCmp a b = .eq → a = b) :
    ∀ xs ys : List α, kayoCmpList xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: xs, b :: ys, h => by
    cases e : KayoCmp.kCmp a b <;> simp only [kayoCmpList, e] at h <;> first | cases h | skip
    rw [ext a b e, cmp_list_eq ext xs ys h]

theorem cmp_list_refl {α : Type} [KayoCmp α] (refl : ∀ a : α, KayoCmp.kCmp a a = .eq) :
    ∀ xs : List α, kayoCmpList xs xs = .eq
  | [] => rfl
  | a :: xs => by simp only [kayoCmpList, refl a, cmp_list_refl refl xs]

theorem term_cmp_eq (a b : String × Int) (h : KayoCmp.kCmp a b = .eq) : a = b := by
  obtain ⟨x, m⟩ := a
  obtain ⟨y, n⟩ := b
  have h : (match compare x y with | .eq => compare m n | o => o) = .eq := h
  cases e : compare x y <;> rw [e] at h <;> first | cases h | skip
  rw [str_cmp_eq e, int_cmp_eq h]

theorem term_cmp_refl (a : String × Int) : KayoCmp.kCmp a a = .eq := by
  obtain ⟨x, m⟩ := a
  show (match compare x x with | .eq => compare m m | o => o) = .eq
  rw [str_cmp_refl, int_cmp_refl]

theorem form_beq {x y : NatForm_m7tyforms} : (x == y) = true ↔ x = y := by
  obtain ⟨c, ts⟩ := x
  obtain ⟨d, us⟩ := y
  constructor
  · intro h
    have h : __kayo_cmp_NatForm_m7tyforms ⟨c, ts⟩ ⟨d, us⟩ = .eq := by simpa [BEq.beq] using h
    have h : (match compare c d with | .eq => kayoCmpList ts us | o => o) = .eq := h
    cases e : compare c d <;> rw [e] at h <;> first | cases h | skip
    rw [int_cmp_eq e, cmp_list_eq term_cmp_eq ts us h]
  · rintro ⟨⟩
    show ((match compare c c with | .eq => kayoCmpList ts ts | o => o) == Ordering.eq) = true
    rw [int_cmp_refl, cmp_list_refl term_cmp_refl]
    rfl

theorem nat_eq_iff {a b : KType} : __kayo_fn_nat_eq a b = .ok true ↔
    ∃ x, __kayo_fn_nat_form a = .ok (some x) ∧ __kayo_fn_nat_form b = .ok (some x) := by
  unfold __kayo_fn_nat_eq
  simp only [KayoRes.kLift_eq]
  cases __kayo_fn_nat_form a with
  | refused c => simp
  | ok oa =>
    cases __kayo_fn_nat_form b with
    | refused c => simp
    | ok ob => cases oa <;> cases ob <;> simp [form_beq] <;> exact eq_comm

theorem nat_eq_symm {a b : KType} (h : __kayo_fn_nat_eq a b = .ok true) :
    __kayo_fn_nat_eq b a = .ok true :=
  let ⟨x, ha, hb⟩ := nat_eq_iff.mp h
  nat_eq_iff.mpr ⟨x, hb, ha⟩

theorem nat_eq_trans {a b c : KType} (ab : __kayo_fn_nat_eq a b = .ok true)
    (bc : __kayo_fn_nat_eq b c = .ok true) : __kayo_fn_nat_eq a c = .ok true := by
  obtain ⟨x, ha, hb⟩ := nat_eq_iff.mp ab
  obtain ⟨y, hb', hc⟩ := nat_eq_iff.mp bc
  cases hb.symm.trans hb'
  exact nat_eq_iff.mpr ⟨x, ha, hc⟩

/-- `nat_form` reads only names and arithmetic. -/
theorem nat_form_shape {b : KType} {x : NatForm_m7tyforms}
    (h : __kayo_fn_nat_form b = .ok (some x)) :
    (∃ n, b = .Named n) ∨ __kayo_fn_is_nat_type b = true := by
  cases b <;> first | exact .inl ⟨_, rfl⟩ | exact .inr rfl | cases h

theorem nat_eq_shape {a b : KType} (h : __kayo_fn_nat_eq a b = .ok true) :
    (∃ n, b = .Named n) ∨ __kayo_fn_is_nat_type b = true :=
  let ⟨_, _, hb⟩ := nat_eq_iff.mp h
  nat_form_shape hb

theorem nat_eq_named {n m : String} (h : __kayo_fn_nat_eq (.Named n) (.Named m) = .ok true) :
    n = m := by
  obtain ⟨x, hn, hm⟩ := nat_eq_iff.mp h
  have hn : KayoRes.ok (some (__kayo_fn_nat_var n)) = .ok (some x) := hn
  have hm : KayoRes.ok (some (__kayo_fn_nat_var m)) = .ok (some x) := hm
  cases hn
  have terms : [(m, (1 : Int))] = [(n, (1 : Int))] :=
    congrArg NatForm_m7tyforms.terms (Option.some.inj (KayoRes.ok.inj hm))
  cases terms
  rfl

theorem ty_eq_generic {n : String} {xs : KTypeList} {b : KType} :
    __kayo_fn_ty_eq (.Generic n xs) b = .ok true ↔
      ∃ ys, b = .Generic n ys ∧ __kayo_fn_ty_list_eq xs ys = .ok true := by
  constructor
  · intro h
    cases b <;> simp only [__kayo_fn_ty_eq] at h <;> first | cases h | skip
    rename_i m ys
    split at h
    · next e => exact ⟨ys, by rw [eq_of_beq e], h⟩
    · cases h
  · rintro ⟨ys, rfl, h⟩
    simpa [__kayo_fn_ty_eq] using h

theorem ty_eq_tuple {x : KType} {xs : KTypeList} {b : KType} :
    __kayo_fn_ty_eq (.Tuple x xs) b = .ok true ↔
      ∃ y ys, b = .Tuple y ys ∧ __kayo_fn_ty_eq x y = .ok true ∧
        __kayo_fn_ty_list_eq xs ys = .ok true := by
  constructor
  · intro h
    cases b <;> simp only [__kayo_fn_ty_eq] at h <;> first | cases h | skip
    exact ⟨_, _, rfl, (both_ok _ _).mp h⟩
  · rintro ⟨y, ys, rfl, h⟩
    simp only [__kayo_fn_ty_eq]
    exact (both_ok _ _).mpr h

theorem ty_eq_step {x b : KType} :
    __kayo_fn_ty_eq (.MachineStep x) b = .ok true ↔
      ∃ y, b = .MachineStep y ∧ __kayo_fn_ty_eq x y = .ok true := by
  constructor
  · intro h
    cases b <;> simp only [__kayo_fn_ty_eq] at h <;> first | cases h | skip
    exact ⟨_, rfl, h⟩
  · rintro ⟨y, rfl, h⟩
    simpa [__kayo_fn_ty_eq] using h

theorem ty_eq_tapes {x b : KType} :
    __kayo_fn_ty_eq (.MachineTapes x) b = .ok true ↔
      ∃ y, b = .MachineTapes y ∧ __kayo_fn_ty_eq x y = .ok true := by
  constructor
  · intro h
    cases b <;> simp only [__kayo_fn_ty_eq] at h <;> first | cases h | skip
    exact ⟨_, rfl, h⟩
  · rintro ⟨y, rfl, h⟩
    simpa [__kayo_fn_ty_eq] using h

theorem written_same (ss ts : KIdList) :
    (do
      let a ← __kayo_fn_written_states ss
      let b ← __kayo_fn_written_states ts
      (pure (a == b) : KayoRes Bool)) = .ok true ↔
      __kayo_fn_written_states ss = __kayo_fn_written_states ts := by
  obtain ⟨us, hs⟩ := written_states_total ss
  obtain ⟨vs, ht⟩ := written_states_total ts
  simp [hs, ht]

theorem ty_eq_states {x : KType} {ss : KIdList} {b : KType} :
    __kayo_fn_ty_eq (.MachineStates x ss) b = .ok true ↔
      ∃ y ts, b = .MachineStates y ts ∧ __kayo_fn_ty_eq x y = .ok true ∧
        __kayo_fn_written_states ss = __kayo_fn_written_states ts := by
  constructor
  · intro h
    cases b <;> simp only [__kayo_fn_ty_eq] at h <;> first | cases h | skip
    obtain ⟨hx, hw⟩ := (both_ok _ _).mp h
    exact ⟨_, _, rfl, hx, (written_same _ _).mp hw⟩
  · rintro ⟨y, ts, rfl, hx, hw⟩
    simp only [__kayo_fn_ty_eq]
    exact (both_ok _ _).mpr ⟨hx, (written_same _ _).mpr hw⟩

theorem ty_eq_scalar {a b : KType} (scalar : Scalar a) :
    __kayo_fn_ty_eq a b = .ok true ↔ b = a := by
  constructor
  · intro h
    refine scalar_beq scalar ?_
    cases a <;> first | exact scalar.elim | exact KayoRes.ok.inj h
  · rintro rfl
    cases b <;> first | exact scalar.elim | rfl

theorem ty_eq_named {n : String} {b : KType} :
    __kayo_fn_ty_eq (.Named n) b = .ok true ↔
      b = .Named n ∨ (__kayo_fn_is_nat_type b = true ∧ __kayo_fn_nat_eq (.Named n) b = .ok true) := by
  simp only [__kayo_fn_ty_eq, KayoRes.kLift_eq]
  constructor
  · intro h
    split at h
    · next e => exact .inl (named_beq e)
    · split at h
      · next nat => exact .inr ⟨nat, h⟩
      · cases h
  · rintro (rfl | ⟨nat, h⟩)
    · simp only [type_beq_refl, ↓reduceIte]
      rfl
    · split
      · rfl
      · exact h

theorem ty_eq_of_nat {a : KType} (nat : __kayo_fn_is_nat_type a = true) (b : KType) :
    __kayo_fn_ty_eq a b = __kayo_fn_nat_eq a b := by
  cases a <;> first | rfl | cases nat

/-- Induction over a type and the types its argument lists denote. -/
theorem ty_induct {P : KType → Prop}
    (tuple : ∀ x xs, P x → (∀ a ∈ tyArgs xs, P a) → P (.Tuple x xs))
    (generic : ∀ n xs, (∀ a ∈ tyArgs xs, P a) → P (.Generic n xs))
    (step : ∀ a, P a → P (.MachineStep a))
    (tapes : ∀ a, P a → P (.MachineTapes a))
    (states : ∀ a ss, P a → P (.MachineStates a ss))
    (named : ∀ n, P (.Named n))
    (nat : ∀ a, __kayo_fn_is_nat_type a = true → P a)
    (scalar : ∀ a, Scalar a → P a) (a : KType) : P a :=
  go a
where
  go : (a : KType) → P a
    | .Tuple x xs => tuple x xs (go x) (args xs)
    | .Generic n xs => generic n xs (args xs)
    | .MachineStep a => step a (go a)
    | .MachineTapes a => tapes a (go a)
    | .MachineStates a ss => states a ss (go a)
    | .Named n => named n
    | .NatLit n => nat (.NatLit n) rfl
    | .NatAdd a b => nat (.NatAdd a b) rfl
    | .NatSub a b => nat (.NatSub a b) rfl
    | .NatMul a b => nat (.NatMul a b) rfl
    | .Unit => scalar .Unit trivial
    | .Bool => scalar .Bool trivial
    | .U8 => scalar .U8 trivial
    | .U16 => scalar .U16 trivial
    | .U32 => scalar .U32 trivial
    | .U64 => scalar .U64 trivial
    | .I64 => scalar .I64 trivial
    | .U256 => scalar .U256 trivial
    | .F32 => scalar .F32 trivial
    | .F64 => scalar .F64 trivial
    | .Int => scalar .Int trivial
    | .Str => scalar .Str trivial
    | .Bytes => scalar .Bytes trivial
  args : (xs : KTypeList) → ∀ a ∈ tyArgs xs, P a
    | .Nil => fun _ h => nomatch h
    | .Single a => fun _ h => List.mem_singleton.mp h ▸ go a
    | .Cons a ts => fun b h => (List.mem_cons.mp h).elim (fun e => e ▸ go a) (args ts b)

theorem ty_eq_symm : ∀ a b : KType, __kayo_fn_ty_eq a b = .ok true →
    __kayo_fn_ty_eq b a = .ok true := by
  refine ty_induct ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x xs ihx ih b h
    obtain ⟨y, ys, rfl, hx, hl⟩ := ty_eq_tuple.mp h
    exact ty_eq_tuple.mpr ⟨x, xs, rfl, ihx y hx,
      (ty_list_eq_iff _ _).mpr (((ty_list_eq_iff _ _).mp hl).flip_mem ih)⟩
  · intro n xs ih b h
    obtain ⟨ys, rfl, hl⟩ := ty_eq_generic.mp h
    exact ty_eq_generic.mpr ⟨xs, rfl,
      (ty_list_eq_iff _ _).mpr (((ty_list_eq_iff _ _).mp hl).flip_mem ih)⟩
  · intro x ih b h
    obtain ⟨y, rfl, hx⟩ := ty_eq_step.mp h
    exact ty_eq_step.mpr ⟨x, rfl, ih y hx⟩
  · intro x ih b h
    obtain ⟨y, rfl, hx⟩ := ty_eq_tapes.mp h
    exact ty_eq_tapes.mpr ⟨x, rfl, ih y hx⟩
  · intro x ss ih b h
    obtain ⟨y, ts, rfl, hx, hw⟩ := ty_eq_states.mp h
    exact ty_eq_states.mpr ⟨x, ss, rfl, ih y hx, hw.symm⟩
  · intro n b h
    rcases ty_eq_named.mp h with rfl | ⟨nat, e⟩
    · exact h
    · rw [ty_eq_of_nat nat]
      exact nat_eq_symm e
  · intro a nat b h
    rw [ty_eq_of_nat nat] at h
    rcases nat_eq_shape h with ⟨m, rfl⟩ | nb
    · exact ty_eq_named.mpr (.inr ⟨nat, nat_eq_symm h⟩)
    · rw [ty_eq_of_nat nb]
      exact nat_eq_symm h
  · intro a scalar b h
    cases (ty_eq_scalar scalar).mp h
    exact h

theorem ty_eq_trans : ∀ a b c : KType, __kayo_fn_ty_eq a b = .ok true →
    __kayo_fn_ty_eq b c = .ok true → __kayo_fn_ty_eq a c = .ok true := by
  refine ty_induct ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x xs ihx ih b c ab bc
    obtain ⟨y, ys, rfl, hx, hl⟩ := ty_eq_tuple.mp ab
    obtain ⟨z, zs, rfl, hy, hm⟩ := ty_eq_tuple.mp bc
    exact ty_eq_tuple.mpr ⟨z, zs, rfl, ihx y z hx hy, (ty_list_eq_iff _ _).mpr
      (((ty_list_eq_iff _ _).mp hl).trans_mem ((ty_list_eq_iff _ _).mp hm) ih)⟩
  · intro n xs ih b c ab bc
    obtain ⟨ys, rfl, hl⟩ := ty_eq_generic.mp ab
    obtain ⟨zs, rfl, hm⟩ := ty_eq_generic.mp bc
    exact ty_eq_generic.mpr ⟨zs, rfl, (ty_list_eq_iff _ _).mpr
      (((ty_list_eq_iff _ _).mp hl).trans_mem ((ty_list_eq_iff _ _).mp hm) ih)⟩
  · intro x ih b c ab bc
    obtain ⟨y, rfl, hx⟩ := ty_eq_step.mp ab
    obtain ⟨z, rfl, hy⟩ := ty_eq_step.mp bc
    exact ty_eq_step.mpr ⟨z, rfl, ih y z hx hy⟩
  · intro x ih b c ab bc
    obtain ⟨y, rfl, hx⟩ := ty_eq_tapes.mp ab
    obtain ⟨z, rfl, hy⟩ := ty_eq_tapes.mp bc
    exact ty_eq_tapes.mpr ⟨z, rfl, ih y z hx hy⟩
  · intro x ss ih b c ab bc
    obtain ⟨y, ts, rfl, hx, hw⟩ := ty_eq_states.mp ab
    obtain ⟨z, us, rfl, hy, hv⟩ := ty_eq_states.mp bc
    exact ty_eq_states.mpr ⟨z, us, rfl, ih y z hx hy, hw.trans hv⟩
  · intro n b c ab bc
    rcases ty_eq_named.mp ab with rfl | ⟨nb, e⟩
    · exact bc
    · rw [ty_eq_of_nat nb] at bc
      have ac := nat_eq_trans e bc
      rcases nat_eq_shape bc with ⟨m, rfl⟩ | nc
      · cases nat_eq_named ac
        exact ty_eq_named.mpr (.inl rfl)
      · exact ty_eq_named.mpr (.inr ⟨nc, ac⟩)
  · intro a nat b c ab bc
    rw [ty_eq_of_nat nat] at ab ⊢
    rcases nat_eq_shape ab with ⟨m, rfl⟩ | nb
    · rcases ty_eq_named.mp bc with rfl | ⟨_, e⟩
      · exact ab
      · exact nat_eq_trans ab e
    · rw [ty_eq_of_nat nb] at bc
      exact nat_eq_trans ab bc
  · intro a scalar b c ab bc
    cases (ty_eq_scalar scalar).mp ab
    exact bc

/-- Every type that `ty_eq` relates to another is `ty_eq` to itself. -/
theorem ty_eq_refl_left {a b : KType} (h : __kayo_fn_ty_eq a b = .ok true) :
    __kayo_fn_ty_eq a a = .ok true :=
  ty_eq_trans a b a h (ty_eq_symm a b h)

theorem ty_eq_refl_right {a b : KType} (h : __kayo_fn_ty_eq a b = .ok true) :
    __kayo_fn_ty_eq b b = .ok true :=
  ty_eq_trans b a b (ty_eq_symm a b h) h

theorem ty_list_eq_symm {xs ys : KTypeList} (h : __kayo_fn_ty_list_eq xs ys = .ok true) :
    __kayo_fn_ty_list_eq ys xs = .ok true :=
  (ty_list_eq_iff _ _).mpr (((ty_list_eq_iff _ _).mp h).flip_mem fun a _ => ty_eq_symm a)

theorem ty_list_eq_trans {xs ys zs : KTypeList} (h : __kayo_fn_ty_list_eq xs ys = .ok true)
    (g : __kayo_fn_ty_list_eq ys zs = .ok true) : __kayo_fn_ty_list_eq xs zs = .ok true :=
  (ty_list_eq_iff _ _).mpr
    (((ty_list_eq_iff _ _).mp h).trans_mem ((ty_list_eq_iff _ _).mp g) fun a _ => ty_eq_trans a)

end Identity

section WellFormed

/-- The built-in containers, whose arguments are the types of the values they hold. -/
def container (n : String) : Bool :=
  n == "Option" || n == "List" || n == "Result" || n == "Trace" || n == "Map" || n == "Set"

/-- A declared name, alone or applied: the only types a state refinement can sit on. -/
def Nominal : KType → Prop
  | .Named _ => True
  | .Generic n _ => container n = false
  | _ => False

mutual
/-- A type a value can have: no type-level arithmetic in a value position, `Map` applied to a key
and a value, and state refinements only on nominal types. -/
def WfTy : KType → Prop
  | .NatLit _ | .NatAdd _ _ | .NatSub _ _ | .NatMul _ _ => False
  | .Tuple a ts => WfTy a ∧ WfTys ts
  | .Generic n ts =>
    (container n = true → WfTys ts) ∧ (n = "Map" → ∃ k v, ts = .Cons k (.Single v))
  | .MachineStates m _ => Nominal m
  | .MachineStep m => WfTy m
  | _ => True
def WfTys : KTypeList → Prop
  | .Nil => True
  | .Single a => WfTy a
  | .Cons a ts => WfTy a ∧ WfTys ts
end

theorem wfTys_iff : ∀ ts, WfTys ts ↔ ∀ a ∈ tyArgs ts, WfTy a
  | .Nil => by simp [WfTys, tyArgs]
  | .Single a => by simp [WfTys, tyArgs]
  | .Cons a ts => by simp [WfTys, tyArgs, wfTys_iff ts]

theorem covariant_cases {n : String} (h : __kayo_fn_covariant n = true) :
    n = "Option" ∨ n = "List" ∨ n = "Result" ∨ n = "Trace" := by
  unfold __kayo_fn_covariant at h
  split at h <;> simp_all

theorem covariant_container {n : String} (h : __kayo_fn_covariant n = true) :
    container n = true := by
  rcases covariant_cases h with rfl | rfl | rfl | rfl <;> decide

theorem covariant_not_map {n : String} (h : __kayo_fn_covariant n = true) : n ≠ "Map" := by
  rcases covariant_cases h with rfl | rfl | rfl | rfl <;> decide

theorem nominal_not_covariant {n : String} (h : container n = false) :
    __kayo_fn_covariant n = false ∧ n ≠ "Map" := by
  refine ⟨?_, ?_⟩
  · cases c : __kayo_fn_covariant n
    · rfl
    · rw [covariant_container c] at h
      cases h
  · rintro rfl
    cases h

theorem Pointwise.and_right {α β : Type} {R : α → β → Prop} {Q : β → Prop} {as : List α}
    {bs : List β} (h : Pointwise R as bs) (q : ∀ b ∈ bs, Q b) :
    Pointwise (fun a b => R a b ∧ Q b) as bs := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    exact .cons ⟨r, q _ List.mem_cons_self⟩ (ih fun b m => q b (List.mem_cons_of_mem _ m))

end WellFormed

section Subtyping

variable {ms : States}

theorem flat_sub_iff {a b : KType} : __kayo_fn_ty_flat_sub ms a b = .ok true ↔
    __kayo_fn_ty_eq (__kayo_fn_plain_machine a) (__kayo_fn_plain_machine b) = .ok true ∧
      ∃ sa sb, __kayo_fn_type_states ms a = .ok sa ∧ __kayo_fn_type_states ms b = .ok sb ∧
        __kayo_fn_state_set_sub sa sb = .ok true := by
  obtain ⟨sa, ha⟩ := type_states_total ms a
  obtain ⟨sb, hb⟩ := type_states_total ms b
  unfold __kayo_fn_ty_flat_sub
  simp only [KayoRes.kLift_eq, ha, hb, KayoRes.ok_bind, KayoRes.pure_eq_ok, both_ok]
  constructor
  · rintro ⟨e, s⟩
    exact ⟨e, sa, sb, rfl, rfl, s⟩
  · rintro ⟨e, sa', sb', ea, eb, s⟩
    cases ea
    cases eb
    exact ⟨e, s⟩

theorem flat_sub_trans {a b c : KType} (ab : __kayo_fn_ty_flat_sub ms a b = .ok true)
    (bc : __kayo_fn_ty_flat_sub ms b c = .ok true) : __kayo_fn_ty_flat_sub ms a c = .ok true := by
  obtain ⟨e1, sa, sb, ha, hb, s1⟩ := flat_sub_iff.mp ab
  obtain ⟨e2, sb', sc, hb', hc, s2⟩ := flat_sub_iff.mp bc
  cases hb.symm.trans hb'
  exact flat_sub_iff.mpr ⟨ty_eq_trans _ _ _ e1 e2, sa, sc, ha, hc, state_set_sub_trans s1 s2⟩

/-- Types that `ty_sub` compares by `ty_flat_sub`. -/
def Invariant : KType → Prop
  | .Tuple _ _ => False
  | .Generic n _ => __kayo_fn_covariant n = false ∧ n ≠ "Map"
  | _ => True

theorem ty_sub_unshaped {n : String} {xs : KTypeList} {b : KType}
    (unshaped : ∀ k v, n = "Map" → xs = .Cons k (.Single v) → False)
    (cov : __kayo_fn_covariant n = false) :
    __kayo_fn_ty_sub ms (.Generic n xs) b = .ok true ↔
      __kayo_fn_ty_flat_sub ms (.Generic n xs) b = .ok true := by
  by_cases g : ∃ m ys, b = .Generic m ys
  · obtain ⟨m, ys, rfl⟩ := g
    rw [__kayo_fn_ty_sub.eq_5 _ _ _ _ _ unshaped, flat_sub_iff]
    simp only [cov, KayoRes.kLift_eq, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      split at h
      · next e =>
        cases eq_of_beq e
        exact ⟨ty_eq_generic.mpr ⟨ys, rfl, h⟩, none, none, rfl, rfl, rfl⟩
      · cases h
    · rintro ⟨e, -⟩
      obtain ⟨ys', eq, hl⟩ := ty_eq_generic.mp e
      cases eq
      simpa using hl
  · rw [__kayo_fn_ty_sub.eq_6 _ _ _ _ unshaped (fun m ys e => g ⟨m, ys, e⟩)]
    exact Iff.rfl

theorem ty_sub_invariant {a b : KType} (inv : Invariant a) :
    __kayo_fn_ty_sub ms a b = .ok true ↔ __kayo_fn_ty_flat_sub ms a b = .ok true := by
  cases a
  case Tuple => exact inv.elim
  case Generic n xs => exact ty_sub_unshaped (fun _ _ e _ => inv.2 e) inv.1
  all_goals exact Iff.rfl

theorem plain_generic {a : KType} {n : String} {xs : KTypeList}
    (h : __kayo_fn_plain_machine a = .Generic n xs) :
    a = .Generic n xs ∨ ∃ ss, a = .MachineStates (.Generic n xs) ss := by
  cases a
  case MachineStates m ss =>
    cases (show m = _ from h)
    exact .inr ⟨ss, rfl⟩
  case Generic => exact .inl h
  all_goals cases h

theorem plain_tuple {a x : KType} {xs : KTypeList}
    (h : __kayo_fn_plain_machine a = .Tuple x xs) :
    a = .Tuple x xs ∨ ∃ ss, a = .MachineStates (.Tuple x xs) ss := by
  cases a
  case MachineStates m ss =>
    cases (show m = _ from h)
    exact .inr ⟨ss, rfl⟩
  case Tuple => exact .inl h
  all_goals cases h

theorem invariant_right {a b : KType} (wa : WfTy a) (ia : Invariant a)
    (e : __kayo_fn_ty_eq (__kayo_fn_plain_machine a) (__kayo_fn_plain_machine b) = .ok true) :
    Invariant b := by
  cases b
  case Tuple y ys =>
    obtain ⟨x, xs, pa, -⟩ := ty_eq_tuple.mp (ty_eq_symm _ _ e)
    rcases plain_tuple pa with rfl | ⟨ss, rfl⟩
    · exact ia
    · exact wa
  case Generic m ys =>
    obtain ⟨xs, pa, -⟩ := ty_eq_generic.mp (ty_eq_symm _ _ e)
    rcases plain_generic pa with rfl | ⟨ss, rfl⟩
    · exact ia
    · exact nominal_not_covariant wa
  all_goals trivial

theorem ty_sub_trans_invariant {a b c : KType} (wa : WfTy a) (ia : Invariant a)
    (ab : __kayo_fn_ty_sub ms a b = .ok true) (bc : __kayo_fn_ty_sub ms b c = .ok true) :
    __kayo_fn_ty_sub ms a c = .ok true := by
  have fab := (ty_sub_invariant ia).mp ab
  have ib := invariant_right wa ia (flat_sub_iff.mp fab).1
  exact (ty_sub_invariant ia).mpr (flat_sub_trans fab ((ty_sub_invariant ib).mp bc))

theorem ty_sub_tuple {x : KType} {xs : KTypeList} {b : KType} :
    __kayo_fn_ty_sub ms (.Tuple x xs) b = .ok true ↔
      ∃ y ys, b = .Tuple y ys ∧ __kayo_fn_ty_sub ms x y = .ok true ∧
        __kayo_fn_ty_list_sub ms xs ys = .ok true := by
  constructor
  · intro h
    cases b <;> simp only [__kayo_fn_ty_sub] at h <;> first | cases h | skip
    exact ⟨_, _, rfl, (both_ok _ _).mp h⟩
  · rintro ⟨y, ys, rfl, h⟩
    simp only [__kayo_fn_ty_sub]
    exact (both_ok _ _).mpr h

theorem ty_sub_map {k v b : KType} :
    __kayo_fn_ty_sub ms (.Generic "Map" (.Cons k (.Single v))) b = .ok true ↔
      ∃ j w, b = .Generic "Map" (.Cons j (.Single w)) ∧ __kayo_fn_ty_eq k j = .ok true ∧
        __kayo_fn_ty_sub ms v w = .ok true := by
  constructor
  · intro h
    by_cases g : ∃ j w, b = .Generic "Map" (.Cons j (.Single w))
    · obtain ⟨j, w, rfl⟩ := g
      rw [__kayo_fn_ty_sub.eq_3] at h
      exact ⟨j, w, rfl, (both_ok _ _).mp h⟩
    · rw [__kayo_fn_ty_sub.eq_4 _ _ _ _ (fun j w e => g ⟨j, w, e⟩)] at h
      cases h
  · rintro ⟨j, w, rfl, h⟩
    rw [__kayo_fn_ty_sub.eq_3]
    exact (both_ok _ _).mpr h

theorem ty_sub_covariant {n : String} {xs : KTypeList} {b : KType}
    (cov : __kayo_fn_covariant n = true) :
    __kayo_fn_ty_sub ms (.Generic n xs) b = .ok true ↔
      (∃ ys, b = .Generic n ys ∧ __kayo_fn_ty_list_sub ms xs ys = .ok true) ∨
        ((∀ m ys, b ≠ .Generic m ys) ∧
          __kayo_fn_ty_flat_sub ms (.Generic n xs) b = .ok true) := by
  have hn := covariant_not_map cov
  by_cases g : ∃ m ys, b = .Generic m ys
  · obtain ⟨m, ys, rfl⟩ := g
    rw [__kayo_fn_ty_sub.eq_5 _ _ _ _ _ (fun _ _ e _ => hn e)]
    simp only [cov, ↓reduceIte, KayoRes.kLift_eq]
    constructor
    · intro h
      split at h
      · next e =>
        cases eq_of_beq e
        exact .inl ⟨ys, rfl, h⟩
      · cases h
    · rintro (⟨ys', e, h⟩ | ⟨ne, -⟩)
      · cases e
        simpa using h
      · exact absurd rfl (ne m ys)
  · rw [__kayo_fn_ty_sub.eq_6 _ _ _ _ (fun _ _ e _ => hn e) (fun m ys e => g ⟨m, ys, e⟩)]
    constructor
    · intro h
      exact .inr ⟨fun m ys e => g ⟨m, ys, e⟩, h⟩
    · rintro (⟨ys, e, -⟩ | ⟨-, h⟩)
      · exact absurd ⟨n, ys, e⟩ g
      · exact h

/-- Below a covariant container sits only the same container, once refinements are nominal. -/
theorem covariant_target {n : String} {xs : KTypeList} {b : KType}
    (cov : __kayo_fn_covariant n = true) (wb : WfTy b)
    (h : __kayo_fn_ty_sub ms (.Generic n xs) b = .ok true) :
    ∃ ys, b = .Generic n ys ∧ __kayo_fn_ty_list_sub ms xs ys = .ok true := by
  rcases (ty_sub_covariant cov).mp h with done | ⟨ne, flat⟩
  · exact done
  · obtain ⟨ys, pb, -⟩ := ty_eq_generic.mp (flat_sub_iff.mp flat).1
    rcases plain_generic pb with rfl | ⟨ss, rfl⟩
    · exact absurd rfl (ne n ys)
    · have inside : container n = false := wb
      rw [covariant_container cov] at inside
      cases inside

theorem ty_list_sub_trans_of {xs ys zs : KTypeList}
    (ih : ∀ a ∈ tyArgs xs, ∀ b c, WfTy a → WfTy b → WfTy c →
      __kayo_fn_ty_sub ms a b = .ok true → __kayo_fn_ty_sub ms b c = .ok true →
      __kayo_fn_ty_sub ms a c = .ok true)
    (wx : WfTys xs) (wy : WfTys ys) (wz : WfTys zs)
    (h : __kayo_fn_ty_list_sub ms xs ys = .ok true)
    (g : __kayo_fn_ty_list_sub ms ys zs = .ok true) :
    __kayo_fn_ty_list_sub ms xs zs = .ok true := by
  have p := ((ty_list_sub_iff ms _ _).mp h).and_right ((wfTys_iff ys).mp wy)
  have q := ((ty_list_sub_iff ms _ _).mp g).and_right ((wfTys_iff zs).mp wz)
  exact (ty_list_sub_iff ms _ _).mpr (p.trans_mem q fun a ha b c r s =>
    ih a ha b c ((wfTys_iff xs).mp wx a ha) r.2 s.2 r.1 s.1)

theorem ty_sub_trans_all (ms : States) : ∀ a b c : KType, WfTy a → WfTy b → WfTy c →
    __kayo_fn_ty_sub ms a b = .ok true → __kayo_fn_ty_sub ms b c = .ok true →
    __kayo_fn_ty_sub ms a c = .ok true := by
  refine ty_induct ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x xs ihx ih b c wa wb wc ab bc
    obtain ⟨y, ys, rfl, hx, hl⟩ := ty_sub_tuple.mp ab
    obtain ⟨z, zs, rfl, hy, hm⟩ := ty_sub_tuple.mp bc
    exact ty_sub_tuple.mpr ⟨z, zs, rfl, ihx y z wa.1 wb.1 wc.1 hx hy,
      ty_list_sub_trans_of ih wa.2 wb.2 wc.2 hl hm⟩
  · intro n xs ih b c wa wb wc ab bc
    by_cases cov : __kayo_fn_covariant n = true
    · obtain ⟨ys, rfl, hl⟩ := covariant_target cov wb ab
      obtain ⟨zs, rfl, hm⟩ := covariant_target cov wc bc
      have inside := covariant_container cov
      exact (ty_sub_covariant cov).mpr (.inl ⟨zs, rfl,
        ty_list_sub_trans_of ih (wa.1 inside) (wb.1 inside) (wc.1 inside) hl hm⟩)
    · by_cases hn : n = "Map"
      · subst hn
        obtain ⟨k, v, rfl⟩ := wa.2 rfl
        obtain ⟨j, w, rfl, hk, hv⟩ := ty_sub_map.mp ab
        obtain ⟨l, u, rfl, hj, hw⟩ := ty_sub_map.mp bc
        exact ty_sub_map.mpr ⟨l, u, rfl, ty_eq_trans _ _ _ hk hj,
          ih v (by simp [tyArgs]) w u (wa.1 rfl).2 (wb.1 rfl).2 (wc.1 rfl).2 hv hw⟩
      · exact ty_sub_trans_invariant wa ⟨by simpa using cov, hn⟩ ab bc
  · intro a _ b c wa _ _ ab bc
    exact ty_sub_trans_invariant wa trivial ab bc
  · intro a _ b c wa _ _ ab bc
    exact ty_sub_trans_invariant wa trivial ab bc
  · intro a ss _ b c wa _ _ ab bc
    exact ty_sub_trans_invariant wa trivial ab bc
  · intro n b c wa _ _ ab bc
    exact ty_sub_trans_invariant wa trivial ab bc
  · intro a nat b c wa
    cases a <;> first | exact wa.elim | cases nat
  · intro a scalar b c wa _ _ ab bc
    refine ty_sub_trans_invariant wa ?_ ab bc
    cases a <;> first | exact scalar.elim | trivial

/-- `ty_sub` is transitive on well-formed types. -/
theorem ty_sub_trans {a b c : KType} (wa : WfTy a) (wb : WfTy b) (wc : WfTy c)
    (ab : __kayo_fn_ty_sub ms a b = .ok true) (bc : __kayo_fn_ty_sub ms b c = .ok true) :
    __kayo_fn_ty_sub ms a c = .ok true :=
  ty_sub_trans_all ms a b c wa wb wc ab bc

theorem ty_list_sub_trans {xs ys zs : KTypeList} (wx : WfTys xs) (wy : WfTys ys) (wz : WfTys zs)
    (h : __kayo_fn_ty_list_sub ms xs ys = .ok true)
    (g : __kayo_fn_ty_list_sub ms ys zs = .ok true) :
    __kayo_fn_ty_list_sub ms xs zs = .ok true :=
  ty_list_sub_trans_of (fun a _ b c => ty_sub_trans_all ms a b c) wx wy wz h g

end Subtyping

namespace Witness

def conn : States := KayoMap.empty.insert "Conn" ["Closed", "Open"]

def openConn : KType := .MachineStates (.Named "Conn") (.Single "Open")

def someOpen : KType := .Generic "Option" (.Single openConn)

def someConn : KType := .Generic "Option" (.Single (.Named "Conn"))

def refinedOption : KType := .MachineStates someConn .Nil

/-- Without `WfTy`, `ty_sub` is not transitive:
a refinement written on a container compares the container arguments by `ty_eq`. -/
example : __kayo_fn_ty_sub conn someOpen someConn = .ok true ∧
    __kayo_fn_ty_sub conn someConn refinedOption = .ok true ∧
    __kayo_fn_ty_sub conn someOpen refinedOption = .ok false := ⟨rfl, rfl, rfl⟩

example : ¬ WfTy refinedOption := fun h => by
  have h : container "Option" = false := h
  revert h
  decide

end Witness

section Options

variable {α β : Type}

theorem finish_opt_some {x : KayoOpt (Option α)} {v : α} :
    kayoFinishOpt x = .ok (some v) ↔ x = .ok (some v) := by
  cases x with
  | ok u => exact ⟨fun h => congrArg KayoOpt.ok (KayoRes.ok.inj h),
      fun h => congrArg KayoRes.ok (KayoOpt.ok.inj h)⟩
  | propNone => exact ⟨nofun, nofun⟩
  | refused c => exact ⟨nofun, nofun⟩

theorem opt_bind_ok {x : KayoOpt α} {f : α → KayoOpt β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, ha, h⟩ => KayoOpt.ok.inj ha ▸ h⟩
  | propNone => exact ⟨nofun, nofun⟩
  | refused c => exact ⟨nofun, nofun⟩

theorem opt_lift_ok {r : KayoRes α} {a : α} :
    (KayoLift.kLift r : KayoOpt α) = .ok a ↔ r = .ok a := by
  cases r with
  | ok v => exact ⟨fun h => congrArg KayoRes.ok (KayoOpt.ok.inj h),
      fun h => congrArg KayoOpt.ok (KayoRes.ok.inj h)⟩
  | refused c => exact ⟨nofun, nofun⟩

theorem opt_unwrapped {r : KayoRes (Option α)} {a : α} :
    (KayoLift.kLift r >>= kayoUnwrapOpt : KayoOpt α) = .ok a ↔ r = .ok (some a) := by
  constructor
  · intro h
    obtain ⟨o, lifted, unwrapped⟩ := opt_bind_ok.mp h
    cases o with
    | none => cases unwrapped
    | some v =>
      cases unwrapped
      exact opt_lift_ok.mp lifted
  · intro h
    rw [h]
    rfl

/-- Three lists that `R` relates at each position. -/
inductive Joined {α β γ : Type} (R : α → β → γ → Prop) : List α → List β → List γ → Prop
  | nil : Joined R [] [] []
  | cons {a b c as bs cs} : R a b c → Joined R as bs cs → Joined R (a :: as) (b :: bs) (c :: cs)

theorem Joined.bounds {α β γ : Type} {R : α → β → γ → Prop} {S : α → γ → Prop}
    {T : β → γ → Prop} {Q : γ → Prop} {as : List α} {bs : List β} {cs : List γ}
    (h : Joined R as bs cs) (f : ∀ a ∈ as, ∀ b ∈ bs, ∀ c, R a b c → S a c ∧ T b c ∧ Q c) :
    Pointwise S as cs ∧ Pointwise T bs cs ∧ ∀ c ∈ cs, Q c := by
  induction h with
  | nil => exact ⟨.nil, .nil, nofun⟩
  | cons r _ ih =>
    obtain ⟨s, t, q⟩ := f _ List.mem_cons_self _ List.mem_cons_self _ r
    obtain ⟨ss, ts, qs⟩ :=
      ih fun a ma b mb => f a (List.mem_cons_of_mem _ ma) b (List.mem_cons_of_mem _ mb)
    refine ⟨.cons s ss, .cons t ts, fun c mc => ?_⟩
    rcases List.mem_cons.mp mc with rfl | mc
    · exact q
    · exact qs c mc

theorem Joined.least {α β γ δ : Type} {R : α → β → γ → Prop} {S : α → δ → Prop}
    {T : β → δ → Prop} {U : γ → δ → Prop} {as : List α} {bs : List β} {cs : List γ}
    {ds : List δ} (h : Joined R as bs cs) (s : Pointwise S as ds) (t : Pointwise T bs ds)
    (f : ∀ a ∈ as, ∀ b ∈ bs, ∀ c, ∀ d ∈ ds, R a b c → S a d → T b d → U c d) :
    Pointwise U cs ds := by
  induction h generalizing ds with
  | nil => cases s; exact .nil
  | cons r _ ih =>
    cases s with
    | cons s ss =>
      cases t with
      | cons t ts =>
        exact .cons (f _ List.mem_cons_self _ List.mem_cons_self _ _ List.mem_cons_self r s t)
          (ih ss ts fun a ma b mb c d md => f a (List.mem_cons_of_mem _ ma) b
            (List.mem_cons_of_mem _ mb) c d (List.mem_cons_of_mem _ md))

end Options

section Joins

variable {ms : States}

theorem ty_list_join_inv : ∀ (xs ys js : KTypeList),
    __kayo_fn_ty_list_join ms xs ys = .ok (some js) →
    Joined (fun a b j => __kayo_fn_ty_join ms a b = .ok (some j)) (tyArgs xs) (tyArgs ys)
      (tyArgs js)
  | .Nil, ys, js, h => by
    rw [__kayo_fn_ty_list_join] at h
    have h := finish_opt_some.mp h
    split at h
    · next e =>
      cases h
      rw [(empty_args ys).mp e]
      exact .nil
    · cases h
  | .Single x, ys, js, h => by
    rw [__kayo_fn_ty_list_join] at h
    have h := finish_opt_some.mp h
    cases ys with
    | Nil => cases h
    | Single y =>
      obtain ⟨_, joined, e1⟩ := opt_bind_ok.mp h
      cases e1
      obtain ⟨j, inner, e2⟩ := opt_bind_ok.mp joined
      cases e2
      exact .cons (opt_unwrapped.mp inner) .nil
    | Cons y yr =>
      cases yr with
      | Nil =>
        obtain ⟨_, joined, e3⟩ := opt_bind_ok.mp h
        cases e3
        obtain ⟨j, inner, e4⟩ := opt_bind_ok.mp joined
        cases e4
        exact .cons (opt_unwrapped.mp inner) .nil
      | Single _ => cases h
      | Cons _ _ => cases h
  | .Cons x xr, ys, js, h => by
    rw [__kayo_fn_ty_list_join] at h
    have h := finish_opt_some.mp h
    cases ys with
    | Nil => cases h
    | Single y =>
      obtain ⟨_, joined, e5⟩ := opt_bind_ok.mp h
      cases e5
      obtain ⟨j, head, joined⟩ := opt_bind_ok.mp joined
      obtain ⟨jr, tail, e6⟩ := opt_bind_ok.mp joined
      cases e6
      exact .cons (opt_unwrapped.mp head) (ty_list_join_inv xr .Nil jr (opt_unwrapped.mp tail))
    | Cons y yr =>
      obtain ⟨_, joined, e7⟩ := opt_bind_ok.mp h
      cases e7
      obtain ⟨j, head, joined⟩ := opt_bind_ok.mp joined
      obtain ⟨jr, tail, e8⟩ := opt_bind_ok.mp joined
      cases e8
      exact .cons (opt_unwrapped.mp head) (ty_list_join_inv xr yr jr (opt_unwrapped.mp tail))

theorem finish_lift_some {α : Type} {r : KayoRes (Option α)} {v : α} :
    kayoFinishOpt (KayoLift.kLift r) = .ok (some v) ↔ r = .ok (some v) :=
  finish_opt_some.trans opt_lift_ok

theorem ty_name_plain (a : KType) :
    __kayo_fn_ty_name (__kayo_fn_plain_machine a) = __kayo_fn_ty_name a := by
  cases a <;> rfl

theorem nominal_wf {m : KType} (h : Nominal m) : WfTy m := by
  cases m <;> first | trivial | exact h.elim | skip
  rename_i n ts
  have h : container n = false := h
  refine ⟨fun c => ?_, fun e => ?_⟩
  · rw [h] at c
    cases c
  · subst e
    cases h

theorem nominal_invariant {m : KType} (h : Nominal m) : Invariant m := by
  cases m <;> first | trivial | exact h.elim | exact nominal_not_covariant h

theorem plain_wf {a : KType} (wa : WfTy a) : WfTy (__kayo_fn_plain_machine a) := by
  cases a <;> first | exact wa | exact nominal_wf wa

theorem plain_invariant {a : KType} (wa : WfTy a) (ia : Invariant a) :
    Invariant (__kayo_fn_plain_machine a) := by
  cases a <;> first | exact ia | exact nominal_invariant wa

theorem plain_plain {a : KType} (wa : WfTy a) :
    __kayo_fn_plain_machine (__kayo_fn_plain_machine a) = __kayo_fn_plain_machine a := by
  cases a <;> first | rfl | skip
  rename_i m ss
  cases m <;> first | rfl | exact False.elim wa

theorem type_states_plain {a : KType} (wa : WfTy a) :
    __kayo_fn_type_states ms (__kayo_fn_plain_machine a) = .ok none := by
  cases a <;> first | rfl | skip
  rename_i m ss
  cases m <;> first | rfl | exact False.elim wa

theorem state_ids_names : ∀ (zs : List String) (ids : KIdList),
    __kayo_fn_state_ids zs = .ok ids → __kayo_fn_state_names ids = zs
  | [], ids, h => by cases h; rfl
  | [s], ids, h => by cases h; rfl
  | s :: t :: rest, ids, h => by
    rw [__kayo_fn_state_ids] at h
    · obtain ⟨tail, listed, e⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
      cases e
      have named := state_ids_names (t :: rest) tail listed
      simp only [__kayo_fn_state_names, Id.run, pure, list_kConcat, List.cons_append,
        List.nil_append, List.cons.injEq, true_and]
      exact named
    · exact nofun

theorem state_list_fixed {zs : List String} (asc : Ascending zs) :
    __kayo_fn_state_list zs = .ok zs := by
  obtain ⟨us, listed, mem⟩ := state_list_spec zs
  rw [listed, ascending_ext (state_list_ascending listed) asc (fun k hk => (mem k).mp hk)
    fun k hk => (mem k).mpr hk]

theorem with_states_inv {a j : KType} {s : Option (List String)}
    (h : __kayo_fn_with_states a s = .ok j) :
    (s = none ∧ j = __kayo_fn_plain_machine a) ∨
      ∃ zs ids, s = some zs ∧ __kayo_fn_state_ids zs = .ok ids ∧
        j = .MachineStates (__kayo_fn_plain_machine a) ids := by
  cases s with
  | none =>
    cases h
    exact .inl ⟨rfl, rfl⟩
  | some zs =>
    simp only [__kayo_fn_with_states, KayoRes.kLift_eq] at h
    obtain ⟨ids, listed, e⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
    cases e
    exact .inr ⟨zs, ids, rfl, listed, rfl⟩

theorem state_set_join_proper {all zs : List String} {a b : Option (List String)}
    (h : __kayo_fn_state_set_join all a b = .ok (some zs)) :
    ¬ all ⊆ zs ∧ ∃ xs ys, a = some xs ∧ b = some ys := by
  cases a with
  | none => cases h
  | some xs =>
    cases b with
    | none => cases h
    | some ys =>
      obtain ⟨us, listed⟩ : ∃ us, __kayo_fn_state_list (xs ++ ys) = .ok us := ⟨_, state_list_eq _⟩
      simp only [__kayo_fn_state_set_join, KayoRes.kLift_eq, list_kConcat, listed,
        KayoRes.ok_bind] at h
      exact ⟨(state_set_of_canonical h).2, xs, ys, rfl, rfl⟩

/-- The type `ty_flat_join` builds carries exactly the joined state set. -/
theorem joined_states {a j : KType} {sa sb sj : Option (List String)} (wa : WfTy a)
    (ia : Invariant a) (ha : __kayo_fn_type_states ms a = .ok sa)
    (hj : __kayo_fn_state_set_join (KayoMap.getOr ms (__kayo_fn_ty_name a) []) sa sb = .ok sj)
    (hw : __kayo_fn_with_states a sj = .ok j) :
    __kayo_fn_type_states ms j = .ok sj ∧ WfTy j ∧ Invariant j ∧
      __kayo_fn_plain_machine j = __kayo_fn_plain_machine a := by
  rcases with_states_inv hw with ⟨rfl, rfl⟩ | ⟨zs, ids, rfl, listed, rfl⟩
  · exact ⟨type_states_plain wa, plain_wf wa, plain_invariant wa ia, plain_plain wa⟩
  · obtain ⟨proper, xs, ys, rfl, rfl⟩ := state_set_join_proper hj
    obtain ⟨m, ss, rfl, -, -⟩ := type_states_inv ha
    have asc : Ascending zs := state_set_join_canonical hj zs rfl
    refine ⟨?_, wa, trivial, rfl⟩
    have full : (List.all (KayoMap.getOr ms (__kayo_fn_ty_name m) []) fun x => decide (x ∈ zs)) =
        false := by
      cases c : (List.all (KayoMap.getOr ms (__kayo_fn_ty_name m) []) fun x => decide (x ∈ zs))
      · rfl
      · exact absurd (fun k hk => of_decide_eq_true (List.all_eq_true.mp c k hk)) proper
    show __kayo_fn_type_states ms (.MachineStates m ids) = _
    simp only [__kayo_fn_type_states, __kayo_fn_written_states, KayoRes.kLift_eq,
      state_ids_names zs ids listed, state_list_fixed asc, KayoRes.ok_bind, state_set_of_eq, full,
      Bool.false_eq_true, ↓reduceIte]

theorem flat_join_inv {a b j : KType} (h : __kayo_fn_ty_flat_join ms a b = .ok (some j)) :
    __kayo_fn_ty_eq (__kayo_fn_plain_machine a) (__kayo_fn_plain_machine b) = .ok true ∧
      ∃ sa sb sj, __kayo_fn_type_states ms a = .ok sa ∧ __kayo_fn_type_states ms b = .ok sb ∧
        __kayo_fn_state_set_join (KayoMap.getOr ms (__kayo_fn_ty_name a) []) sa sb = .ok sj ∧
        __kayo_fn_with_states a sj = .ok j := by
  unfold __kayo_fn_ty_flat_join at h
  simp only [KayoRes.kLift_eq] at h
  obtain ⟨e, same, h⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
  cases e
  · cases h
  · simp only [↓reduceIte] at h
    obtain ⟨x, built, e⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
    cases e
    obtain ⟨sj, joined, hw⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp built
    obtain ⟨sa, ha, rest⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp joined
    obtain ⟨sb, hb, hj⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp rest
    exact ⟨same, sa, sb, sj, ha, hb, hj, hw⟩

theorem flat_join_upper {a b j : KType} (wa : WfTy a) (ia : Invariant a) (ib : Invariant b)
    (h : __kayo_fn_ty_flat_join ms a b = .ok (some j)) :
    __kayo_fn_ty_sub ms a j = .ok true ∧ __kayo_fn_ty_sub ms b j = .ok true ∧ WfTy j := by
  obtain ⟨e, sa, sb, sj, ha, hb, hj, hw⟩ := flat_join_inv h
  obtain ⟨tj, wj, -, pj⟩ := joined_states wa ia ha hj hw
  refine ⟨(ty_sub_invariant ia).mpr (flat_sub_iff.mpr
      ⟨?_, sa, sj, ha, tj, state_set_join_upper_left hj⟩),
    (ty_sub_invariant ib).mpr (flat_sub_iff.mpr
      ⟨?_, sb, sj, hb, tj, state_set_join_upper_right hj⟩), wj⟩
  · rw [pj]
    exact ty_eq_refl_left e
  · rw [pj]
    exact ty_eq_symm _ _ e

theorem nominal_name {x y : KType} (nx : Nominal x) (ny : Nominal y)
    (e : __kayo_fn_ty_eq x y = .ok true) : __kayo_fn_ty_name x = __kayo_fn_ty_name y := by
  cases x <;> first | exact nx.elim | skip
  · rcases ty_eq_named.mp e with rfl | ⟨nat, -⟩
    · rfl
    · cases y <;> first | exact ny.elim | cases nat
  · obtain ⟨ys, rfl, -⟩ := ty_eq_generic.mp e
    rfl

theorem flat_join_least {a b c j : KType} (wa : WfTy a) (wc : WfTy c) (ia : Invariant a)
    (ib : Invariant b) (h : __kayo_fn_ty_flat_join ms a b = .ok (some j))
    (ac : __kayo_fn_ty_sub ms a c = .ok true) (bc : __kayo_fn_ty_sub ms b c = .ok true) :
    __kayo_fn_ty_sub ms j c = .ok true := by
  obtain ⟨e, sa, sb, sj, ha, hb, hj, hw⟩ := flat_join_inv h
  obtain ⟨tj, -, ij, pj⟩ := joined_states wa ia ha hj hw
  obtain ⟨eac, sa', sc, ha', hc, sac⟩ := flat_sub_iff.mp ((ty_sub_invariant ia).mp ac)
  obtain ⟨-, sb', sc', hb', hc', sbc⟩ := flat_sub_iff.mp ((ty_sub_invariant ib).mp bc)
  cases ha.symm.trans ha'
  cases hb.symm.trans hb'
  cases hc.symm.trans hc'
  refine (ty_sub_invariant ij).mpr (flat_sub_iff.mpr ⟨by rw [pj]; exact eac, sj, sc, tj, hc, ?_⟩)
  refine state_set_join_least (fun zs e => ?_) hj sac sbc
  subst e
  obtain ⟨mc, ssc, rfl, -, proper⟩ := type_states_inv hc
  cases sa with
  | none => cases sac
  | some xs =>
    obtain ⟨ma, ssa, rfl, -, -⟩ := type_states_inv ha
    have names : __kayo_fn_ty_name ma = __kayo_fn_ty_name mc := nominal_name wa wc eac
    intro sub
    exact proper (names ▸ sub)

theorem ty_join_tuple {x : KType} {xs : KTypeList} {b j : KType}
    (h : __kayo_fn_ty_join ms (.Tuple x xs) b = .ok (some j)) :
    ∃ y ys jx js, b = .Tuple y ys ∧ __kayo_fn_ty_join ms x y = .ok (some jx) ∧
      __kayo_fn_ty_list_join ms xs ys = .ok (some js) ∧ j = .Tuple jx js := by
  cases b <;> simp only [__kayo_fn_ty_join] at h <;> first | cases h | skip
  have h := finish_opt_some.mp h
  obtain ⟨_, inner, e⟩ := opt_bind_ok.mp h
  cases e
  obtain ⟨jx, hx, rest⟩ := opt_bind_ok.mp inner
  obtain ⟨js, hs, e⟩ := opt_bind_ok.mp rest
  cases e
  exact ⟨_, _, jx, js, rfl, opt_unwrapped.mp hx, opt_unwrapped.mp hs, rfl⟩

theorem ty_join_map {k v b j : KType}
    (h : __kayo_fn_ty_join ms (.Generic "Map" (.Cons k (.Single v))) b = .ok (some j)) :
    ∃ l w jv, b = .Generic "Map" (.Cons l (.Single w)) ∧ __kayo_fn_ty_eq k l = .ok true ∧
      __kayo_fn_ty_join ms v w = .ok (some jv) ∧ j = .Generic "Map" (.Cons k (.Single jv)) := by
  by_cases g : ∃ l w, b = .Generic "Map" (.Cons l (.Single w))
  · obtain ⟨l, w, rfl⟩ := g
    rw [__kayo_fn_ty_join.eq_3] at h
    have h := finish_opt_some.mp h
    obtain ⟨same, keys, h⟩ := opt_bind_ok.mp h
    cases same
    · cases h
    · simp only [↓reduceIte] at h
      obtain ⟨_, i1, e⟩ := opt_bind_ok.mp h
      cases e
      obtain ⟨_, i2, e⟩ := opt_bind_ok.mp i1
      cases e
      obtain ⟨_, i3, e⟩ := opt_bind_ok.mp i2
      cases e
      obtain ⟨jv, i4, e⟩ := opt_bind_ok.mp i3
      cases e
      exact ⟨l, w, jv, rfl, opt_lift_ok.mp keys, opt_unwrapped.mp i4, rfl⟩
  · rw [__kayo_fn_ty_join.eq_4 _ _ _ _ (fun l w e => g ⟨l, w, e⟩)] at h
    cases h

theorem ty_join_generic {n m : String} {xs ys : KTypeList} {j : KType} (hn : n ≠ "Map")
    (h : __kayo_fn_ty_join ms (.Generic n xs) (.Generic m ys) = .ok (some j)) :
    n = m ∧
      ((__kayo_fn_covariant n = true ∧
          ∃ js, __kayo_fn_ty_list_join ms xs ys = .ok (some js) ∧ j = .Generic n js) ∨
        (__kayo_fn_covariant n = false ∧ __kayo_fn_ty_list_eq xs ys = .ok true ∧
          j = .Generic n xs)) := by
  rw [__kayo_fn_ty_join.eq_5 _ _ _ _ _ (fun _ _ e _ => hn e)] at h
  have h := finish_opt_some.mp h
  obtain ⟨c, hc, h⟩ := opt_bind_ok.mp h
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨d, hd, h⟩ := opt_bind_ok.mp h
    cases d
    · cases h
    · simp only [↓reduceIte] at h
      cases h
      split at hd
      · next e =>
        simp only [e, ↓reduceIte] at hc
        exact ⟨eq_of_beq e, .inr ⟨KayoOpt.ok.inj hc, opt_lift_ok.mp hd, rfl⟩⟩
      · cases hd
  · simp only [↓reduceIte] at h
    split at hc
    · next e =>
      obtain ⟨_, inner, e1⟩ := opt_bind_ok.mp h
      cases e1
      obtain ⟨js, hjs, e2⟩ := opt_bind_ok.mp inner
      cases e2
      exact ⟨eq_of_beq e, .inl ⟨KayoOpt.ok.inj hc, js, opt_unwrapped.mp hjs, rfl⟩⟩
    · cases hc

theorem ty_join_plain {a : KType} (tuple : ∀ x xs, a ≠ .Tuple x xs)
    (generic : ∀ n xs, a ≠ .Generic n xs) {b j : KType}
    (h : __kayo_fn_ty_join ms a b = .ok (some j)) :
    Invariant a ∧ __kayo_fn_ty_flat_join ms a b = .ok (some j) := by
  rw [__kayo_fn_ty_join.eq_7 _ _ _ (fun x xs e => tuple x xs e) (fun _ _ e => generic _ _ e)
    (fun n xs e => generic n xs e)] at h
  refine ⟨?_, finish_lift_some.mp h⟩
  cases a <;> first | trivial | exact absurd rfl (tuple _ _) | exact absurd rfl (generic _ _)

theorem plain_bounds {a b j : KType} (wa : WfTy a) (tuple : ∀ x xs, a ≠ .Tuple x xs)
    (generic : ∀ n xs, a ≠ .Generic n xs) (h : __kayo_fn_ty_join ms a b = .ok (some j)) :
    __kayo_fn_ty_sub ms a j = .ok true ∧ __kayo_fn_ty_sub ms b j = .ok true ∧ WfTy j := by
  obtain ⟨ia, flat⟩ := ty_join_plain tuple generic h
  exact flat_join_upper wa ia (invariant_right wa ia (flat_join_inv flat).1) flat

theorem ty_join_bounds (ms : States) : ∀ a b j : KType, WfTy a → WfTy b →
    __kayo_fn_ty_join ms a b = .ok (some j) →
    __kayo_fn_ty_sub ms a j = .ok true ∧ __kayo_fn_ty_sub ms b j = .ok true ∧ WfTy j := by
  refine ty_induct ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x xs ihx ih b j wa wb h
    obtain ⟨y, ys, jx, js, rfl, hx, hs, rfl⟩ := ty_join_tuple h
    obtain ⟨ax, bx, wx⟩ := ihx y jx wa.1 wb.1 hx
    obtain ⟨as, bs, ws⟩ := (ty_list_join_inv _ _ _ hs).bounds fun a ma b mb c r =>
      ih a ma b c ((wfTys_iff xs).mp wa.2 a ma) ((wfTys_iff ys).mp wb.2 b mb) r
    exact ⟨ty_sub_tuple.mpr ⟨jx, js, rfl, ax, (ty_list_sub_iff ms _ _).mpr as⟩,
      ty_sub_tuple.mpr ⟨jx, js, rfl, bx, (ty_list_sub_iff ms _ _).mpr bs⟩, wx,
      (wfTys_iff js).mpr ws⟩
  · intro n xs ih b j wa wb h
    by_cases hn : n = "Map"
    · subst hn
      obtain ⟨k, v, rfl⟩ := wa.2 rfl
      obtain ⟨l, w, jv, rfl, hk, hv, rfl⟩ := ty_join_map h
      obtain ⟨av, bv, wv⟩ := ih v (by simp [tyArgs]) w jv (wa.1 rfl).2 (wb.1 rfl).2 hv
      exact ⟨ty_sub_map.mpr ⟨k, jv, rfl, ty_eq_refl_left hk, av⟩,
        ty_sub_map.mpr ⟨k, jv, rfl, ty_eq_symm _ _ hk, bv⟩,
        fun _ => ⟨(wa.1 rfl).1, wv⟩, fun _ => ⟨k, jv, rfl⟩⟩
    · by_cases g : ∃ m ys, b = .Generic m ys
      · obtain ⟨m, ys, rfl⟩ := g
        obtain ⟨rfl, ⟨cov, js, hs, rfl⟩ | ⟨cov, hl, rfl⟩⟩ := ty_join_generic hn h
        · have inside := covariant_container cov
          obtain ⟨as, bs, ws⟩ := (ty_list_join_inv _ _ _ hs).bounds fun a ma b mb c r =>
            ih a ma b c ((wfTys_iff xs).mp (wa.1 inside) a ma)
              ((wfTys_iff ys).mp (wb.1 inside) b mb) r
          exact ⟨(ty_sub_covariant cov).mpr (.inl ⟨js, rfl, (ty_list_sub_iff ms _ _).mpr as⟩),
            (ty_sub_covariant cov).mpr (.inl ⟨js, rfl, (ty_list_sub_iff ms _ _).mpr bs⟩),
            fun _ => (wfTys_iff js).mpr ws, fun e => absurd e hn⟩
        · have inv : ∀ zs, Invariant (.Generic n zs) := fun _ => ⟨cov, hn⟩
          exact ⟨(ty_sub_invariant (inv xs)).mpr (flat_sub_iff.mpr
              ⟨ty_eq_generic.mpr ⟨xs, rfl, ty_list_eq_trans hl (ty_list_eq_symm hl)⟩,
                none, none, rfl, rfl, rfl⟩),
            (ty_sub_invariant (inv ys)).mpr (flat_sub_iff.mpr
              ⟨ty_eq_generic.mpr ⟨xs, rfl, ty_list_eq_symm hl⟩, none, none, rfl, rfl, rfl⟩), wa⟩
      · rw [__kayo_fn_ty_join.eq_6 _ _ _ _ (fun _ _ e _ => hn e)
          (fun m ys e => g ⟨m, ys, e⟩)] at h
        have h := finish_lift_some.mp h
        obtain ⟨ys, pb, -⟩ := ty_eq_generic.mp (flat_join_inv h).1
        rcases plain_generic pb with rfl | ⟨ss, rfl⟩
        · exact absurd ⟨n, ys, rfl⟩ g
        · exact flat_join_upper wa (nominal_not_covariant wb) trivial h
  · intro a _ b j wa _ h
    exact plain_bounds wa nofun nofun h
  · intro a _ b j wa _ h
    exact plain_bounds wa nofun nofun h
  · intro a ss _ b j wa _ h
    exact plain_bounds wa nofun nofun h
  · intro n b j wa _ h
    exact plain_bounds wa nofun nofun h
  · intro a nat b j wa
    cases a <;> first | exact wa.elim | cases nat
  · intro a scalar b j wa _ h
    cases a <;> first | exact scalar.elim | exact plain_bounds wa nofun nofun h

/-- The join of two well-formed types is above its left operand. -/
theorem ty_join_upper_left {a b j : KType} (wa : WfTy a) (wb : WfTy b)
    (h : __kayo_fn_ty_join ms a b = .ok (some j)) : __kayo_fn_ty_sub ms a j = .ok true :=
  (ty_join_bounds ms a b j wa wb h).1

/-- The join of two well-formed types is above its right operand. -/
theorem ty_join_upper_right {a b j : KType} (wa : WfTy a) (wb : WfTy b)
    (h : __kayo_fn_ty_join ms a b = .ok (some j)) : __kayo_fn_ty_sub ms b j = .ok true :=
  (ty_join_bounds ms a b j wa wb h).2.1

theorem ty_join_wf {a b j : KType} (wa : WfTy a) (wb : WfTy b)
    (h : __kayo_fn_ty_join ms a b = .ok (some j)) : WfTy j :=
  (ty_join_bounds ms a b j wa wb h).2.2

theorem plain_least {a b c j : KType} (wa : WfTy a) (wc : WfTy c)
    (tuple : ∀ x xs, a ≠ .Tuple x xs) (generic : ∀ n xs, a ≠ .Generic n xs)
    (h : __kayo_fn_ty_join ms a b = .ok (some j)) (ac : __kayo_fn_ty_sub ms a c = .ok true)
    (bc : __kayo_fn_ty_sub ms b c = .ok true) : __kayo_fn_ty_sub ms j c = .ok true := by
  obtain ⟨ia, flat⟩ := ty_join_plain tuple generic h
  exact flat_join_least wa wc ia (invariant_right wa ia (flat_join_inv flat).1) flat ac bc

theorem ty_join_least_all (ms : States) : ∀ a b c j : KType, WfTy a → WfTy b → WfTy c →
    __kayo_fn_ty_join ms a b = .ok (some j) → __kayo_fn_ty_sub ms a c = .ok true →
    __kayo_fn_ty_sub ms b c = .ok true → __kayo_fn_ty_sub ms j c = .ok true := by
  refine ty_induct ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x xs ihx ih b c j wa wb wc h ac bc
    obtain ⟨y, ys, jx, js, rfl, hx, hs, rfl⟩ := ty_join_tuple h
    obtain ⟨z, zs, rfl, xz, xsz⟩ := ty_sub_tuple.mp ac
    obtain ⟨z', zs', e, yz, ysz⟩ := ty_sub_tuple.mp bc
    cases e
    exact ty_sub_tuple.mpr ⟨z, zs, rfl, ihx y z jx wa.1 wb.1 wc.1 hx xz yz,
      (ty_list_sub_iff ms _ _).mpr ((ty_list_join_inv _ _ _ hs).least
        ((ty_list_sub_iff ms _ _).mp xsz) ((ty_list_sub_iff ms _ _).mp ysz)
        fun a ma b mb k d md r s t => ih a ma b d k ((wfTys_iff xs).mp wa.2 a ma)
          ((wfTys_iff ys).mp wb.2 b mb) ((wfTys_iff zs).mp wc.2 d md) r s t)⟩
  · intro n xs ih b c j wa wb wc h ac bc
    by_cases hn : n = "Map"
    · subst hn
      obtain ⟨k, v, rfl⟩ := wa.2 rfl
      obtain ⟨l, w, jv, rfl, hk, hv, rfl⟩ := ty_join_map h
      obtain ⟨q, u, rfl, kq, vu⟩ := ty_sub_map.mp ac
      obtain ⟨q', u', e, lq, wu⟩ := ty_sub_map.mp bc
      cases e
      exact ty_sub_map.mpr ⟨q, u, rfl, kq,
        ih v (by simp [tyArgs]) w u jv (wa.1 rfl).2 (wb.1 rfl).2 (wc.1 rfl).2 hv vu wu⟩
    · by_cases g : ∃ m ys, b = .Generic m ys
      · obtain ⟨m, ys, rfl⟩ := g
        obtain ⟨rfl, ⟨cov, js, hs, rfl⟩ | ⟨cov, hl, rfl⟩⟩ := ty_join_generic hn h
        · have inside := covariant_container cov
          obtain ⟨zs, rfl, xsz⟩ := covariant_target cov wc ac
          obtain ⟨zs', e, ysz⟩ := covariant_target cov wc bc
          cases e
          exact (ty_sub_covariant cov).mpr (.inl ⟨zs, rfl,
            (ty_list_sub_iff ms _ _).mpr ((ty_list_join_inv _ _ _ hs).least
              ((ty_list_sub_iff ms _ _).mp xsz) ((ty_list_sub_iff ms _ _).mp ysz)
              fun a ma b mb k d md r s t => ih a ma b d k ((wfTys_iff xs).mp (wa.1 inside) a ma)
                ((wfTys_iff ys).mp (wb.1 inside) b mb) ((wfTys_iff zs).mp (wc.1 inside) d md)
                r s t)⟩)
        · exact ac
      · rw [__kayo_fn_ty_join.eq_6 _ _ _ _ (fun _ _ e _ => hn e)
          (fun m ys e => g ⟨m, ys, e⟩)] at h
        have h := finish_lift_some.mp h
        obtain ⟨ys, pb, -⟩ := ty_eq_generic.mp (flat_join_inv h).1
        rcases plain_generic pb with rfl | ⟨ss, rfl⟩
        · exact absurd ⟨n, ys, rfl⟩ g
        · exact flat_join_least wa wc (nominal_not_covariant wb)
            (show Invariant (.MachineStates (.Generic n ys) ss) from trivial) h ac bc
  · intro a _ b c j wa _ wc h ac bc
    exact plain_least wa wc nofun nofun h ac bc
  · intro a _ b c j wa _ wc h ac bc
    exact plain_least wa wc nofun nofun h ac bc
  · intro a ss _ b c j wa _ wc h ac bc
    exact plain_least wa wc nofun nofun h ac bc
  · intro n b c j wa _ wc h ac bc
    exact plain_least wa wc nofun nofun h ac bc
  · intro a nat b c j wa
    cases a <;> first | exact wa.elim | cases nat
  · intro a scalar b c j wa _ wc h ac bc
    cases a <;> first | exact scalar.elim | exact plain_least wa wc nofun nofun h ac bc

/-- The join of two well-formed types is below each of their common well-formed bounds. -/
theorem ty_join_least {a b c j : KType} (wa : WfTy a) (wb : WfTy b) (wc : WfTy c)
    (h : __kayo_fn_ty_join ms a b = .ok (some j)) (ac : __kayo_fn_ty_sub ms a c = .ok true)
    (bc : __kayo_fn_ty_sub ms b c = .ok true) : __kayo_fn_ty_sub ms j c = .ok true :=
  ty_join_least_all ms a b c j wa wb wc h ac bc

end Joins

section Values

/-- The state a machine step records. -/
def stateName : KVal → Option String
  | .Ctor _ s _ => some s
  | .CtorStruct _ s _ => some s
  | _ => none

/-- `v` is machine `m` in state `st`: one step, or an instance, which is the list of the steps it
took and is in the state of its last step. -/
inductive Runs : KVal → String → Option String → Prop
  | step {m : String} {tps : KayoMap String KVal} {st ev : KVal} {s : Option String} :
      stateName st = s → Runs (.Step m tps st ev) m s
  | «instance» {steps : List KVal} {m : String} {tps : KayoMap String KVal} {st ev : KVal}
      {s : Option String} :
      steps.getLast? = some (.Step m tps st ev) → stateName st = s → Runs (.List steps) m s

/-- `t` is the declared type `n`, alone or applied. -/
def Names (n : String) : KType → Prop
  | .Named m => m = n
  | .Generic m _ => m = n
  | _ => False

/-- `v` is a value of type `t`.

Scalars have their own type. A tuple, `Option`, `Result`, `List`, `Set` or `Map` has the type whose
arguments type its parts. A struct, an enum constructor and a machine have their declared type.
A machine has a state refinement of its type when its state is one the refinement allows.
`Trace`, `Pool` and closure values have no rule. -/
inductive HasTy (ms : States) : KVal → KType → Prop
  | unit : HasTy ms .Unit .Unit
  | bool (b : Bool) : HasTy ms (.Bool b) .Bool
  | int (n : Int) : HasTy ms (.Int .Int n) .Int
  | u8 (n : Int) : HasTy ms (.Int .U8 n) .U8
  | u16 (n : Int) : HasTy ms (.Int .U16 n) .U16
  | u32 (n : Int) : HasTy ms (.Int .U32 n) .U32
  | u64 (n : Int) : HasTy ms (.Int .U64 n) .U64
  | i64 (n : Int) : HasTy ms (.Int .I64 n) .I64
  | u256 (n : Int) : HasTy ms (.Int .U256 n) .U256
  | wide (n : KayoU256) : HasTy ms (.U256Val n) .U256
  | f32 (x : KayoF32) : HasTy ms (.F32Val x) .F32
  | f64 (x : KayoF64) : HasTy ms (.F64Val x) .F64
  | str (s : String) : HasTy ms (.Str s) .Str
  | bytes (b : KayoBytes) : HasTy ms (.Bytes b) .Bytes
  | none {ts : KTypeList} {t : KType} : tyArgs ts = [t] → HasTy ms .NoneVal (.Generic "Option" ts)
  | some {v : KVal} {ts : KTypeList} {t : KType} :
      tyArgs ts = [t] → HasTy ms v t → HasTy ms (.SomeVal v) (.Generic "Option" ts)
  | ok {v : KVal} {ts : KTypeList} {t e : KType} :
      tyArgs ts = [t, e] → HasTy ms v t → HasTy ms (.OkVal v) (.Generic "Result" ts)
  | err {v : KVal} {ts : KTypeList} {t e : KType} :
      tyArgs ts = [t, e] → HasTy ms v e → HasTy ms (.ErrVal v) (.Generic "Result" ts)
  | pair {a b : KVal} {x y : KType} {ts : KTypeList} :
      tyArgs ts = [y] → HasTy ms a x → HasTy ms b y → HasTy ms (.Tuple a b) (.Tuple x ts)
  | ntuple {vs : List KVal} {x : KType} {ts : KTypeList} :
      vs.length = (x :: tyArgs ts).length →
      (∀ (i : Nat) v t, vs[i]? = some v → (x :: tyArgs ts)[i]? = some t → HasTy ms v t) →
      HasTy ms (.NTuple vs) (.Tuple x ts)
  | list {vs : List KVal} {ts : KTypeList} {t : KType} :
      tyArgs ts = [t] → (∀ v ∈ vs, HasTy ms v t) → HasTy ms (.List vs) (.Generic "List" ts)
  | set {s : KayoMap KVal Bool} {ts : KTypeList} {t : KType} :
      tyArgs ts = [t] → (∀ e ∈ s.entries, HasTy ms e.1 t) → HasTy ms (.Set s) (.Generic "Set" ts)
  | map {m : KayoMap KVal KVal} {ts : KTypeList} {k v : KType} :
      tyArgs ts = [k, v] → (∀ e ∈ m.entries, HasTy ms e.1 k) →
      (∀ e ∈ m.entries, HasTy ms e.2 v) → HasTy ms (.Map m) (.Generic "Map" ts)
  | struct {n : String} {fs : KayoMap String KVal} {t : KType} :
      Names n t → HasTy ms (.Struct n fs) t
  | ctor {n tag : String} {args : List KVal} {t : KType} :
      Names n t → HasTy ms (.Ctor n tag args) t
  | ctorStruct {n tag : String} {fs : KayoMap String KVal} {t : KType} :
      Names n t → HasTy ms (.CtorStruct n tag fs) t
  | machine {v : KVal} {m : String} {st : Option String} {t : KType} :
      Runs v m st → Names m t → HasTy ms v t
  | step {m : String} {tps : KayoMap String KVal} {st ev : KVal} {t : KType} :
      Names m t → HasTy ms (.Step m tps st ev) (.MachineStep t)
  | refined {v : KVal} {m : KType} {ss : KIdList} :
      HasTy ms v m → Nominal m →
      (∀ allowed, __kayo_fn_type_states ms (.MachineStates m ss) = .ok (some allowed) →
        ∃ st, Runs v (__kayo_fn_ty_name m) (some st) ∧ st ∈ allowed) →
      HasTy ms v (.MachineStates m ss)

/-- Every value of type `a` is a value of type `b`. -/
def Lifts (ms : States) (a b : KType) : Prop := ∀ v, HasTy ms v a → HasTy ms v b

variable {ms : States}

theorem Pointwise.length_eq {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Pointwise R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Pointwise.at {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Pointwise R as bs) {i : Nat} {b : β} (at_b : bs[i]? = some b) :
    ∃ a, as[i]? = some a ∧ R a b := by
  induction h generalizing i with
  | nil => cases at_b
  | cons r _ ih =>
    cases i with
    | zero =>
      cases at_b
      exact ⟨_, rfl, r⟩
    | succ i => exact ih at_b

theorem args_one {α : Type} {R : KType → α → Prop} {xs : KTypeList} {t : KType} {bs : List α}
    (e : tyArgs xs = [t]) (h : Pointwise R (tyArgs xs) bs) : ∃ u, bs = [u] ∧ R t u := by
  rw [e] at h
  cases h with
  | cons r rest =>
    cases rest
    exact ⟨_, rfl, r⟩

theorem args_two {α : Type} {R : KType → α → Prop} {xs : KTypeList} {t s : KType} {bs : List α}
    (e : tyArgs xs = [t, s]) (h : Pointwise R (tyArgs xs) bs) :
    ∃ u w, bs = [u, w] ∧ R t u ∧ R s w := by
  rw [e] at h
  cases h with
  | cons r rest =>
    cases rest with
    | cons q rest =>
      cases rest
      exact ⟨_, _, rfl, r, q⟩

theorem generic_lifts {n : String} {xs ys : KTypeList}
    (h : container n = true → Pointwise (Lifts ms) (tyArgs xs) (tyArgs ys)) :
    Lifts ms (.Generic n xs) (.Generic n ys) := by
  intro v hv
  cases hv with
  | none e =>
    obtain ⟨u, e', -⟩ := args_one e (h (by decide))
    exact .none e'
  | some e hv =>
    obtain ⟨u, e', l⟩ := args_one e (h (by decide))
    exact .some e' (l _ hv)
  | ok e hv =>
    obtain ⟨u, w, e', l, -⟩ := args_two e (h (by decide))
    exact .ok e' (l _ hv)
  | err e hv =>
    obtain ⟨u, w, e', -, l⟩ := args_two e (h (by decide))
    exact .err e' (l _ hv)
  | list e hv =>
    obtain ⟨u, e', l⟩ := args_one e (h (by decide))
    exact .list e' fun x m => l _ (hv x m)
  | set e hv =>
    obtain ⟨u, e', l⟩ := args_one e (h (by decide))
    exact .set e' fun x m => l _ (hv x m)
  | map e hk hv =>
    obtain ⟨u, w, e', lk, lv⟩ := args_two e (h (by decide))
    exact .map e' (fun x m => lk _ (hk x m)) (fun x m => lv _ (hv x m))
  | struct names => exact .struct names
  | ctor names => exact .ctor names
  | ctorStruct names => exact .ctorStruct names
  | machine runs names => exact .machine runs names

theorem tuple_lifts {x y : KType} {xs ys : KTypeList} (hx : Lifts ms x y)
    (h : Pointwise (Lifts ms) (tyArgs xs) (tyArgs ys)) : Lifts ms (.Tuple x xs) (.Tuple y ys) := by
  intro v hv
  cases hv with
  | pair e ha hb =>
    obtain ⟨u, e', l⟩ := args_one e h
    exact .pair e' (hx _ ha) (l _ hb)
  | ntuple len all =>
    have both : Pointwise (Lifts ms) (x :: tyArgs xs) (y :: tyArgs ys) := .cons hx h
    refine .ntuple (len.trans both.length_eq) fun i v t hv ht => ?_
    obtain ⟨s, hs, l⟩ := both.at ht
    exact l _ (all i v s hv hs)
  | struct names => exact names.elim
  | ctor names => exact names.elim
  | ctorStruct names => exact names.elim
  | machine _ names => exact names.elim

theorem hasTy_plain {v : KVal} {t : KType} (h : HasTy ms v t) :
    HasTy ms v (__kayo_fn_plain_machine t) := by
  cases t <;> first | exact h | skip
  cases h with
  | refined base _ _ => exact base
  | struct names => exact names.elim
  | ctor names => exact names.elim
  | ctorStruct names => exact names.elim
  | machine _ names => exact names.elim

theorem names_eq {n : String} {x y : KType} (names : Names n x) (wy : WfTy y)
    (e : __kayo_fn_ty_eq x y = .ok true) : Names n y := by
  cases x <;> first | exact names.elim | skip
  · rcases ty_eq_named.mp e with rfl | ⟨nat, -⟩
    · exact names
    · cases y <;> first | exact wy.elim | cases nat
  · obtain ⟨ys, rfl, -⟩ := ty_eq_generic.mp e
    exact names

theorem names_not_nat {n : String} {t : KType} (h : Names n t) :
    __kayo_fn_is_nat_type t = false := by
  cases t <;> first | rfl | exact h.elim

theorem hasTy_not_nat {v : KVal} {t : KType} (h : HasTy ms v t) :
    __kayo_fn_is_nat_type t = false := by
  cases h with
  | struct names => exact names_not_nat names
  | ctor names => exact names_not_nat names
  | ctorStruct names => exact names_not_nat names
  | machine _ names => exact names_not_nat names
  | _ => rfl

theorem hasTy_eq_all (ms : States) : ∀ t w : KType, WfTy w →
    __kayo_fn_ty_eq t w = .ok true → Lifts ms t w := by
  refine ty_induct ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x xs ihx ih w ww e
    obtain ⟨y, ys, rfl, hx, hl⟩ := ty_eq_tuple.mp e
    exact tuple_lifts (ihx y ww.1 hx)
      ((((ty_list_eq_iff _ _).mp hl).and_right ((wfTys_iff ys).mp ww.2)).imp_mem
        fun a ma b r => ih a ma b r.2 r.1)
  · intro n xs ih w ww e
    obtain ⟨ys, rfl, hl⟩ := ty_eq_generic.mp e
    exact generic_lifts fun c =>
      (((ty_list_eq_iff _ _).mp hl).and_right ((wfTys_iff ys).mp (ww.1 c))).imp_mem
        fun a ma b r => ih a ma b r.2 r.1
  · intro x _ w ww e v hv
    obtain ⟨y, rfl, hx⟩ := ty_eq_step.mp e
    cases hv with
    | step names => exact .step (names_eq names ww hx)
    | struct names => exact names.elim
    | ctor names => exact names.elim
    | ctorStruct names => exact names.elim
    | machine _ names => exact names.elim
  · intro x _ w ww e v hv
    cases hv with
    | struct names => exact names.elim
    | ctor names => exact names.elim
    | ctorStruct names => exact names.elim
    | machine _ names => exact names.elim
  · intro x ss ih w ww e v hv
    obtain ⟨y, ts, rfl, hx, hw⟩ := ty_eq_states.mp e
    cases hv with
    | refined base nom cond =>
      have ny : Nominal y := ww
      have names := nominal_name nom ny hx
      have same : __kayo_fn_type_states ms (.MachineStates y ts) =
          __kayo_fn_type_states ms (.MachineStates x ss) := by
        simp only [__kayo_fn_type_states, hw, names]
      exact .refined (ih y (nominal_wf ny) hx v base) ny fun allowed h =>
        names ▸ cond allowed (same ▸ h)
    | struct names => exact names.elim
    | ctor names => exact names.elim
    | ctorStruct names => exact names.elim
    | machine _ names => exact names.elim
  · intro n w ww e v hv
    rcases ty_eq_named.mp e with rfl | ⟨nat, -⟩
    · exact hv
    · cases w <;> first | exact ww.elim | cases nat
  · intro a nat w ww e v hv
    rw [hasTy_not_nat hv] at nat
    cases nat
  · intro a scalar w ww e v hv
    cases (ty_eq_scalar scalar).mp e
    exact hv

/-- A value keeps its type across `ty_eq`, when the other type is well formed. -/
theorem hasTy_eq {v : KVal} {t w : KType} (ww : WfTy w)
    (e : __kayo_fn_ty_eq t w = .ok true) (h : HasTy ms v t) : HasTy ms v w :=
  hasTy_eq_all ms t w ww e v h

theorem hasTy_flat {v : KVal} {t w : KType} (ww : WfTy w)
    (flat : __kayo_fn_ty_flat_sub ms t w = .ok true) (h : HasTy ms v t) : HasTy ms v w := by
  obtain ⟨e, st, sw, ht, hw, sub⟩ := flat_sub_iff.mp flat
  by_cases g : ∃ m ss, w = .MachineStates m ss
  · obtain ⟨m, ss, rfl⟩ := g
    have nm : Nominal m := ww
    refine .refined (hasTy_eq (nominal_wf nm) e (hasTy_plain h)) nm fun allowed ha => ?_
    cases hw.symm.trans ha
    cases st with
    | none => cases sub
    | some xs =>
      obtain ⟨m0, ss0, rfl, -, -⟩ := type_states_inv ht
      cases h with
      | refined _ nom cond =>
        obtain ⟨s, runs, mem⟩ := cond xs ht
        exact ⟨s, nominal_name nom nm e ▸ runs, states_sub_iff.mp sub mem⟩
      | struct names => exact names.elim
      | ctor names => exact names.elim
      | ctorStruct names => exact names.elim
      | machine _ names => exact names.elim
  · have pw : __kayo_fn_plain_machine w = w := by
      cases w <;> first | rfl | exact absurd ⟨_, _, rfl⟩ g
    rw [pw] at e
    exact hasTy_eq ww e (hasTy_plain h)

theorem hasTy_sub_all (ms : States) : ∀ t w : KType, WfTy w →
    __kayo_fn_ty_sub ms t w = .ok true → Lifts ms t w := by
  refine ty_induct ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x xs ihx ih w ww e
    obtain ⟨y, ys, rfl, hx, hl⟩ := ty_sub_tuple.mp e
    exact tuple_lifts (ihx y ww.1 hx)
      ((((ty_list_sub_iff ms _ _).mp hl).and_right ((wfTys_iff ys).mp ww.2)).imp_mem
        fun a ma b r => ih a ma b r.2 r.1)
  · intro n xs ih w ww e
    by_cases shaped : ∃ k v, n = "Map" ∧ xs = .Cons k (.Single v)
    · obtain ⟨k, v, rfl, rfl⟩ := shaped
      obtain ⟨j, u, rfl, hk, hv⟩ := ty_sub_map.mp e
      have inside := ww.1 rfl
      exact generic_lifts fun _ => .cons (hasTy_eq_all ms k j inside.1 hk)
        (.cons (ih v (by simp [tyArgs]) u inside.2 hv) .nil)
    · have unshaped : ∀ k v, n = "Map" → xs = .Cons k (.Single v) → False :=
        fun k v a b => shaped ⟨k, v, a, b⟩
      by_cases cov : __kayo_fn_covariant n = true
      · obtain ⟨ys, rfl, hl⟩ := covariant_target cov ww e
        exact generic_lifts fun c =>
          (((ty_list_sub_iff ms _ _).mp hl).and_right ((wfTys_iff ys).mp (ww.1 c))).imp_mem
            fun a ma b r => ih a ma b r.2 r.1
      · intro v hv
        exact hasTy_flat ww ((ty_sub_unshaped unshaped (by simpa using cov)).mp e) hv
  · intro a _ w ww e v hv
    exact hasTy_flat ww ((ty_sub_invariant (a := .MachineStep a) trivial).mp e) hv
  · intro a _ w ww e v hv
    exact hasTy_flat ww ((ty_sub_invariant (a := .MachineTapes a) trivial).mp e) hv
  · intro a ss _ w ww e v hv
    exact hasTy_flat ww ((ty_sub_invariant (a := .MachineStates a ss) trivial).mp e) hv
  · intro n w ww e v hv
    exact hasTy_flat ww ((ty_sub_invariant (a := .Named n) trivial).mp e) hv
  · intro a nat w ww e v hv
    rw [hasTy_not_nat hv] at nat
    cases nat
  · intro a scalar w ww e v hv
    refine hasTy_flat ww ((ty_sub_invariant ?_).mp e) hv
    cases a <;> first | exact scalar.elim | trivial

/-- `ty_sub` is sound: a value of a type is a value of each well-formed type above it. -/
theorem hasTy_sub {v : KVal} {t w : KType} (ww : WfTy w)
    (sub : __kayo_fn_ty_sub ms t w = .ok true) (h : HasTy ms v t) : HasTy ms v w :=
  hasTy_sub_all ms t w ww sub v h

/-- A machine has a refinement of its type exactly when its state is one the refinement allows. -/
theorem hasTy_refined {v : KVal} {m : KType} {ss : KIdList} :
    HasTy ms v (.MachineStates m ss) ↔ HasTy ms v m ∧ Nominal m ∧
      ∀ allowed, __kayo_fn_type_states ms (.MachineStates m ss) = .ok (some allowed) →
        ∃ st, Runs v (__kayo_fn_ty_name m) (some st) ∧ st ∈ allowed := by
  constructor
  · intro h
    cases h with
    | refined base nom cond => exact ⟨base, nom, cond⟩
    | struct names => exact names.elim
    | ctor names => exact names.elim
    | ctorStruct names => exact names.elim
    | machine _ names => exact names.elim
  · rintro ⟨base, nom, cond⟩
    exact .refined base nom cond

end Values

namespace Witness

def inState (s : String) : KVal := .Step "Conn" .empty (.Ctor "Conn__State" s []) .NoneVal

example : HasTy conn (.Int .Int 42) .Int := .int 42

example : HasTy conn (.Bool true) .Bool := .bool true

theorem open_refined : HasTy conn (inState "Open") openConn :=
  .refined (.machine (.step rfl) rfl) trivial fun allowed h => by
    cases (show KayoRes.ok (some ["Open"]) = KayoRes.ok (some allowed) from h)
    exact ⟨"Open", .step rfl, by simp⟩

example : HasTy conn (inState "Open") (.Named "Conn") :=
  hasTy_sub (w := .Named "Conn") trivial rfl open_refined

example : HasTy conn (.List [inState "Open"]) (.Generic "List" (.Single (.Named "Conn"))) :=
  hasTy_sub (t := .Generic "List" (.Single openConn)) ⟨fun _ => trivial, fun e => absurd e (by decide)⟩ rfl
    (.list rfl fun v m => by cases List.mem_singleton.mp m; exact open_refined)

example : ¬ HasTy conn (.Bool true) .Int := fun h => by
  cases h with
  | machine _ names => exact names

example : ¬ HasTy conn (inState "Closed") openConn := fun h => by
  obtain ⟨st, runs, mem⟩ := (hasTy_refined.mp h).2.2 ["Open"] rfl
  cases runs with
  | step e =>
    cases e
    simp at mem

example : ¬ HasTy conn (.List [inState "Closed"]) (.Generic "List" (.Single openConn)) :=
  fun h => by
    cases h with
    | list e all =>
      cases e
      obtain ⟨st, runs, mem⟩ := (hasTy_refined.mp (all _ List.mem_cons_self)).2.2 ["Open"] rfl
      cases runs with
      | step e =>
        cases e
        simp at mem
    | machine runs names =>
      cases runs with
      | «instance» last _ =>
        cases names
        simp [inState] at last

def aliased : KType := .MachineStates (.NatAdd (.Named "Conn") (.NatLit 0)) (.Single "Open")

/-- `WfTy` is needed: `ty_sub` places a machine type below a refinement of an arithmetic alias of
its name, and that refinement is `ty_eq` to the refinement of the machine itself. -/
example : __kayo_fn_ty_sub conn (.Named "Conn") aliased = .ok true ∧
    __kayo_fn_ty_eq aliased openConn = .ok true ∧
    HasTy conn (inState "Closed") (.Named "Conn") ∧ ¬ HasTy conn (inState "Closed") openConn ∧
    ¬ WfTy aliased :=
  ⟨rfl, rfl, .machine (.step rfl) rfl, fun h => by
    obtain ⟨st, runs, mem⟩ := (hasTy_refined.mp h).2.2 ["Open"] rfl
    cases runs with
    | step e =>
      cases e
      simp at mem, id⟩

end Witness

end KayoLangProofs.VerifySoundness
