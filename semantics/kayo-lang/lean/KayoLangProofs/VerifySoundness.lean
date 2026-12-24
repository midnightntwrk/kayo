import Spec.Check

open KayoSpec
namespace KayoLangProofs.VerifySoundness

abbrev Typed := Except String KType

def Sound (w : KType) (r : KayoRes Typed) : Prop :=
  ∀ t, r = .ok (.ok t) → __kayo_fn_ty_eq t w = .ok true

def Step (w : KType) (x : KayoErr String Typed) : Prop :=
  ∀ t, x = .ok (.ok t) → __kayo_fn_ty_eq t w = .ok true

variable {w : KType}

theorem Sound.finish {x : KayoErr String Typed} (h : Step w x) : Sound w (kayoFinishErr x) := by
  intro t r
  rcases (kayoFinishErr_eq_ok_iff x (.ok t)).mp r with e | ⟨_, _, e⟩
  · exact h t e
  · cases e

theorem Step.bind {α : Type} {x : KayoErr String α} {f : α → KayoErr String Typed}
    (h : ∀ a, x = .ok a → Step w (f a)) : Step w (x >>= f) := by
  intro t r
  obtain ⟨a, xa, fa⟩ := (KayoErr.bind_eq_ok_iff x f _).mp r
  exact h a xa t fa

theorem Step.lift {r : KayoRes Typed} (h : Sound w r) : Step w (KayoLift.kLift r) :=
  fun t e => h t ((KayoErr.kLift_eq_ok_iff r _).mp e)

theorem Step.failed : Step w (pure (__kayo_fn_failed : Typed)) := nofun

theorem Step.unwrapped {r : KayoRes Typed} {t : KType}
    (e : (KayoLift.kLift r >>= kayoUnwrapErr : KayoErr String KType) = .ok t) (h : Sound w r) :
    Step w (pure (Except.ok t)) := by
  obtain ⟨a, ra, ua⟩ := (KayoErr.bind_eq_ok_iff _ _ _).mp e
  cases (kayoUnwrapErr_eq_ok_iff a t).mp ua
  intro u eq
  cases eq
  exact h t ((KayoErr.kLift_eq_ok_iff r _).mp ra)

theorem Sound.expect (t : KType) : Sound w (__kayo_fn_expect t (some w)) := by
  intro u r
  obtain ⟨b, eq, r⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp r
  cases b
  · cases r
  · cases r; exact eq

macro "mode_step" : tactic => `(tactic|
  first
    | exact Step.failed
    | exact Step.lift (Sound.expect _)
    | (apply Step.lift; solve_by_elim)
    | (apply Step.unwrapped (by assumption); solve_by_elim)
    | (apply Step.bind; intro _ _)
    | split)

macro "mode_case" : tactic => `(tactic|
  (intros
   rename_i w eq
   subst eq
   simp only [__kayo_fn_verify_expr, __kayo_fn_verify_arms, __kayo_fn_verify_inst,
     __kayo_fn_verify_block, *]
   apply Sound.finish
   repeat' mode_step))

theorem verify_modes :
    (VerifyEnv → List KExpr → List KType → True) ∧
    (∀ env e want, ∀ w, want = some w → Sound w (__kayo_fn_verify_expr env e want)) ∧
    (∀ env arms t want, ∀ w, want = some w → Sound w (__kayo_fn_verify_arms env arms t want)) ∧
    (VerifyEnv → KBlock → Option KType → True) ∧
    (VerifyEnv → List KHandleArm → KType → True) ∧
    (∀ env ts x want, ∀ w, want = some w → Sound w (__kayo_fn_verify_inst env ts x want)) ∧
    (VerifyEnv → List KExpr → True) ∧
    (VerifyEnv → List KFieldInit → List KFieldDecl → KType → True) ∧
    (VerifyEnv → List KListElem → KType → True) ∧
    (∀ env b want, ∀ w, want = some w → Sound w (__kayo_fn_verify_block env b want)) := by
  apply kayo_verify_expr_mutual_induct
    (motive_1 := fun _ _ _ => True)
    (motive_2 := fun env e want => ∀ w, want = some w → Sound w (__kayo_fn_verify_expr env e want))
    (motive_3 := fun env arms t want =>
      ∀ w, want = some w → Sound w (__kayo_fn_verify_arms env arms t want))
    (motive_4 := fun _ _ _ => True)
    (motive_5 := fun _ _ _ => True)
    (motive_6 := fun env ts x want =>
      ∀ w, want = some w → Sound w (__kayo_fn_verify_inst env ts x want))
    (motive_7 := fun _ _ => True)
    (motive_8 := fun _ _ _ _ => True)
    (motive_9 := fun _ _ _ => True)
    (motive_10 := fun env b want =>
      ∀ w, want = some w → Sound w (__kayo_fn_verify_block env b want))
  all_goals first | (intros; trivial) | skip
  all_goals mode_case

theorem verify_expr_mode_correct {env e want t}
    (h : __kayo_fn_verify_expr env e (some want) = .ok (.ok t)) :
    __kayo_fn_ty_eq t want = .ok true :=
  verify_modes.2.1 env e _ want rfl t h

theorem verify_arms_mode_correct {env arms scrutinee want t}
    (h : __kayo_fn_verify_arms env arms scrutinee (some want) = .ok (.ok t)) :
    __kayo_fn_ty_eq t want = .ok true :=
  verify_modes.2.2.1 env arms scrutinee _ want rfl t h

theorem verify_inst_mode_correct {env ts x want t}
    (h : __kayo_fn_verify_inst env ts x (some want) = .ok (.ok t)) :
    __kayo_fn_ty_eq t want = .ok true :=
  verify_modes.2.2.2.2.2.1 env ts x _ want rfl t h

theorem verify_block_mode_correct {env b want t}
    (h : __kayo_fn_verify_block env b (some want) = .ok (.ok t)) :
    __kayo_fn_ty_eq t want = .ok true :=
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

theorem verify_elaborated_ok {decls e src} :
    __kayo_fn_verify_elaborated decls e src = .ok (.ok ()) ↔
      __kayo_fn_agrees_program e src = .ok true ∧ __kayo_fn_verify_module decls e = .ok (.ok ()) := by
  constructor
  · intro h
    obtain ⟨agreed, agrees, verified⟩ := (KayoRes.bind_eq_ok_iff _ _ _).mp h
    cases agreed
    · cases verified
    · exact ⟨agrees, verified⟩
  · rintro ⟨agrees, verified⟩
    exact (KayoRes.bind_eq_ok_iff _ _ _).mpr ⟨true, agrees, verified⟩

theorem elaborated_module_verified {decls prog e}
    (h : __kayo_fn_elaborated_module decls prog = .ok (.ok e)) :
    __kayo_fn_agrees_program e prog = .ok true ∧ __kayo_fn_verify_module decls e = .ok (.ok ()) := by
  unfold __kayo_fn_elaborated_module at h
  obtain ⟨elaborated, _, h⟩ := eval_bind_ok (run_finish_ok h)
  obtain ⟨⟨⟩, verified, h⟩ := eval_bind_ok h
  cases h
  exact verify_elaborated_ok.mp (eval_kLift_err_ok verified)

def Verified (p e : KProgram) : Prop :=
  ∃ resolved decls,
    __kayo_fn_resolved_program p = .ok (.ok resolved) ∧
    __kayo_fn_strip_pub (__kayo_fn_program_items resolved) = .ok decls ∧
    __kayo_fn_agrees_program e resolved = .ok true ∧
    __kayo_fn_verify_module decls e = .ok (.ok ())

theorem check_program_elaborated_verified {p checked e}
    (h : __kayo_fn_check_program_elaborated p = .ok (.ok (checked, e))) : Verified p e := by
  unfold __kayo_fn_check_program_elaborated at h
  obtain ⟨_, -, h⟩ := eval_bind_ok (run_finish_ok h)
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨resolved, resolves, h⟩ := eval_bind_ok h
  obtain ⟨decls, strips, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  obtain ⟨elaborated, elaborates, h⟩ := eval_bind_ok h
  obtain ⟨_, -, h⟩ := eval_bind_ok h
  cases h
  exact ⟨resolved, decls, eval_lift_err_ok resolves, eval_kLift_ok strips,
    elaborated_module_verified (eval_lift_err_ok elaborates)⟩

theorem check_program_typed_verified {p checked}
    (h : __kayo_fn_check_program_typed p = .ok (.ok checked)) :
    ∃ e, __kayo_fn_check_program_elaborated p = .ok (.ok (checked, e)) ∧ Verified p e := by
  unfold __kayo_fn_check_program_typed at h
  obtain ⟨⟨c, e⟩, elaborated, h⟩ := eval_bind_ok (run_finish_ok h)
  cases h
  have accepted := eval_lift_err_ok elaborated
  exact ⟨e, accepted, check_program_elaborated_verified accepted⟩

theorem check_program_verified {p out}
    (h : __kayo_fn_check_program p = .ok (.ok out)) :
    ∃ checked e,
      __kayo_fn_check_program_elaborated p = .ok (.ok (checked, e)) ∧ Verified p e := by
  unfold __kayo_fn_check_program at h
  obtain ⟨⟨checked, e⟩, elaborated, _⟩ := eval_bind_ok (run_finish_ok h)
  have accepted := eval_lift_err_ok elaborated
  exact ⟨checked, e, accepted, check_program_elaborated_verified accepted⟩

theorem str_cmp_refl (a : String) : compare a a = .eq := Std.ReflCmp.compare_self

theorem int_cmp_refl (a : Int) : compare a a = .eq := Std.ReflCmp.compare_self

theorem type_cmp_refl : (a : KType) → __kayo_cmp_KType a a = .eq
  | .Unit | .Bool | .U8 | .U16 | .U32 | .U64 | .I64 | .U256 | .F32 | .F64 | .Int | .Str | .Bytes
  | .Any | .Conflict => rfl
  | .Named n => str_cmp_refl n
  | .NatLit n => int_cmp_refl n
  | .LiteralRange lo hi => by
    simp only [__kayo_cmp_KType, KayoCmp.kCmp, int_cmp_refl]
  | .MachineStep a | .MachineTapes a => by simp only [__kayo_cmp_KType, type_cmp_refl a]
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
  | .MachineStep a | .MachineTapes a => NatRefl a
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
  | .F64, _ | .Int, _ | .Str, _ | .Bytes, _ | .Any, _ | .Conflict, _ | .LiteralRange _ _, _
  | .Named _, _ => by
    simp only [__kayo_fn_ty_eq, type_beq_refl, ↓reduceIte]
    rfl
  | .NatLit _, h | .NatAdd _ _, h | .NatSub _ _, h | .NatMul _ _, h => h
  | .MachineStep a, h | .MachineTapes a, h => ty_eq_refl a h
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

end KayoLangProofs.VerifySoundness
