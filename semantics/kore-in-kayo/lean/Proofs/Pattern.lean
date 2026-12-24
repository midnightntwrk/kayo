import Spec.Normalize
import Spec.NormalizeEqns
import Proofs.Fold

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open KayoSpec
namespace KoreProofs

def LitFixed (s : String) : Prop := __kayo_fn_print_lit s = .ok s

def PrintsTo (lit : String → Prop) (r : String) : Prop :=
  ∀ s, __kayo_fn_print_lit r = .ok s → lit s

mutual
def NormalAt (lit : String → Prop) : Nat → KorePattern → Prop
  | 0, _ => False
  | n + 1, p =>
    match p with
    | .ElemVar _ | .SetVar _ | .Top _ | .Bottom _ => True
    | .App a => NormalAppAt lit n a
    | .StrLit s | .Dv _ s => lit s
    | .Not _ x | .Exists _ _ x | .Forall _ _ x | .Mu _ x | .Nu _ x | .Ceil _ _ x | .Floor _ _ x
    | .Next _ x => NormalAt lit n x
    | .And _ [x, y] | .Or _ [x, y] | .Implies _ x y | .Iff _ x y | .Equals _ _ x y | .In _ _ x y
    | .Rewrites _ x y => NormalAt lit n x ∧ NormalAt lit n y
    | _ => False
def NormalAppAt (lit : String → Prop) : Nat → KoreApp → Prop
  | 0, _ => False
  | n + 1, .App _ _ ps => ∀ x ∈ ps, NormalAt lit n x
end

mutual
def LitsAt (lit : String → Prop) : Nat → KorePattern → Prop
  | 0, _ => True
  | n + 1, p =>
    match p with
    | .ElemVar _ | .SetVar _ | .Top _ | .Bottom _ => True
    | .App a => LitsAppAt lit n a
    | .StrLit s | .Dv _ s => lit s
    | .Not _ x | .Exists _ _ x | .Forall _ _ x | .Mu _ x | .Nu _ x | .Ceil _ _ x | .Floor _ _ x
    | .Next _ x => LitsAt lit n x
    | .Implies _ x y | .Iff _ x y | .Equals _ _ x y | .In _ _ x y
    | .Rewrites _ x y => LitsAt lit n x ∧ LitsAt lit n y
    | .And _ ps | .Or _ ps | .LeftAssoc (.App _ _ ps) | .RightAssoc (.App _ _ ps) =>
      ∀ x ∈ ps, LitsAt lit n x
def LitsAppAt (lit : String → Prop) : Nat → KoreApp → Prop
  | 0, _ => True
  | n + 1, .App _ _ ps => ∀ x ∈ ps, LitsAt lit n x
end

theorem normalAt_succ (lit : String → Prop) (n : Nat) :
    (∀ p, NormalAt lit n p → NormalAt lit (n + 1) p) ∧
    (∀ a, NormalAppAt lit n a → NormalAppAt lit (n + 1) a) := by
  induction n with
  | zero => exact ⟨fun _ h => by simp [NormalAt] at h, fun _ h => by simp [NormalAppAt] at h⟩
  | succ n ih =>
    constructor
    · intro p h
      cases p
      case And s xs =>
        rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;>
          first | exact h.elim | exact ⟨ih.1 _ h.1, ih.1 _ h.2⟩
      case Or s xs =>
        rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;>
          first | exact h.elim | exact ⟨ih.1 _ h.1, ih.1 _ h.2⟩
      all_goals simp only [NormalAt] at h ⊢
      all_goals first
        | exact h
        | exact ih.1 _ h
        | exact ⟨ih.1 _ h.1, ih.1 _ h.2⟩
        | exact ih.2 _ h
    · intro a h
      cases a with
      | App f ss ps => exact fun x hx => ih.1 x (h x hx)

theorem normalAt_le {lit : String → Prop} {n m : Nat} (hnm : n ≤ m) {p : KorePattern}
    (h : NormalAt lit n p) : NormalAt lit m p := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (normalAt_succ lit _).1 p ih

theorem normalAppAt_le {lit : String → Prop} {n m : Nat} (hnm : n ≤ m) {a : KoreApp}
    (h : NormalAppAt lit n a) : NormalAppAt lit m a := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (normalAt_succ lit _).2 a ih

theorem normalAt_bound {lit : String → Prop} (ys : List KorePattern)
    (h : ∀ z ∈ ys, ∃ m, NormalAt lit m z) : ∃ m, ∀ z ∈ ys, NormalAt lit m z := by
  induction ys with
  | nil => exact ⟨0, fun _ hz => nomatch hz⟩
  | cons y ys ih =>
    obtain ⟨m1, h1⟩ := h y List.mem_cons_self
    obtain ⟨m2, h2⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    refine ⟨m1 + m2, fun z hz => ?_⟩
    cases hz with
    | head => exact normalAt_le (Nat.le_add_right _ _) h1
    | tail _ hz => exact normalAt_le (Nat.le_add_left _ _) (h2 z hz)

theorem junction_pair (conj : Bool) (s : KoreSort) (x y : KorePattern) :
    __kayo_fn_junction conj s [x, y] = .ok (if conj then .And s [x, y] else .Or s [x, y]) := by
  cases conj <;> rfl

theorem norm_list_fixed (n : Nat) (xs : List KorePattern)
    (h : ∀ x ∈ xs, __kayo_fn_norm_pat_fuel n x = .ok x) :
    KayoProg.run (List.foldlM (fun acc x => (do let e ← __kayo_req_norm_pat x; pure (acc ++ [e]) :
      KayoBody kayo_norm_patIn kayo_norm_patOut Empty (List KorePattern))) ([] : List KorePattern) xs)
      (runFuel kayo_norm_pat_step n) = .ok xs :=
  run_map_fixed (fun x => __kayo_req_norm_pat x) _ xs []
    (fun x hx => by rw [norm_pat_request_run]; exact h x hx)

theorem norm_list_ok (n : Nat) (xs ys : List KorePattern)
    (h : KayoProg.run (List.foldlM (fun acc x => (do let e ← __kayo_req_norm_pat x; pure (acc ++ [e]) :
      KayoBody kayo_norm_patIn kayo_norm_patOut Empty (List KorePattern))) ([] : List KorePattern) xs)
      (runFuel kayo_norm_pat_step n) = .ok ys) :
    ∀ z ∈ ys, ∃ x ∈ xs, __kayo_fn_norm_pat_fuel n x = .ok z := by
  obtain ⟨zs, rfl, hzs⟩ := run_map_ok (fun x => __kayo_req_norm_pat x) _ xs [] ys h
  intro z hz
  obtain ⟨x, hx, hxz⟩ := hzs z (by simpa using hz)
  exact ⟨x, hx, by rw [← norm_pat_request_run]; exact hxz⟩

theorem norm_fixed_aux (n : Nat) :
    (∀ p, NormalAt LitFixed n p → __kayo_fn_norm_pat_fuel n p = .ok p) ∧
    (∀ a, NormalAppAt LitFixed n a → __kayo_fn_norm_app_fuel n a = .ok a) := by
  induction n with
  | zero => exact ⟨fun _ h => by simp [NormalAt] at h, fun _ h => by simp [NormalAppAt] at h⟩
  | succ n ih =>
    obtain ⟨ihp, iha⟩ := ih
    constructor
    · intro p h
      rw [norm_pat_succ]
      cases p
      case And s xs =>
        rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> first | exact h.elim | skip
        have hf := norm_list_fixed n [x, y] (fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact ihp _ h.1
          · exact ihp _ h.2)
        simp only [__kayo_body_norm_pat, KayoProg.run_bind, KayoProg.run_pure, KayoProg.run_lift, hf,
          junction_pair]
        rfl
      case Or s xs =>
        rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> first | exact h.elim | skip
        have hf := norm_list_fixed n [x, y] (fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact ihp _ h.1
          · exact ihp _ h.2)
        simp only [__kayo_body_norm_pat, KayoProg.run_bind, KayoProg.run_pure, KayoProg.run_lift, hf,
          junction_pair]
        rfl
      all_goals simp only [NormalAt] at h
      all_goals first
        | rfl
        | (simp only [__kayo_body_norm_pat, KayoProg.run_bind, KayoProg.run_pure, KayoProg.run_lift,
            norm_pat_request_run, norm_app_request_run, ihp _ h]; done)
        | (simp only [__kayo_body_norm_pat, KayoProg.run_bind, KayoProg.run_pure, KayoProg.run_lift,
            norm_pat_request_run, norm_app_request_run, ihp _ h.1, ihp _ h.2]; done)
        | (simp only [__kayo_body_norm_pat, KayoProg.run_bind, KayoProg.run_pure, KayoProg.run_lift,
            norm_pat_request_run, norm_app_request_run, iha _ h]; done)
        | (simp only [__kayo_body_norm_pat, KayoProg.run_bind, KayoProg.run_pure, KayoProg.run_lift,
            show __kayo_fn_print_lit _ = _ from h]; done)
    · intro a h
      rw [norm_app_succ]
      cases a with
      | App f ss ps =>
        have hf := norm_list_fixed n ps (fun x hx => ihp x (h x hx))
        simp only [__kayo_body_norm_app, KayoProg.run_bind, KayoProg.run_pure, hf]

theorem norm_pat_fixed {n fuel : Nat} {p : KorePattern} (h : NormalAt LitFixed n p)
    (hn : n ≤ fuel) : __kayo_fn_norm_pat_fuel fuel p = .ok p :=
  (norm_fixed_aux fuel).1 p (normalAt_le hn h)

theorem norm_app_fixed {n fuel : Nat} {a : KoreApp} (h : NormalAppAt LitFixed n a)
    (hn : n ≤ fuel) : __kayo_fn_norm_app_fuel fuel a = .ok a :=
  (norm_fixed_aux fuel).2 a (normalAppAt_le hn h)

theorem chain_junction_normal {lit : String → Prop} (conj : Bool) (s : KoreSort) (m k : Nat) :
    ∀ (ps : List KorePattern) (q : KorePattern),
      __kayo_fn_chain_junction_fuel k conj s ps = .ok q → (∀ z ∈ ps, NormalAt lit m z) →
      NormalAt lit (m + ps.length + 1) q := by
  induction k with
  | zero => intro ps q h; cases h
  | succ k ih =>
    intro ps q h hps
    rw [chain_junction_succ] at h
    rcases ps with _ | ⟨p, _ | ⟨p2, rest⟩⟩
    · cases conj <;> cases h <;> simp [NormalAt]
    · have e : q = p := by cases h; rfl
      subst e
      exact normalAt_le (by omega) (hps q List.mem_cons_self)
    · have hrest := fun r hr =>
        ih (p2 :: rest) r hr (fun z hz => hps z (List.mem_cons_of_mem _ hz))
      have hp : NormalAt lit (m + (p2 :: rest).length + 1) p :=
        normalAt_le (by omega) (hps p List.mem_cons_self)
      cases conj <;>
        simp only [__kayo_body_chain_junction, run_bind_outcome, KayoProg.run_pure,
          chain_junction_request_run, outcome_bind_ok, Outcome.ok.injEq, Bool.false_eq_true,
          ↓reduceIte] at h <;>
        obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := h <;>
        exact (show NormalAt lit _ p ∧ NormalAt lit _ r from ⟨hp, hrest r hr⟩)

theorem junction_normal {lit : String → Prop} (conj : Bool) (s : KoreSort) (m : Nat)
    (ps : List KorePattern) (q : KorePattern) (h : __kayo_fn_junction conj s ps = .ok q)
    (hps : ∀ z ∈ ps, NormalAt lit m z) : ∃ m', NormalAt lit m' q := by
  rcases ps with _ | ⟨p, _ | ⟨p2, rest⟩⟩
  · cases conj <;> cases h <;> exact ⟨1, by simp [NormalAt]⟩
  · have hp := hps p List.mem_cons_self
    cases conj <;> cases h <;>
      first
        | exact ⟨m + 2, show NormalAt lit (m + 1) p ∧ NormalAt lit (m + 1) (.Top s) from
            ⟨normalAt_le (Nat.le_succ _) hp, trivial⟩⟩
        | exact ⟨m + 2, show NormalAt lit (m + 1) p ∧ NormalAt lit (m + 1) (.Bottom s) from
            ⟨normalAt_le (Nat.le_succ _) hp, trivial⟩⟩
  · have e : __kayo_fn_junction conj s (p :: p2 :: rest)
        = __kayo_fn_chain_junction conj s (p :: p2 :: rest) := by
      cases conj <;>
        simp only [__kayo_fn_junction, KayoProg.run_bind, KayoProg.run_pure, KayoProg.run_lift,
          Bool.false_eq_true, ↓reduceIte]
    rw [e] at h
    exact ⟨_, chain_junction_normal conj s m defaultFuel _ q h hps⟩

theorem chain_right_normal {lit : String → Prop} (f : String) (ss : List KoreSort) (m k : Nat) :
    ∀ (ps : List KorePattern) (q : KorePattern),
      __kayo_fn_chain_right_fuel k f ss ps = .ok q → (∀ z ∈ ps, NormalAt lit m z) →
      NormalAt lit (m + 2 * ps.length + 2) q := by
  induction k with
  | zero => intro ps q h; cases h
  | succ k ih =>
    intro ps q h hps
    rw [chain_right_succ] at h
    rcases ps with _ | ⟨p, _ | ⟨p2, rest⟩⟩
    · cases h; simp [NormalAt, NormalAppAt]
    · have e : q = p := by cases h; rfl
      subst e
      exact normalAt_le (by omega) (hps q List.mem_cons_self)
    · have hrest := fun r hr =>
        ih (p2 :: rest) r hr (fun z hz => hps z (List.mem_cons_of_mem _ hz))
      have hp : NormalAt lit (m + 2 * (p2 :: rest).length + 2) p :=
        normalAt_le (by omega) (hps p List.mem_cons_self)
      simp only [__kayo_body_chain_right, run_bind_outcome, KayoProg.run_pure,
        chain_right_request_run, outcome_bind_ok, Outcome.ok.injEq] at h
      obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩ := h
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact hrest _ hr

theorem assoc_left_normal {lit : String → Prop} (f : String) (ss : List KoreSort) (m : Nat) :
    ∀ (xs : List KorePattern) (acc : KorePattern) (k : Nat), m ≤ k → NormalAt lit k acc →
      (∀ z ∈ xs, NormalAt lit m z) →
      NormalAt lit (k + 2 * xs.length)
        (xs.foldl (fun acc y => KorePattern.App (KoreApp.App f ss [acc, y])) acc) := by
  intro xs
  induction xs with
  | nil => intro acc k _ h _; exact h
  | cons y ys ih =>
    intro acc k hk hacc hxs
    have step : NormalAt lit (k + 2) (KorePattern.App (KoreApp.App f ss [acc, y])) := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hacc
      · exact normalAt_le hk (hxs _ List.mem_cons_self)
    have := ih _ (k + 2) (by omega) step (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons, show k + 2 * (ys.length + 1) = k + 2 + 2 * ys.length by omega]
    exact this

theorem assoc_normal {lit : String → Prop} (leftward : Bool) (f : String) (ss : List KoreSort)
    (m : Nat) (ps : List KorePattern) (q : KorePattern)
    (h : __kayo_fn_assoc leftward f ss ps = .ok q) (hps : ∀ z ∈ ps, NormalAt lit m z) :
    ∃ m', NormalAt lit m' q := by
  rcases ps with _ | ⟨x, xs⟩
  · cases h; exact ⟨2, by simp [NormalAt, NormalAppAt]⟩
  · cases leftward
    · have e : __kayo_fn_assoc false f ss (x :: xs) = __kayo_fn_chain_right f ss (x :: xs) := by
        simp only [__kayo_fn_assoc, KayoProg.run_lift, Bool.false_eq_true, ↓reduceIte]
      rw [e] at h
      exact ⟨_, chain_right_normal f ss m defaultFuel _ q h hps⟩
    · have e : __kayo_fn_assoc true f ss (x :: xs)
          = .ok (xs.foldl (fun acc y => KorePattern.App (KoreApp.App f ss [acc, y])) x) := by
        simp only [__kayo_fn_assoc, KayoProg.run_bind, KayoProg.run_pure, ↓reduceIte]
        exact run_fold_pure _ _ xs x
      rw [e] at h
      cases h
      exact ⟨_, assoc_left_normal f ss m xs x m (Nat.le_refl _) (hps x List.mem_cons_self)
        (fun z hz => hps z (List.mem_cons_of_mem _ hz))⟩

theorem norm_out_aux (lit : String → Prop) (n : Nat) :
    (∀ p q, __kayo_fn_norm_pat_fuel n p = .ok q → LitsAt (PrintsTo lit) n p →
      ∃ m, NormalAt lit m q) ∧
    (∀ a b, __kayo_fn_norm_app_fuel n a = .ok b → LitsAppAt (PrintsTo lit) n a →
      ∃ m, NormalAppAt lit m b) := by
  induction n with
  | zero => exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | succ n ih =>
    obtain ⟨ihp, iha⟩ := ih
    have ihl : ∀ xs ys : List KorePattern,
        (∀ z ∈ ys, ∃ x ∈ xs, __kayo_fn_norm_pat_fuel n x = .ok z) →
        (∀ x ∈ xs, LitsAt (PrintsTo lit) n x) → ∃ m, ∀ z ∈ ys, NormalAt lit m z :=
      fun xs ys h hl => normalAt_bound ys (fun z hz => by
        obtain ⟨x, hx, hxz⟩ := h z hz
        exact ihp x z hxz (hl x hx))
    constructor
    · intro p q h hl
      rw [norm_pat_succ] at h
      cases p
      case LeftAssoc a =>
        cases a with
        | App f ss ps =>
          simp only [__kayo_body_norm_pat, run_bind_outcome, KayoProg.run_pure, KayoProg.run_lift,
            outcome_bind_ok, outcome_ok_bind] at h
          obtain ⟨ys, hys, h⟩ := h
          obtain ⟨m, hm⟩ := ihl ps ys (norm_list_ok n ps ys hys) hl
          exact assoc_normal true f ss m ys q h hm
      case RightAssoc a =>
        cases a with
        | App f ss ps =>
          simp only [__kayo_body_norm_pat, run_bind_outcome, KayoProg.run_pure, KayoProg.run_lift,
            outcome_bind_ok, outcome_ok_bind] at h
          obtain ⟨ys, hys, h⟩ := h
          obtain ⟨m, hm⟩ := ihl ps ys (norm_list_ok n ps ys hys) hl
          exact assoc_normal false f ss m ys q h hm
      case And s xs =>
        simp only [__kayo_body_norm_pat, run_bind_outcome, KayoProg.run_pure, KayoProg.run_lift,
          outcome_bind_ok, outcome_ok_bind] at h
        obtain ⟨ys, hys, h⟩ := h
        obtain ⟨m, hm⟩ := ihl xs ys (norm_list_ok n xs ys hys) hl
        exact junction_normal true s m ys q h hm
      case Or s xs =>
        simp only [__kayo_body_norm_pat, run_bind_outcome, KayoProg.run_pure, KayoProg.run_lift,
          outcome_bind_ok, outcome_ok_bind] at h
        obtain ⟨ys, hys, h⟩ := h
        obtain ⟨m, hm⟩ := ihl xs ys (norm_list_ok n xs ys hys) hl
        exact junction_normal false s m ys q h hm
      all_goals
        simp only [__kayo_body_norm_pat, run_bind_outcome, KayoProg.run_pure, KayoProg.run_lift,
          norm_pat_request_run, norm_app_request_run, outcome_bind_ok, outcome_ok_bind,
          Outcome.ok.injEq] at h
      all_goals simp only [LitsAt] at hl
      all_goals first
        | (cases h; exact ⟨1, trivial⟩)
        | (obtain ⟨c, hc, h⟩ := h; cases h; exact ⟨1, hl c hc⟩)
        | (obtain ⟨b, hb, h⟩ := h; cases h
           obtain ⟨m, hm⟩ := iha _ _ hb hl
           exact ⟨m + 1, hm⟩)
        | (obtain ⟨x', hx, h⟩ := h; cases h
           obtain ⟨m, hm⟩ := ihp _ _ hx hl
           exact ⟨m + 1, hm⟩)
        | (obtain ⟨x', hx, y', hy, h⟩ := h; cases h
           obtain ⟨m1, hm1⟩ := ihp _ _ hx hl.1
           obtain ⟨m2, hm2⟩ := ihp _ _ hy hl.2
           exact ⟨m1 + m2 + 1, normalAt_le (Nat.le_add_right _ _) hm1,
             normalAt_le (Nat.le_add_left _ _) hm2⟩)
    · intro a b h hl
      rw [norm_app_succ] at h
      cases a with
      | App f ss ps =>
        simp only [__kayo_body_norm_app, run_bind_outcome, KayoProg.run_pure, outcome_bind_ok,
          outcome_ok_bind, Outcome.ok.injEq] at h
        obtain ⟨ys, hys, h⟩ := h
        cases h
        obtain ⟨m, hm⟩ := ihl ps ys (norm_list_ok n ps ys hys) hl
        exact ⟨m + 1, hm⟩

theorem litsAt_of_forall {lit : String → Prop} (hlit : ∀ s, lit s) (n : Nat) :
    (∀ p, LitsAt lit n p) ∧ (∀ a, LitsAppAt lit n a) := by
  induction n with
  | zero => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | succ n ih =>
    constructor
    · intro p
      cases p
      case LeftAssoc a => cases a; exact fun x _ => ih.1 x
      case RightAssoc a => cases a; exact fun x _ => ih.1 x
      all_goals simp only [LitsAt]
      all_goals first
        | trivial
        | exact hlit _
        | exact ih.1 _
        | exact ih.2 _
        | exact ⟨ih.1 _, ih.1 _⟩
        | exact fun x _ => ih.1 x
    · intro a
      cases a
      exact fun x _ => ih.1 x

theorem norm_pat_out {lit : String → Prop} {fuel : Nat} {p q : KorePattern}
    (h : __kayo_fn_norm_pat_fuel fuel p = .ok q) (hl : LitsAt (PrintsTo lit) fuel p) :
    ∃ m, NormalAt lit m q :=
  (norm_out_aux lit fuel).1 p q h hl

end KoreProofs
