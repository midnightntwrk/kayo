module

@[expose] public section
namespace KayoSpec

inductive KayoRes (α : Type) where
  | ok : α → KayoRes α
  | refused : String → KayoRes α
  deriving Repr, BEq

def KayoRes.bind {α β : Type} : KayoRes α → (α → KayoRes β) → KayoRes β
  | .ok a, f => f a
  | .refused e, _ => .refused e

instance : Monad KayoRes where
  pure := .ok
  bind := KayoRes.bind

instance {α : Type} : Inhabited (KayoRes α) where
  default := .refused "default"

inductive KayoOpt (α : Type) where
  | ok : α → KayoOpt α
  | propNone : KayoOpt α
  | refused : String → KayoOpt α
  deriving Repr, BEq

def KayoOpt.bind {α β : Type} : KayoOpt α → (α → KayoOpt β) → KayoOpt β
  | .ok a, f => f a
  | .propNone, _ => .propNone
  | .refused e, _ => .refused e

instance : Monad KayoOpt where
  pure := .ok
  bind := KayoOpt.bind

instance {α : Type} : Inhabited (KayoOpt α) where
  default := .propNone

inductive KayoErr (ε α : Type) where
  | ok : α → KayoErr ε α
  | propErr : ε → KayoErr ε α
  | refused : String → KayoErr ε α
  deriving Repr, BEq

def KayoErr.bind {ε α β : Type} : KayoErr ε α → (α → KayoErr ε β) → KayoErr ε β
  | .ok a, f => f a
  | .propErr e, _ => .propErr e
  | .refused c, _ => .refused c

instance {ε : Type} : Monad (KayoErr ε) where
  pure := .ok
  bind := KayoErr.bind

instance {ε α : Type} : Inhabited (KayoErr ε α) where
  default := .refused "default"

class KayoLift (m : Type → Type) where
  kLift : {α : Type} → KayoRes α → m α
  kRefuse : {α : Type} → String → m α

instance : KayoLift KayoRes where
  kLift r := r
  kRefuse c := .refused c

instance : KayoLift KayoOpt where
  kLift
    | .ok a => .ok a
    | .refused c => .refused c
  kRefuse c := .refused c

instance {ε : Type} : KayoLift (KayoErr ε) where
  kLift
    | .ok a => .ok a
    | .refused c => .refused c
  kRefuse c := .refused c

def kayoFinishOpt {α : Type} : KayoOpt (Option α) → KayoRes (Option α)
  | .ok v => .ok v
  | .propNone => .ok .none
  | .refused c => .refused c

def kayoFinishErr {ε α : Type} : KayoErr ε (Except ε α) → KayoRes (Except ε α)
  | .ok v => .ok v
  | .propErr e => .ok (.error e)
  | .refused c => .refused c

def kayoUnwrapOpt {α : Type} : Option α → KayoOpt α
  | .some v => .ok v
  | .none => .propNone

def kayoUnwrapErr {ε α : Type} : Except ε α → KayoErr ε α
  | .ok v => .ok v
  | .error e => .propErr e

instance : LawfulMonad KayoRes := LawfulMonad.mk' KayoRes
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

instance : LawfulMonad KayoOpt := LawfulMonad.mk' KayoOpt
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

instance {ε : Type} : LawfulMonad (KayoErr ε) := LawfulMonad.mk' (KayoErr ε)
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

section
variable {α β : Type} {m : Type → Type} [Monad m]

def kayoFilterMapGather [LawfulMonad m] (xs : List α) (f : α → m (Option β)) : m (List β) :=
  xs.foldlM (fun acc x => do
    match ← f x with
    | none => pure acc
    | some y => pure (acc ++ [y])) []

def kayoFilterMapGatherFast [LawfulMonad m] (xs : List α) (f : α → m (Option β)) : m (List β) :=
  xs.filterMapM f

variable [LawfulMonad m]

theorem gatherAux (xs : List α) (f : α → m (Option β)) (acc : List β) :
    xs.foldlM (fun a x => do
      match ← f x with
      | none => pure a
      | some y => pure (a ++ [y])) acc =
    (fun ys => acc ++ ys) <$> xs.filterMapM f := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldlM_cons, List.filterMapM_cons, bind_assoc, map_bind]
    congr 1
    funext z
    cases z <;> simp [ih, Functor.map_map]

theorem kayoFilterMapGather_eq (xs : List α) (f : α → m (Option β)) :
    kayoFilterMapGather xs f = xs.filterMapM f := by
  simp [kayoFilterMapGather, gatherAux]

@[csimp] theorem kayoFilterMapGather_eq_fast :
    @kayoFilterMapGather = @kayoFilterMapGatherFast := by
  funext α β m inst law xs f
  exact kayoFilterMapGather_eq xs f

end

@[simp] theorem KayoRes.pure_eq_ok {α : Type} (a : α) : (pure a : KayoRes α) = .ok a := rfl
@[simp] theorem KayoRes.ok_bind {α β : Type} (a : α) (f : α → KayoRes β) : (KayoRes.ok a >>= f) = f a := rfl
@[simp] theorem KayoRes.refused_bind {α β : Type} (c : String) (f : α → KayoRes β) :
    (KayoRes.refused c >>= f) = .refused c := rfl
@[simp] theorem KayoRes.kLift_eq {α : Type} (r : KayoRes α) : (KayoLift.kLift r : KayoRes α) = r := rfl
@[simp] theorem KayoRes.kRefuse_eq {α : Type} (c : String) :
    (KayoLift.kRefuse c : KayoRes α) = .refused c := rfl
@[simp] theorem KayoRes.bind_ok {α : Type} (x : KayoRes α) : (x >>= KayoRes.ok) = x := by
  cases x <;> rfl
theorem KayoRes.bind_eq_ok_iff {α β : Type} (x : KayoRes α) (f : α → KayoRes β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, ha, h⟩ => KayoRes.ok.inj ha ▸ h⟩
  | refused c => exact ⟨nofun, nofun⟩

@[simp] theorem KayoErr.pure_eq_ok {ε α : Type} (a : α) : (pure a : KayoErr ε α) = .ok a := rfl
@[simp] theorem KayoErr.ok_bind {ε α β : Type} (a : α) (f : α → KayoErr ε β) :
    (KayoErr.ok a >>= f) = f a := rfl
@[simp] theorem KayoErr.propErr_bind {ε α β : Type} (e : ε) (f : α → KayoErr ε β) :
    (KayoErr.propErr e >>= f) = .propErr e := rfl
@[simp] theorem KayoErr.refused_bind {ε α β : Type} (c : String) (f : α → KayoErr ε β) :
    (KayoErr.refused c >>= f) = .refused c := rfl
@[simp] theorem KayoErr.bind_ok {ε α : Type} (x : KayoErr ε α) : (x >>= KayoErr.ok) = x := by
  cases x <;> rfl
theorem KayoErr.bind_eq_ok_iff {ε α β : Type} (x : KayoErr ε α) (f : α → KayoErr ε β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, ha, h⟩ => KayoErr.ok.inj ha ▸ h⟩
  | propErr e => exact ⟨nofun, nofun⟩
  | refused c => exact ⟨nofun, nofun⟩
theorem KayoErr.kLift_eq_ok_iff {ε α : Type} (r : KayoRes α) (a : α) :
    (KayoLift.kLift r : KayoErr ε α) = .ok a ↔ r = .ok a := by
  cases r with
  | ok v => exact ⟨fun h => congrArg KayoRes.ok (KayoErr.ok.inj h), fun h => congrArg KayoErr.ok (KayoRes.ok.inj h)⟩
  | refused c => exact ⟨nofun, nofun⟩
theorem kayoUnwrapErr_eq_ok_iff {ε α : Type} (r : Except ε α) (a : α) :
    kayoUnwrapErr r = .ok a ↔ r = .ok a := by
  cases r with
  | ok v => exact ⟨fun h => congrArg Except.ok (KayoErr.ok.inj h), fun h => congrArg KayoErr.ok (Except.ok.inj h)⟩
  | error e => exact ⟨nofun, nofun⟩
theorem kayoFinishErr_eq_ok_iff {ε α : Type} (x : KayoErr ε (Except ε α)) (r : Except ε α) :
    kayoFinishErr x = .ok r ↔ x = .ok r ∨ ∃ e, x = .propErr e ∧ r = .error e := by
  cases x with
  | ok v =>
    exact ⟨fun h => .inl (congrArg KayoErr.ok (KayoRes.ok.inj h)),
      fun h => h.elim (fun h => congrArg KayoRes.ok (KayoErr.ok.inj h)) nofun⟩
  | propErr e =>
    exact ⟨fun h => .inr ⟨e, rfl, (KayoRes.ok.inj h).symm⟩,
      fun h => h.elim nofun fun ⟨_, he, hr⟩ => hr ▸ KayoErr.propErr.inj he ▸ rfl⟩
  | refused c => exact ⟨nofun, fun h => h.elim nofun nofun⟩

inductive Outcome (α : Type) where
  | ok : α → Outcome α
  | refused : String → Outcome α
  | timeout : Outcome α
  deriving Repr, DecidableEq

def FuelLawValid (run : Nat → Outcome Bool) : Prop :=
  (∃ k, run k = .ok true) ∧ (∀ k, run k = .timeout ∨ run k = .ok true)

theorem fuelLawValid_eventually (run : Nat → Outcome Bool)
    (mono : ∀ ⦃n m : Nat⦄, n ≤ m → run n ≠ .timeout → run m = run n)
    (valid : FuelLawValid run) : ∃ n, ∀ m, n ≤ m → run m = .ok true := by
  obtain ⟨⟨n, hn⟩, _⟩ := valid
  refine ⟨n, ?_⟩
  intro m h
  rw [mono h (by rw [hn]; intro e; cases e), hn]

def tagOutcome {α β : Type} (tag : α → β) : Outcome α → Outcome β
  | .ok v => .ok (tag v)
  | .refused c => .refused c
  | .timeout => .timeout

def Outcome.bind {α β : Type} : Outcome α → (α → Outcome β) → Outcome β
  | .ok a, f => f a
  | .refused c, _ => .refused c
  | .timeout, _ => .timeout

instance : Monad Outcome where
  pure := .ok
  bind := Outcome.bind

instance : LawfulMonad Outcome := LawfulMonad.mk' Outcome
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

instance : KayoLift Outcome where
  kLift
    | .ok a => .ok a
    | .refused c => .refused c
  kRefuse := .refused

variable {σ α : Type}

def Refines (f g : σ → Outcome α) : Prop :=
  ∀ s, f s ≠ .timeout → g s = f s

def FuelMono (run : Nat → σ → Outcome α) : Prop :=
  ∀ ⦃n m⦄, n ≤ m → Refines (run n) (run m)

def runFuel (step : (σ → Outcome α) → σ → Outcome α) : Nat → σ → Outcome α
  | 0 => fun _ => .timeout
  | n + 1 => step (runFuel step n)

theorem runFuel_mono_of_step_mono (step : (σ → Outcome α) → σ → Outcome α)
    (mono : ∀ f g, Refines f g → Refines (step f) (step g)) : FuelMono (runFuel step) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; exact False.elim (h rfl)
  | succ n ih =>
    intro m h
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ m => exact mono _ _ (ih (Nat.le_of_succ_le_succ h))

end KayoSpec
