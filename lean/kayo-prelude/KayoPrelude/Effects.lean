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
