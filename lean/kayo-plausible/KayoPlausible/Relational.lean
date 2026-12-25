module

public import KayoPlausible.Testable

@[expose] public section
namespace KayoPlausible

class ArbitrarySuchThat {α : Type} (P : α → Prop) where
  generate : Gen (Option { x // P x })
  shrink : { x // P x } → List { x // P x } := fun _ => []

instance {α : Type} {P : α → Prop} [g : ArbitrarySuchThat P] : Shrinkable { x // P x } :=
  ⟨g.shrink⟩

structure StepGen (State : Type) (step : State → Option State) where
  initial : Gen (Option State)
  shrinkInitial : State → List State

namespace StepGen

variable {State : Type} {step : State → Option State} (g : StepGen State step)

def paths : Gen (Option (State × Nat)) := do
  let depth ← Gen.chooseNat 0 (← Gen.size)
  return (← g.initial).map (·, depth)

def shrinkPath (path : State × Nat) : List (State × Nat) :=
  (shrinkNat path.2).map (path.1, ·) ++ (g.shrinkInitial path.1).map (·, path.2)

def advance (step : State → Option State) (s : State) : Nat → State
  | 0 => s
  | k + 1 => match step s with
    | none => s
    | some t => advance step t k

def endpoints (step : State → Option State) (path : State × Nat) : State × State :=
  (path.1, advance step path.1 path.2)

theorem advance_preserves (P : State → Prop)
    (preserve : ∀ s t, step s = some t → P s → P t)
    (s : State) (n : Nat) (h : P s) : P (advance step s n) := by
  induction n generalizing s with
  | zero => exact h
  | succ _ ih =>
    cases hs : step s with
    | none => simpa [advance, hs] using h
    | some t => simpa [advance, hs] using ih t (preserve s t hs h)

def edge (step : State → Option State) (s : State) (k : Nat) : Option (State × State) :=
  (step s).map fun t =>
    advance (fun (_, b) => (step b).map (b, ·)) (s, t) k

theorem edge_sound {s a b : State} {k : Nat}
    (h : edge step s k = some (a, b)) : step a = some b := by
  obtain ⟨t, ht, hp⟩ := Option.map_eq_some_iff.mp h
  change (fun p : State × State => step p.1 = some p.2) (a, b)
  rw [← hp]
  refine advance_preserves (fun p : State × State => step p.1 = some p.2) ?_ _ _ ht
  intro p q hq _
  obtain ⟨_, hu, rfl⟩ := Option.map_eq_some_iff.mp hq
  exact hu

def reachable : Gen (Option (State × State)) := (·.map (endpoints step)) <$> g.paths

def adjacent : Gen (Option (State × State)) := (·.bind fun (s, n) => edge step s n) <$> g.paths

def onPaths (project : State × Nat → Option (State × State))
    (law : State → State → Option Bool) (render : State → State → String) : Property where
  Input := State × Nat
  generate := g.paths
  shrink := g.shrinkPath
  check path := (project path).bind fun (s, t) => law s t
  render path := ((project path).map fun (s, t) => render s t).getD ""

def onReachable (law : State → State → Bool) (render : State → State → String) : Property :=
  g.onPaths (some ∘ endpoints step) (fun s t => some (law s t)) render

def onStep (law : State → State → Option Bool) (render : State → State → String) : Property :=
  g.onPaths (fun (s, n) => edge step s n) law render

def invariant (inv : State → Bool) (render : State → State → String) : Property :=
  g.onPaths (fun (s, n) => some (if inv s then (edge step s n).getD (s, s) else (s, s)))
    (fun s t => some (inv s && inv t)) render

end StepGen
end KayoPlausible
