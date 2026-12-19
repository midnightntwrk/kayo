module
public import KayoPrelude
meta import Lean.Elab.Command

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
def defaultFuel : Nat := 4096

structure KayoBody (σ τ ε α : Type) where
  eval : (σ → Outcome τ) → Outcome (Except ε α)
  stable : ∀ f g, Refines f g → eval f ≠ .timeout → eval g = eval f

namespace KayoBody
variable {σ τ ε α β : Type}

def constVal (v : Outcome (Except ε α)) : KayoBody σ τ ε α :=
  ⟨fun _ => v, fun _ _ _ _ => rfl⟩

def bind (x : KayoBody σ τ ε α) (k : α → KayoBody σ τ ε β) : KayoBody σ τ ε β where
  eval f := match x.eval f with
    | .ok (.ok a) => (k a).eval f
    | .ok (.error e) => .ok (.error e)
    | .refused c => .refused c
    | .timeout => .timeout
  stable := by
    intro f g h ne
    have e := x.stable f g h (by intro ht; rw [ht] at ne; exact ne rfl)
    rw [e]
    cases hx : x.eval f with
    | ok v =>
      cases v with
      | ok a => rw [hx] at ne; exact (k a).stable f g h ne
      | error => rfl
    | _ => rfl

instance : Monad (KayoBody σ τ ε) where
  pure a := constVal (.ok (.ok a))
  bind := bind

instance : KayoLift (KayoBody σ τ ε) where
  kLift
    | .ok v => pure v
    | .refused c => constVal (.refused c)
  kRefuse c := constVal (.refused c)

def lift
    (v : Outcome α) : KayoBody σ τ ε α :=
  match v with
  | .ok a => pure a
  | .refused c => constVal (.refused c)
  | .timeout => constVal .timeout

def request (s : σ) : KayoBody σ τ ε τ where
  eval f := (lift (f s) : KayoBody σ τ ε τ).eval f
  stable := by
    intro f g h ne
    have he := h s (by intro ht; rw [ht] at ne; exact ne rfl)
    rw [he]
    cases f s <;> rfl

def opt : Option α → KayoBody σ τ Unit α
  | some v => pure v
  | none => constVal (.ok (.error ()))

def err : Except ε α → KayoBody σ τ ε α
  | .ok v => pure v
  | .error e => constVal (.ok (.error e))

def finish (x : KayoBody σ τ ε α) (prop : ε → α) : KayoBody σ τ Empty α where
  eval f := match x.eval f with
    | .ok (.ok a) => .ok (.ok a)
    | .ok (.error e) => .ok (.ok (prop e))
    | .refused c => .refused c
    | .timeout => .timeout
  stable := by
    intro f g h ne
    rw [x.stable f g h (by intro ht; rw [ht] at ne; exact ne rfl)]

def run (x : KayoBody σ τ Empty α) (f : σ → Outcome τ) : Outcome α :=
  match x.eval f with
  | .ok (.ok a) => .ok a
  | .ok (.error e) => nomatch e
  | .refused c => .refused c
  | .timeout => .timeout

theorem mono (body : σ → KayoBody σ τ Empty τ) (f g : σ → Outcome τ)
    (h : Refines f g) : Refines (fun s => (body s).run f) (fun s => (body s).run g) := by
  intro s ne
  simp only [run] at *
  rw [(body s).stable f g h (by intro ht; rw [ht] at ne; exact ne rfl)]

end KayoBody
structure __KayoHooks where
  __dummy : Unit := ()
  deriving Repr

def __KayoHooks.empty : __KayoHooks := {}


end KayoSpec
run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}"
