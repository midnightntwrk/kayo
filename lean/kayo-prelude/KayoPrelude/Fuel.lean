module

public import KayoPrelude.Effects

@[expose] public section
namespace KayoSpec

def defaultFuel : Nat := 4096

inductive KayoProg (σ τ ε α : Type) : Type where
  | done : Outcome (Except ε α) → KayoProg σ τ ε α
  | req : σ → (τ → KayoProg σ τ ε α) → KayoProg σ τ ε α

abbrev KayoBody := KayoProg

namespace KayoProg
variable {σ τ ε α β : Type}

def constVal (v : Outcome (Except ε α)) : KayoProg σ τ ε α := .done v

def bind (x : KayoProg σ τ ε α) (k : α → KayoProg σ τ ε β) : KayoProg σ τ ε β :=
  match x with
  | .done (.ok (.ok a)) => k a
  | .done (.ok (.error e)) => .done (.ok (.error e))
  | .done (.refused c) => .done (.refused c)
  | .done .timeout => .done .timeout
  | .req s cont => .req s (fun t => bind (cont t) k)

instance : Monad (KayoProg σ τ ε) where
  pure a := .done (.ok (.ok a))
  bind := bind

instance : LawfulMonad (KayoProg σ τ ε) :=
  LawfulMonad.mk' (KayoProg σ τ ε)
    (id_map := by
      intro α x
      induction x with
      | done v =>
        cases v with
        | ok r => cases r <;> rfl
        | _ => rfl
      | req s k ih =>
        change KayoProg.req s (fun t => id <$> k t) = _
        exact congrArg (KayoProg.req s) (funext ih))
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := by
      intro α β γ x f g
      induction x with
      | done v =>
        cases v with
        | ok r => cases r <;> rfl
        | _ => rfl
      | req s k ih => exact congrArg (KayoProg.req s) (funext ih))

instance : KayoLift (KayoProg σ τ ε) where
  kLift
    | .ok v => .done (.ok (.ok v))
    | .refused c => .done (.refused c)
  kRefuse c := .done (.refused c)

def lift (v : Outcome α) : KayoProg σ τ ε α :=
  match v with
  | .ok a => .done (.ok (.ok a))
  | .refused c => .done (.refused c)
  | .timeout => .done .timeout

def request (s : σ) : KayoProg σ τ ε τ :=
  .req s (fun t => .done (.ok (.ok t)))

def opt : Option α → KayoProg σ τ Unit α
  | some v => .done (.ok (.ok v))
  | none => .done (.ok (.error ()))

def err : Except ε α → KayoProg σ τ ε α
  | .ok v => .done (.ok (.ok v))
  | .error e => .done (.ok (.error e))

def finish (x : KayoProg σ τ ε α) (prop : ε → α) : KayoProg σ τ Empty α :=
  match x with
  | .done (.ok (.ok a)) => .done (.ok (.ok a))
  | .done (.ok (.error e)) => .done (.ok (.ok (prop e)))
  | .done (.refused c) => .done (.refused c)
  | .done .timeout => .done .timeout
  | .req s cont => .req s (fun t => finish (cont t) prop)

def eval : KayoProg σ τ ε α → (σ → Outcome τ) → Outcome (Except ε α)
  | .done v, _ => v
  | .req s cont, f =>
    match f s with
    | .ok t => (cont t).eval f
    | .refused c => .refused c
    | .timeout => .timeout

theorem eval_constVal (v : Outcome (Except ε α)) (f : σ → Outcome τ) :
    (constVal v).eval f = v := rfl

theorem eval_pure (a : α) (f : σ → Outcome τ) :
    (pure a : KayoProg σ τ ε α).eval f = .ok (.ok a) := rfl

theorem eval_bind (x : KayoProg σ τ ε α) (k : α → KayoProg σ τ ε β) (f : σ → Outcome τ) :
    (bind x k).eval f =
      match x.eval f with
      | .ok (.ok a) => (k a).eval f
      | .ok (.error e) => .ok (.error e)
      | .refused c => .refused c
      | .timeout => .timeout := by
  induction x with
  | done v =>
    cases v with
    | ok r => cases r <;> rfl
    | refused c => rfl
    | timeout => rfl
  | req s cont ih =>
    simp only [bind, eval]
    cases f s with
    | ok t => exact ih t
    | refused c => rfl
    | timeout => rfl

theorem eval_bind_op (x : KayoProg σ τ ε α) (k : α → KayoProg σ τ ε β) (f : σ → Outcome τ) :
    (x >>= k).eval f =
      match x.eval f with
      | .ok (.ok a) => (k a).eval f
      | .ok (.error e) => .ok (.error e)
      | .refused c => .refused c
      | .timeout => .timeout :=
  eval_bind x k f

theorem eval_finish (x : KayoProg σ τ ε α) (prop : ε → α) (f : σ → Outcome τ) :
    (finish x prop).eval f =
      match x.eval f with
      | .ok (.ok a) => .ok (.ok a)
      | .ok (.error e) => .ok (.ok (prop e))
      | .refused c => .refused c
      | .timeout => .timeout := by
  induction x with
  | done v =>
    cases v with
    | ok r => cases r <;> rfl
    | refused c => rfl
    | timeout => rfl
  | req s cont ih =>
    simp only [finish, eval]
    cases f s with
    | ok t => exact ih t
    | refused c => rfl
    | timeout => rfl

theorem eval_request (s : σ) (f : σ → Outcome τ) :
    (request s : KayoProg σ τ ε τ).eval f =
      match f s with
      | .ok t => .ok (.ok t)
      | .refused c => .refused c
      | .timeout => .timeout := by
  simp only [request, eval]

theorem eval_lift (v : Outcome α) (f : σ → Outcome τ) :
    (lift v : KayoProg σ τ ε α).eval f =
      match v with
      | .ok a => .ok (.ok a)
      | .refused c => .refused c
      | .timeout => .timeout := by
  cases v <;> rfl

theorem eval_kLift (v : KayoRes α) (f : σ → Outcome τ) :
    (KayoLift.kLift v : KayoProg σ τ ε α).eval f =
      match v with
      | .ok a => .ok (.ok a)
      | .refused c => .refused c := by
  cases v <;> rfl

theorem eval_kRefuse (c : String) (f : σ → Outcome τ) :
    (KayoLift.kRefuse c : KayoProg σ τ ε α).eval f = .refused c := rfl

theorem eval_opt (o : Option α) (f : σ → Outcome τ) :
    (opt o : KayoProg σ τ Unit α).eval f =
      match o with
      | some a => .ok (.ok a)
      | none => .ok (.error ()) := by
  cases o <;> rfl

theorem eval_err (e : Except ε α) (f : σ → Outcome τ) :
    (err e : KayoProg σ τ ε α).eval f =
      match e with
      | .ok a => .ok (.ok a)
      | .error errVal => .ok (.error errVal) := by
  cases e <;> rfl

theorem eval_stable (x : KayoProg σ τ ε α) (f g : σ → Outcome τ)
    (h : Refines f g) (ne : x.eval f ≠ .timeout) : x.eval g = x.eval f := by
  induction x with
  | done v => rfl
  | req s cont ih =>
    simp only [eval] at ne ⊢
    have hs : f s ≠ .timeout := by intro ht; rw [ht] at ne; exact ne rfl
    rw [h s hs]
    cases hfs : f s with
    | ok t => rw [hfs] at ne; exact ih t ne
    | refused c => rfl
    | timeout => exact absurd hfs hs

def run (x : KayoProg σ τ Empty α) (f : σ → Outcome τ) : Outcome α :=
  match x.eval f with
  | .ok (.ok a) => .ok a
  | .ok (.error e) => nomatch e
  | .refused c => .refused c
  | .timeout => .timeout

theorem run_pure (a : α) (f : σ → Outcome τ) :
    (pure a : KayoProg σ τ Empty α).run f = .ok a := rfl

theorem run_lift (v : Outcome α) (f : σ → Outcome τ) :
    (lift v : KayoProg σ τ Empty α).run f = v := by
  cases v <;> rfl

theorem run_kLift (v : KayoRes α) (f : σ → Outcome τ) :
    (KayoLift.kLift v : KayoProg σ τ Empty α).run f =
      match v with
      | .ok a => .ok a
      | .refused c => .refused c := by
  cases v <;> rfl

theorem run_kRefuse (c : String) (f : σ → Outcome τ) :
    (KayoLift.kRefuse c : KayoProg σ τ Empty α).run f = .refused c := rfl

theorem run_request (s : σ) (f : σ → Outcome τ) :
    (request s : KayoProg σ τ Empty τ).run f = f s := by
  simp only [run, eval_request]
  cases f s <;> rfl

theorem run_bind (x : KayoProg σ τ Empty α) (k : α → KayoProg σ τ Empty β) (f : σ → Outcome τ) :
    (x >>= k).run f =
      match x.run f with
      | .ok a => (k a).run f
      | .refused c => .refused c
      | .timeout => .timeout := by
  change (bind x k).run f = _
  simp only [run, eval_bind]
  cases hx : x.eval f with
  | ok r => cases r with | ok a => rfl | error e => nomatch e
  | refused c => rfl
  | timeout => rfl

theorem run_finish (x : KayoProg σ τ ε α) (prop : ε → α) (f : σ → Outcome τ) :
    (finish x prop).run f =
      match x.eval f with
      | .ok (.ok a) => .ok a
      | .ok (.error e) => .ok (prop e)
      | .refused c => .refused c
      | .timeout => .timeout := by
  simp only [run, eval_finish]
  cases hx : x.eval f with
  | ok r => cases r <;> rfl
  | refused c => rfl
  | timeout => rfl

theorem mono (body : σ → KayoProg σ τ Empty τ) (f g : σ → Outcome τ)
    (h : Refines f g) : Refines (fun s => (body s).run f) (fun s => (body s).run g) := by
  intro s ne
  simp only [run] at *
  rw [(body s).eval_stable f g h (by intro ht; rw [ht] at ne; exact ne rfl)]

end KayoProg

namespace KayoBody
variable {σ τ ε α β : Type}
abbrev constVal (v : Outcome (Except ε α)) : KayoBody σ τ ε α := KayoProg.constVal v
abbrev bind (x : KayoBody σ τ ε α) (k : α → KayoBody σ τ ε β) : KayoBody σ τ ε β := KayoProg.bind x k
abbrev lift (v : Outcome α) : KayoBody σ τ ε α := KayoProg.lift v
abbrev request (s : σ) : KayoBody σ τ ε τ := KayoProg.request s
abbrev opt (o : Option α) : KayoBody σ τ Unit α := KayoProg.opt o
abbrev err (e : Except ε α) : KayoBody σ τ ε α := KayoProg.err e
abbrev finish (x : KayoBody σ τ ε α) (prop : ε → α) : KayoBody σ τ Empty α := KayoProg.finish x prop
abbrev eval (x : KayoBody σ τ ε α) (f : σ → Outcome τ) : Outcome (Except ε α) := KayoProg.eval x f
abbrev run (x : KayoBody σ τ Empty α) (f : σ → Outcome τ) : Outcome α := KayoProg.run x f
abbrev mono (body : σ → KayoBody σ τ Empty τ) (f g : σ → Outcome τ) (h : Refines f g) :=
  KayoProg.mono body f g h
end KayoBody

theorem defaultFuel_ge_four : 4 ≤ defaultFuel := by decide
theorem defaultFuel_succ : ∃ k : Nat, defaultFuel = k + 1 :=
  ⟨defaultFuel - 1, by have := defaultFuel_ge_four; omega⟩
theorem defaultFuel_four : ∃ k : Nat, defaultFuel = k + 4 :=
  ⟨defaultFuel - 4, by have := defaultFuel_ge_four; omega⟩

def irMachineStepLimit : Nat := 10000
def irMachineDispatcherFuel : Nat := irMachineStepLimit + 1

namespace KayoProg
variable {σ τ ε α β : Type}

theorem run_map_ret (x : KayoProg σ τ Empty α) (f : σ → Outcome τ) (g : α → β) :
    (do let v ← x; pure (g v) : KayoProg σ τ Empty β).run f = tagOutcome g (x.run f) := by
  rw [run_bind]
  cases x.run f <;> rfl

theorem eval_request_bind (s : σ) (k : τ → KayoProg σ τ ε α) (f : σ → Outcome τ) :
    (bind (request s) k).eval f =
      match f s with
      | .ok t => (k t).eval f
      | .refused c => .refused c
      | .timeout => .timeout := by
  rw [eval_bind, eval_request]
  cases f s <;> rfl

end KayoProg

end KayoSpec
