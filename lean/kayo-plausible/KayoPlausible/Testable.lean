module

public import KayoPlausible.Arbitrary
public import KayoPlausible.Shrink

@[expose] public section
namespace KayoPlausible

structure Config where
  tests : Nat := 500
  maxDiscards : Nat := 1000
  maxSize : Nat := 100
  maxShrinks : Nat := 256
  seed : UInt64 := 42
  guards : GuardDict := {}
  deriving Repr

inductive CheckResult where
  | passed (tests : Nat)
  | gaveUp (discards : Nat)
  | falsified (witness : String) (shrinkSteps : Nat) (seed : UInt64)
  deriving BEq, Repr

structure Property where
  Input : Type
  generate : Gen (Option Input)
  shrink : Input → List Input
  check : Input → Option Bool
  render : Input → String

class Testable {P : Sort _} (p : P) where
  property : Property

export Testable (property)

instance (p : Property) : Testable p := ⟨p⟩

variable {α : Type}

def forAllWith (gen : Gen α) (smaller : α → List α) (render : α → String)
    (p : α → Bool) : Property :=
  ⟨α, some <$> gen, smaller, fun x => some (p x), render⟩

def forAll [Arbitrary α] [Shrinkable α] [Repr α] (p : α → Bool) : Property :=
  forAllWith arbitrary shrink reprStr p

def Property.constant (b : Option Bool) : Property :=
  ⟨Unit, pure (some ()), fun _ => [], fun _ => b, fun _ => ""⟩

instance (b : Bool) : Testable b := ⟨Property.constant (some b)⟩

instance (priority := low) (p : Prop) [Decidable p] : Testable p :=
  ⟨Property.constant (some (decide p))⟩

instance (pre post : Prop) [Decidable pre] [h : Testable post] : Testable (pre → post) :=
  ⟨if pre then h.property else Property.constant none⟩

structure Property.Sample (body : α → Property) where
  x : α
  cfg : GenConfig
  rng : Rng
  inner : (body x).Input

def Property.Sample.draw (body : α → Property) (cfg : GenConfig) (rng : Rng) (x : α) :
    Option (Property.Sample body) :=
  ((body x).generate.run cfg rng).1.map fun inner => ⟨x, cfg, rng, inner⟩

def Property.quantify [Arbitrary α] [Shrinkable α] [Repr α] (body : α → Property) : Property where
  Input := Property.Sample body
  generate := ⟨fun cfg r =>
    let (x, r) := (arbitrary : Gen α).run cfg r
    let (inner, next) := r.split
    (Property.Sample.draw body cfg inner x, next)⟩
  shrink s :=
    (Shrinkable.shrink s.x).filterMap (Property.Sample.draw body s.cfg s.rng) ++
      ((body s.x).shrink s.inner).map fun y => { s with inner := y }
  check s := (body s.x).check s.inner
  render s :=
    let rest := (body s.x).render s.inner
    if rest.isEmpty then reprStr s.x else reprStr s.x ++ ", " ++ rest

instance [Arbitrary α] [Shrinkable α] [Repr α] (p : α → Prop)
    [h : ∀ x, Testable (p x)] : Testable (∀ x, p x) :=
  ⟨Property.quantify fun x => (h x).property⟩

instance [Arbitrary α] [Shrinkable α] [Repr α] {β : Type} (f : α → β)
    [h : ∀ x, Testable (f x)] : Testable f :=
  ⟨Property.quantify fun x => (h x).property⟩

instance (priority := high) [Arbitrary α] [Shrinkable α] [Repr α] (p : α → Bool) :
    Testable p := ⟨forAll p⟩

namespace Property

variable (p : Property)

def Failure := { x : p.Input // p.check x = some false }

def failure? (x : p.Input) : Option p.Failure :=
  if h : p.check x = some false then some ⟨x, h⟩ else none

def minimize : Nat → p.Failure → Nat → p.Failure × Nat
  | 0, x, n => (x, n)
  | fuel + 1, x, n =>
    match (p.shrink x.val).findSome? p.failure? with
    | none => (x, n)
    | some y => minimize fuel y (n + 1)

inductive SearchResult where
  | passed (tests : Nat)
  | gaveUp (discards : Nat)
  | falsified (failure : p.Failure) (steps : Nat) (trial : Nat)

def search (cfg : Config) : p.SearchResult := Id.run do
  let mut rng : Rng := ⟨cfg.seed⟩
  let mut passed := 0
  let mut discarded := 0
  for i in [:cfg.tests + cfg.maxDiscards] do
    if passed == cfg.tests then break
    let (input, next) :=
      p.generate.run { size := i % (cfg.maxSize + 1), guards := cfg.guards } rng
    rng := next
    if let some x := input then
      match h : p.check x with
      | some false =>
        let (failure, steps) := p.minimize cfg.maxShrinks ⟨x, h⟩ 0
        return .falsified failure steps (i + 1)
      | some true =>
        passed := passed + 1
        continue
      | none => pure ()
    discarded := discarded + 1
    if discarded >= cfg.maxDiscards then return .gaveUp discarded
  return if passed == 0 then .gaveUp discarded else .passed passed

def run (cfg : Config) : CheckResult × Option p.Input :=
  match p.search cfg with
  | .passed n => (.passed n, none)
  | .gaveUp n => (.gaveUp n, none)
  | .falsified x steps _ => (.falsified (p.render x.val) steps cfg.seed, some x.val)

def falsifyingTrial (cfg : Config) : Option Nat :=
  match p.search cfg with
  | .falsified _ _ trial => some trial
  | _ => none

theorem run_sound (cfg : Config) {x : p.Input} {w : String} {k : Nat} {seed : UInt64}
    (h : p.run cfg = (.falsified w k seed, some x)) :
    p.check x = some false ∧ w = p.render x := by
  unfold run at h
  split at h <;> simp_all
  rename_i y _ _ _
  rw [← h.2]
  exact ⟨y.property, h.1.1.symm⟩

end Property

def falsify [Arbitrary α] [Shrinkable α] [Repr α] (cfg : Config) (p : α → Bool) :
    CheckResult × Option α :=
  (forAll p).run cfg

theorem falsify_sound [Arbitrary α] [Shrinkable α] [Repr α] (cfg : Config) (p : α → Bool)
    {x : α} {w : String} {k : Nat} {seed : UInt64}
    (h : falsify cfg p = (.falsified w k seed, some x)) : p x = false :=
  Option.some.inj ((forAll p).run_sound cfg h).1

def check {P : Sort _} (cfg : Config) (p : P) [h : Testable p] : CheckResult :=
  (h.property.run cfg).1

def falsifyingTrial {P : Sort _} (cfg : Config) (p : P) [h : Testable p] : Option Nat :=
  h.property.falsifyingTrial cfg

end KayoPlausible
