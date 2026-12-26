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
  | gaveUp (passed discards : Nat)
  | falsified (witness : String) (shrinkSteps : Nat) (seed : UInt64)
  deriving BEq, Repr

structure Property where
  Input : Type
  generate : Gen (Option Input)
  shrink : Input → List Input
  check : Input → Option Bool
  render : Input → String
  [shrinkSearch : ShrinkSearch shrink]

class Testable {P : Sort _} (p : P) where
  property : Property

export Testable (property)

instance (p : Property) : Testable p := ⟨p⟩

variable {α : Type}

def forAllWith (gen : Gen α) (smaller : α → List α) (render : α → String)
    (p : α → Bool) [ShrinkSearch smaller] : Property :=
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
  verdict : Thunk (Option Bool)
  ok : verdict.get = (body x).check inner

def Property.Sample.draw (body : α → Property) (cfg : GenConfig) (rng : Rng) (x : α) :
    Option (Property.Sample body) :=
  let p := body x
  (p.generate.run cfg rng).1.map fun inner =>
    ⟨x, cfg, rng, inner, Thunk.mk fun _ => p.check inner, rfl⟩

def Property.Sample.replace {body : α → Property} (s : Property.Sample body)
    (y : (body s.x).Input) : Property.Sample body :=
  ⟨s.x, s.cfg, s.rng, y, Thunk.mk fun _ => (body s.x).check y, rfl⟩

private theorem findSome_filterMap {β γ : Type} (xs : List α) (g : α → Option β) (f : β → Option γ) :
    (xs.filterMap g).findSome? f = xs.findSome? (fun x => (g x).bind f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : g x <;> simp [h, ih, List.findSome?_cons]

def Property.quantify [Arbitrary α] [Shrinkable α] [Repr α] (body : α → Property) : Property where
  Input := Property.Sample body
  generate := ⟨fun cfg r =>
    let (x, r) := (arbitrary : Gen α).run cfg r
    let (inner, next) := r.split
    (Property.Sample.draw body cfg inner x, next)⟩
  shrink s :=
    let p := body s.x
    (Shrinkable.shrink s.x).filterMap (Property.Sample.draw body s.cfg s.rng) ++
      (p.shrink s.inner).map s.replace
  shrinkSearch := {
    find? := fun s f =>
      (shrinkFind? s.x fun x => (Property.Sample.draw body s.cfg s.rng x).bind f).orElse fun _ =>
        (body s.x).shrinkSearch.find? s.inner (f ∘ s.replace)
    correct := by
      intro β s f
      simp only [Option.orElse_eq_or, shrinkFind?_eq, List.findSome?_append, findSome_filterMap,
        List.findSome?_map, (body s.x).shrinkSearch.correct]
  }
  check s := s.verdict.get
  render s :=
    let rest := (body s.x).render s.inner
    if rest.isEmpty then reprStr s.x else reprStr s.x ++ ", " ++ rest

example [Arbitrary α] [Shrinkable α] [Repr α] (body : α → Property)
    (s : Property.Sample body) : (Property.quantify body).check s = s.verdict.get := rfl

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
    match p.shrinkSearch.find? x.val p.failure? with
    | none => (x, n)
    | some y => minimize fuel y (n + 1)

theorem minimize_succ (fuel : Nat) (x : p.Failure) (n : Nat) :
    p.minimize (fuel + 1) x n =
      match (p.shrink x.val).findSome? p.failure? with
      | none => (x, n)
      | some y => p.minimize fuel y (n + 1) := by
  rw [minimize, p.shrinkSearch.correct]

inductive SearchResult where
  | passed (accepted : List p.Input)
  | gaveUp (passed discards : Nat)
  | falsified (failure : p.Failure) (steps : Nat) (trial : Nat)

def searchFrom (cfg : Config) :
    Nat → Nat → Rng → List p.Input → Nat → Nat → p.SearchResult
  | 0, _, _, _, passed, discarded => .gaveUp passed discarded
  | fuel + 1, i, rng, accepted, passed, discarded =>
    let draw := p.generate.run { size := i % (cfg.maxSize + 1), guards := cfg.guards } rng
    let discard : Unit → p.SearchResult := fun _ =>
      if discarded + 1 ≥ cfg.maxDiscards then .gaveUp passed (discarded + 1)
      else searchFrom cfg fuel (i + 1) draw.2 accepted passed (discarded + 1)
    match draw.1 with
    | none => discard ()
    | some x =>
      match h : p.check x with
      | some false =>
        let (failure, steps) := p.minimize cfg.maxShrinks ⟨x, h⟩ 0
        .falsified failure steps (i + 1)
      | some true =>
        if passed + 1 = cfg.tests then .passed (x :: accepted)
        else searchFrom cfg fuel (i + 1) draw.2 (x :: accepted) (passed + 1) discarded
      | none => discard ()

def search (cfg : Config) : p.SearchResult :=
  if cfg.tests = 0 then .gaveUp 0 0
  else p.searchFrom cfg (cfg.tests + cfg.maxDiscards) 0 ⟨cfg.seed⟩ [] 0 0

theorem searchFrom_passed (cfg : Config) :
    ∀ fuel i rng accepted passed discarded {xs : List p.Input},
      accepted.length = passed → (∀ x ∈ accepted, p.check x = some true) →
      p.searchFrom cfg fuel i rng accepted passed discarded = .passed xs →
      xs.length = cfg.tests ∧ ∀ x ∈ xs, p.check x = some true
  | 0, _, _, _, _, _, _, _, _, h => by simp [searchFrom] at h
  | fuel + 1, i, rng, accepted, passed, discarded, xs, hl, hc, h => by
    simp only [searchFrom] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact searchFrom_passed cfg fuel _ _ _ _ _ hl hc h
      | (rename_i x _ hx hn
         cases h
         refine ⟨by simp only [List.length_cons]; omega, fun y hy => ?_⟩
         rcases List.mem_cons.mp hy with rfl | hy
         · exact hx
         · exact hc y hy)
      | (rename_i x _ hx hn
         refine searchFrom_passed cfg fuel _ _ _ _ _ (by simp only [List.length_cons]; omega)
           (fun y hy => ?_) h
         rcases List.mem_cons.mp hy with rfl | hy
         · exact hx
         · exact hc y hy)

theorem search_passed (cfg : Config) {xs : List p.Input} (h : p.search cfg = .passed xs) :
    xs.length = cfg.tests ∧ 0 < cfg.tests ∧ ∀ x ∈ xs, p.check x = some true := by
  unfold search at h
  split at h
  · cases h
  · have := p.searchFrom_passed cfg _ _ _ _ _ _ rfl (by simp) h
    exact ⟨this.1, by omega, this.2⟩

def run (cfg : Config) : CheckResult × Option p.Input :=
  match p.search cfg with
  | .passed xs => (.passed xs.length, none)
  | .gaveUp n d => (.gaveUp n d, none)
  | .falsified x steps _ => (.falsified (p.render x.val) steps cfg.seed, some x.val)

theorem run_passed (cfg : Config) {n : Nat} {x : Option p.Input}
    (h : p.run cfg = (.passed n, x)) :
    ∃ xs, p.search cfg = .passed xs ∧ xs.length = cfg.tests ∧ n = cfg.tests ∧ 0 < cfg.tests ∧
      ∀ x ∈ xs, p.check x = some true := by
  unfold run at h
  split at h
  · rename_i xs hs
    cases h
    have := p.search_passed cfg hs
    exact ⟨xs, hs, this.1, this.1, this.2⟩
  · cases h
  · cases h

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

private inductive SearchSummary where
  | passed (count : Nat)
  | gaveUp (passed discards : Nat)
  | falsified (failure : p.Failure) (steps trial : Nat)

private def SearchResult.summarize : p.SearchResult → p.SearchSummary
  | .passed xs => .passed xs.length
  | .gaveUp n d => .gaveUp n d
  | .falsified x steps trial => .falsified x steps trial

private def searchSummaryFrom (cfg : Config) :
    Nat → Nat → Rng → Nat → Nat → p.SearchSummary
  | 0, _, _, passed, discarded => .gaveUp passed discarded
  | fuel + 1, i, rng, passed, discarded =>
    let (input, next) := p.generate.run { size := i % (cfg.maxSize + 1), guards := cfg.guards } rng
    match input with
    | none =>
      if discarded + 1 ≥ cfg.maxDiscards then .gaveUp passed (discarded + 1)
      else searchSummaryFrom cfg fuel (i + 1) next passed (discarded + 1)
    | some x =>
      match h : p.check x with
      | some false =>
        let (failure, steps) := p.minimize cfg.maxShrinks ⟨x, h⟩ 0
        .falsified failure steps (i + 1)
      | some true =>
        if passed + 1 = cfg.tests then .passed (passed + 1)
        else searchSummaryFrom cfg fuel (i + 1) next (passed + 1) discarded
      | none =>
        if discarded + 1 ≥ cfg.maxDiscards then .gaveUp passed (discarded + 1)
        else searchSummaryFrom cfg fuel (i + 1) next passed (discarded + 1)

private theorem searchSummaryFrom_eq (cfg : Config) (fuel i : Nat) (rng : Rng)
    (accepted : List p.Input) (passed discarded : Nat) (h : accepted.length = passed) :
    p.searchSummaryFrom cfg fuel i rng passed discarded =
      SearchResult.summarize p (p.searchFrom cfg fuel i rng accepted passed discarded) := by
  induction fuel generalizing i rng accepted passed discarded with
  | zero => rfl
  | succ fuel ih =>
    cases hd : p.generate.run { size := i % (cfg.maxSize + 1), guards := cfg.guards } rng with
    | mk input next =>
      have discard_eq :
          (if discarded + 1 ≥ cfg.maxDiscards then SearchSummary.gaveUp passed (discarded + 1)
           else p.searchSummaryFrom cfg fuel (i + 1) next passed (discarded + 1)) =
          SearchResult.summarize p
            (if discarded + 1 ≥ cfg.maxDiscards then .gaveUp passed (discarded + 1)
             else p.searchFrom cfg fuel (i + 1) next accepted passed (discarded + 1)) := by
        split
        · rfl
        · exact ih _ _ _ _ _ h
      cases input with
      | none => simpa only [searchSummaryFrom, searchFrom, hd] using discard_eq
      | some x =>
        simp only [searchSummaryFrom, searchFrom, hd]
        split
        · rfl
        · split
          · simp [SearchResult.summarize, h]
          · exact ih _ _ (x :: accepted) _ _ (by simp [h])
        · exact discard_eq

private def searchSummary (cfg : Config) : p.SearchSummary :=
  if cfg.tests = 0 then .gaveUp 0 0
  else p.searchSummaryFrom cfg (cfg.tests + cfg.maxDiscards) 0 ⟨cfg.seed⟩ 0 0

private theorem searchSummary_eq (cfg : Config) :
    p.searchSummary cfg = SearchResult.summarize p (p.search cfg) := by
  unfold searchSummary search
  split
  · rfl
  · exact p.searchSummaryFrom_eq cfg _ _ _ [] 0 0 rfl

@[inline] private def runWithTrial (cfg : Config) : (CheckResult × Option p.Input) × Option Nat :=
  match p.searchSummary cfg with
  | .passed n => ((.passed n, none), none)
  | .gaveUp n d => ((.gaveUp n d, none), none)
  | .falsified x steps trial => ((.falsified (p.render x.val) steps cfg.seed, some x.val), some trial)

private theorem runWithTrial_eq (cfg : Config) :
    p.runWithTrial cfg = (p.run cfg, p.falsifyingTrial cfg) := by
  unfold runWithTrial run falsifyingTrial
  rw [p.searchSummary_eq]
  cases p.search cfg <;> rfl

@[no_expose] def checkWithTrial (cfg : Config) : CheckResult × Option Nat :=
  let (result, trial) := p.runWithTrial cfg
  (result.1, trial)

theorem checkWithTrial_eq (cfg : Config) :
    p.checkWithTrial cfg = ((p.run cfg).1, p.falsifyingTrial cfg) := by
  simp [checkWithTrial, runWithTrial_eq]

@[no_expose] def runFast (cfg : Config) : CheckResult × Option p.Input :=
  (p.runWithTrial cfg).1

@[csimp] theorem run_eq_fast : run = runFast := by
  funext p cfg
  simp [runFast, runWithTrial_eq]

@[no_expose] def falsifyingTrialFast (cfg : Config) : Option Nat :=
  match p.searchSummary cfg with
  | .falsified _ _ trial => some trial
  | _ => none

@[csimp] theorem falsifyingTrial_eq_fast : falsifyingTrial = falsifyingTrialFast := by
  funext p cfg
  unfold falsifyingTrialFast falsifyingTrial
  rw [p.searchSummary_eq]
  cases p.search cfg <;> rfl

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

theorem check_passed {P : Sort _} (cfg : Config) (p : P) [h : Testable p] {n : Nat}
    (hc : check cfg p = .passed n) :
    ∃ xs, h.property.search cfg = .passed xs ∧ xs.length = cfg.tests ∧ n = cfg.tests ∧
      0 < cfg.tests ∧ ∀ x ∈ xs, h.property.check x = some true :=
  h.property.run_passed cfg (x := (h.property.run cfg).2) (Prod.ext hc rfl)

/-- info: 'KayoPlausible.check_passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_passed

def falsifyingTrial {P : Sort _} (cfg : Config) (p : P) [h : Testable p] : Option Nat :=
  h.property.falsifyingTrial cfg

end KayoPlausible
