module

@[expose] public section
namespace KayoSpec

universe u v
variable {σ : Type u} {R : σ → σ → Prop} {a b c : σ} {I : σ → Prop}

inductive Star (R : σ → σ → Prop) : σ → σ → Prop where
  | refl {a : σ} : Star R a a
  | step {a b c : σ} : R a b → Star R b c → Star R a c

def Plus (R : σ → σ → Prop) (a b : σ) : Prop := ∃ c, R a c ∧ Star R c b

inductive StepsN (R : σ → σ → Prop) : Nat → σ → σ → Prop where
  | zero {a : σ} : StepsN R 0 a a
  | succ {n : Nat} {a b c : σ} : R a b → StepsN R n b c → StepsN R (n + 1) a c

def Terminal (R : σ → σ → Prop) (a : σ) : Prop := ∀ ⦃b⦄, ¬R a b

theorem Star.trans (ab : Star R a b) (bc : Star R b c) : Star R a c := by
  induction ab with
  | refl => exact bc
  | step h _ ih => exact .step h (ih bc)

theorem StepsN.star {n : Nat} (h : StepsN R n a b) : Star R a b := by
  induction h with
  | zero => exact .refl
  | succ h _ ih => exact .step h ih

theorem Terminal.eq_of_star (ha : Terminal R a) (ab : Star R a b) : a = b := by
  cases ab with
  | refl => rfl
  | step h _ => exact False.elim (ha h)

def Preserved (R : σ → σ → Prop) (I : σ → Prop) : Prop :=
  ∀ ⦃a b⦄, R a b → I a → I b

theorem Star.preserved (ab : Star R a b) (inv : Preserved R I) (ha : I a) : I b := by
  induction ab with
  | refl => exact ha
  | step h _ ih => exact ih (inv h ha)

structure KayoRefinement {α : Type u} {β : Type v}
    (impl : α → α → Prop) (spec : β → β → Prop) (Rel : α → β → Prop) : Prop where
  step : ∀ ⦃x x' y⦄, impl x x' → Rel x y → ∃ y', Star spec y y' ∧ Rel x' y'

namespace KayoRefinement
variable {α : Type u} {β : Type v} {impl : α → α → Prop} {spec : β → β → Prop}
  {Rel : α → β → Prop}

theorem star (sim : KayoRefinement impl spec Rel) {x x' : α} {y : β}
    (path : Star impl x x') (related : Rel x y) : ∃ y', Star spec y y' ∧ Rel x' y' := by
  induction path generalizing y with
  | refl => exact ⟨_, .refl, related⟩
  | step h _ ih =>
    obtain ⟨_, first, mid⟩ := sim.step h related
    obtain ⟨_, rest, last⟩ := ih mid
    exact ⟨_, first.trans rest, last⟩

theorem preserves (sim : KayoRefinement impl spec Rel) {P : β → Prop} (inv : Preserved spec P) :
    Preserved impl (fun x => ∃ y, Rel x y ∧ P y) := by
  rintro x x' h ⟨y, related, hy⟩
  obtain ⟨y', path, related'⟩ := sim.step h related
  exact ⟨y', related', path.preserved inv hy⟩

end KayoRefinement

def Progress (R : σ → σ → Prop) (I Final : σ → Prop) : Prop :=
  ∀ ⦃a⦄, I a → Final a ∨ ∃ b, R a b

theorem Progress.final_of_terminal {Final : σ → Prop} (p : Progress R I Final)
    (inv : Preserved R I) (ha : I a) (ab : Star R a b) (hb : Terminal R b) : Final b := by
  rcases p (ab.preserved inv ha) with h | ⟨_, h⟩
  · exact h
  · exact False.elim (hb h)

def Deterministic (R : σ → σ → Prop) : Prop :=
  ∀ ⦃a b c⦄, R a b → R a c → b = c

def OverlapWitness (R : σ → σ → Prop) : Prop :=
  ∃ a b c, R a b ∧ R a c ∧ b ≠ c

def Commutes (R₁ R₂ : σ → σ → Prop) : Prop :=
  ∀ ⦃a b c⦄, R₁ a b → R₂ a c → ∃ d, (b = d ∨ R₂ b d) ∧ (c = d ∨ R₁ c d)

def Diamond (R : σ → σ → Prop) : Prop := Commutes R R

def Confluent (R : σ → σ → Prop) : Prop :=
  ∀ ⦃a b c⦄, Star R a b → Star R a c → ∃ d, Star R b d ∧ Star R c d

theorem Diamond.strip (dia : Diamond R) (ab : R a b) (ac : Star R a c) :
    ∃ d, Star R b d ∧ (c = d ∨ R c d) := by
  induction ac generalizing b with
  | refl => exact ⟨_, .refl, .inr ab⟩
  | step ax xc ih =>
    obtain ⟨d, bd, xd⟩ := dia ab ax
    have path : Star R b d := bd.elim (fun e => e ▸ .refl) (fun h => .step h .refl)
    rcases xd with rfl | h
    · exact ⟨_, path.trans xc, .inl rfl⟩
    · obtain ⟨_, de, ce⟩ := ih h
      exact ⟨_, path.trans de, ce⟩

theorem Diamond.confluent (dia : Diamond R) : Confluent R := by
  intro a b c ab ac
  induction ab generalizing c with
  | refl => exact ⟨_, ac, .refl⟩
  | step ax _ ih =>
    obtain ⟨_, xd, cd⟩ := dia.strip ax ac
    obtain ⟨e, be, de⟩ := ih xd
    rcases cd with rfl | h
    · exact ⟨e, be, de⟩
    · exact ⟨e, be, .step h de⟩

theorem Confluent.terminal_unique (conf : Confluent R) (ab : Star R a b) (ac : Star R a c)
    (hb : Terminal R b) (hc : Terminal R c) : b = c := by
  obtain ⟨_, bd, cd⟩ := conf ab ac
  exact (hb.eq_of_star bd).trans (hc.eq_of_star cd).symm

theorem Deterministic.terminal_unique (det : Deterministic R) (ab : Star R a b) (ac : Star R a c)
    (hb : Terminal R b) (hc : Terminal R c) : b = c := by
  have dia : Diamond R := fun _ _ _ h k => ⟨_, .inl (det h k), .inl rfl⟩
  exact dia.confluent.terminal_unique ab ac hb hc

def NonInterferent {ω : Type v} (R : σ → σ → Prop) (Obs : σ → ω) (EqPub : σ → σ → Prop) : Prop :=
  ∀ ⦃a b x y⦄, EqPub a b → Star R a x → Star R b y →
    Terminal R x → Terminal R y → Obs x = Obs y

def TerminatesBy (R : σ → σ → Prop) (measure : σ → Nat) : Prop :=
  ∀ ⦃a b⦄, R a b → measure b < measure a

theorem TerminatesBy.wellFounded {m : σ → Nat} (h : TerminatesBy R m) :
    WellFounded (fun b a => R a b) :=
  Subrelation.wf (fun step => h step) (measure m).wf

end KayoSpec
