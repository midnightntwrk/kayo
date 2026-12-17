import KoreLean.Proofs.Compatibility

namespace KoreLean

/-- Finite operational derivation in the compiled K program. Even a stuck
    configuration, empty result or malformed answer cell is a candidate halt.
    In particular, this predicate does not test successful decoding, validity,
    boundary membership, or any observation of the evaluator being verified. -/
def KProgram.Halts (p : KProgram) (k : Catalogue) (x : Request) (fs : List Pat) : Prop :=
  ∃ used, k.derives (p.liftRequest x) used fs ∧
    ∀ point ∈ used, ∃ v, selected p.readings point = some v

/-- Additional release obligation. The first conjunct of the old comparison
    alone would allow an evaluator that never returns a lifted observation.
    Here every independently derived halt must also be observed and decoded. -/
structure Obligations.FixedPoint (k : Catalogue) (p : KProgram) (e : Evaluator) : Prop where
  observed : Obligations.T5 p e
  witness : ∃ x fs, p.Halts k x fs
  faithful : ∀ x fs, p.Halts k x fs →
    ∃ gs a b, Answers e (p.liftRequest x) (.finals gs) ∧ SameSet gs fs ∧
      p.decode (.finals fs) = some a ∧ p.decode (.finals gs) = some b ∧ a.Agrees b

variable {k : Catalogue} {p : KProgram} {e : Evaluator} {x : Request} {fs : List Pat}

namespace Obligations.FixedPoint

theorem direct (fixed : Obligations.FixedPoint k p e) (halt : p.Halts k x fs) :
    ∃ a b, p.decode (.finals fs) = some a ∧ Answers e x b ∧ a.Agrees b := by
  obtain ⟨gs, a, b, run, _, dec, dec', same⟩ := fixed.faithful x fs halt
  obtain ⟨c, d, read, ans, eq⟩ := fixed.observed x _ run
  have h : b = c := Option.some.inj (dec'.symm.trans read)
  subst c
  exact ⟨a, d, dec, ans, same.trans eq⟩

theorem semantic (fixed : Obligations.FixedPoint k p e) (halt : p.Halts k x fs)
    (t3 : Obligations.T3 k e) (valid : k.valid x) :
    ∃ a, p.decode (.finals fs) = some a ∧ k.Holds x a := by
  obtain ⟨a, b, dec, ans, same⟩ := fixed.direct halt
  exact ⟨a, dec, (t3 x valid b ans).transfer same.symm⟩

theorem compared (fixed : Obligations.FixedPoint k p e) (halt : p.Halts k x fs) :
    ∃ n m a b, Agreement.observe p e x n m = .compared a b true := by
  obtain ⟨gs, _, _, ⟨n, run⟩, _⟩ := fixed.faithful x fs halt
  exact ⟨n, (Agreement.t5_iff p e).mp fixed.observed x n _ run⟩

theorem nonempty (fixed : Obligations.FixedPoint k p e) :
    ∃ x n m a b, Agreement.observe p e x n m = .compared a b true := by
  obtain ⟨x, fs, halt⟩ := fixed.witness
  exact ⟨x, fixed.compared halt⟩

end Obligations.FixedPoint

/-- Reduce the lifting part to T4 when the *outer* request is inside.
    The input to the embedded evaluator may itself be invalid or outside.
    Classification refers to the independently derived final cells. -/
theorem KProgram.Halts.lift (halt : p.Halts k x fs)
    (valid : k.valid (p.liftRequest x)) (inside : k.boundary p.definition p.root = true)
    (closed : (p.encode x).closed = true) (t4 : Obligations.T4 k e)
    (classified : ∃ a, p.decode (.finals fs) = some a)
    (codec : ∀ gs, SameSet gs fs → p.decode (.finals gs) = p.decode (.finals fs)) :
    ∃ gs a b, Answers e (p.liftRequest x) (.finals gs) ∧ SameSet gs fs ∧
      p.decode (.finals fs) = some a ∧ p.decode (.finals gs) = some b ∧ a.Agrees b := by
  have owed : k.Owed (p.liftRequest x) fs := ⟨valid, inside, closed, halt⟩
  obtain ⟨gs, run, same⟩ := owed.answer t4
  obtain ⟨a, dec⟩ := classified
  exact ⟨gs, a, a, run, same, dec, (codec gs same).trans dec, End.Agrees.refl a⟩

end KoreLean
