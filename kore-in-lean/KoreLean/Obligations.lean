import KoreLean.Validity
import KoreLean.Rewriting

namespace KoreLean

/-- No observation at a finite budget is distinct from any classified halt. -/
abbrev Evaluator := Request → Nat → Option End

def Answers (e : Evaluator) (x : Request) (a : End) : Prop := ∃ n, e x n = some a

/-- Conditional soundness over realizing frames (`Realizes std x`); model existence (`P3`) is discharged separately when needed. -/
def P2 (std : Standard) (x : Request) (fs : List Pat) : Prop :=
  ∀ w : Frame, w.Realizes std x →
  ∀ s, x.signature.result? x.start = some s →
  ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
  SameRegion (w.M.unionOf ρ fs) (w.Fin s (w.M.denotes ρ x.start))

def P3 (std : Standard) (x : Request) : Prop := HasModel (Models std x)

/-- One-path reachability for every element of a symbolic start. The valuation
    stays fixed across the implication. Existential targets bind their own witnesses. -/
def P4 (std : Standard) (x : Request) (target : Pat) : Prop :=
  ∀ w : Frame, w.Realizes std x →
  ∀ s, x.signature.result? x.start = some s →
  ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
  ∀ a, w.M.denotes ρ x.start a → ∃ b, Path (w.M.step s) a b ∧ w.M.denotes ρ target b

def Writable (x : Request) (fs : List Pat) : Prop :=
  ∀ p ∈ fs, p.finalForm = true ∧ P1.patternOK x.signature [] p = true ∧
    x.signature.result? p = x.signature.result? x.start

def writable (x : Request) (fs : List Pat) : Bool :=
  let sig := x.signature
  let ty := sig.result? x.start
  fs.all fun p => p.finalForm && (P1.patternOK sig [] p && sig.result? p == ty)

theorem writable_iff (x : Request) (fs : List Pat) : writable x fs = true ↔ Writable x fs := by
  simp only [writable, Writable, List.all_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- External catalogue data, independent of the evaluator under scrutiny.
    The last two fields specify the operational judgments and compiler boundary. -/
structure Catalogue where
  standard : Standard
  valid : Request → Prop
  reason : Request → String → Prop
  ticket : Request → String → Prop
  cites : Request → String → Prop
  reached : Request → Point → Prop
  stated : String → KSort → String → (w : Frame) → Region w.M.Val
  missingRole : Signature → KSort → String → Prop
  boundary : Definition → String → Bool
  derives : Request → List Point → List Pat → Prop

namespace Catalogue

def Retains (w : Frame) (p : Pat) (holder : Var) : Prop :=
  ∀ ρ η : Valuation w.M, ρ.Sorted w.sig KSort.var → η.Sorted w.sig KSort.var →
    ∀ y, w.M.denotes ρ p y → w.M.denotes η p y → ρ.elem holder = η.elem holder

/-- Independent writers include every declared head instance except the computation
    being named. Separation is required at the actual reachable final. -/
def FreeFinal (k : Catalogue) (x : Request) (entry value : String) (v : Var) (p call : Pat) : Prop :=
  ∃ w : Frame, w.Realizes k.standard x ∧
    ∃ t, x.signature.result? x.start = some t ∧
    ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧
    ∃ z y, k.stated entry v.ty value w z ∧ w.M.denotes (ρ.put v z) p y ∧
      w.Fin t (w.M.denotes ρ x.start) y ∧
      ∃ h args, call = .app h args ∧
      ¬ w.M.Generated (fun op => ∃ d, Declared w.sig d op ∧ op.head ≠ h)
        (fun s a => ∃ text, w.M.token s text a) t y

def Unwritable (k : Catalogue) (x : Request) (s : KSort) (entry : String) : Prop :=
  k.missingRole x.signature s entry ∧ ∃ (value : String) (holder : Var) (fs : List Pat),
    holder.ty = s ∧ holder.isSet = false ∧
    ∃ p ∈ fs, holder ∈ p.freeVars ∧ ∃ call, k.FreeFinal x entry value holder p call ∧
    ∀ w : Frame, w.Realizes k.standard x →
    ∀ t, x.signature.result? x.start = some t →
    ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
    ∃ z, w.M.carrier s z ∧ k.stated entry s value w z ∧
      (∀ y, w.M.denotes ρ call y ↔ z = y) ∧
      SameRegion (w.M.unionOf (ρ.put holder z) fs) (w.Fin t (w.M.denotes ρ x.start)) ∧
      Inhabits (w.M.denotes (ρ.put holder z) p)

def Holds (k : Catalogue) (x : Request) : End → Prop
  | .finals fs => Writable x fs ∧ P2 k.standard x fs
  | .noModel ids => (∀ id ∈ ids.entries, k.cites x id) ∧ ¬ P3 k.standard x
  | .undetermined id => k.cites x id ∧
      (P3 k.standard x → ¬ ∃ fs, Writable x fs ∧ P2 k.standard x fs)
  | .unwritable s id => k.cites x id ∧ k.Unwritable x s id
  | .openPoints ids => ∀ id ∈ ids.entries, ∃ p : Point, p.entry = id ∧
      k.reached x p ∧ selected x.readings p = none
  | .refused id => ¬ k.valid x ∧ k.reason x id
  | .unsupported t => k.ticket x t

end Catalogue

/-- The K evaluator's definition and a codec for its input and answer cells. -/
structure KProgram where
  definition : Definition
  root : String
  encode : Request → Pat
  decode : End → Option End
  readings : Readings

def KProgram.liftRequest (k : KProgram) (x : Request) : Request :=
  ⟨k.definition, k.root, k.encode x, k.readings, [], .auto⟩

namespace Obligations

def T1 (k : Catalogue) (e : Evaluator) : Prop :=
  ∀ x, ((∃ id, Answers e x (.refused id)) ↔ ¬ k.valid x) ∧
    ∀ id, Answers e x (.refused id) → k.reason x id

def T2 (e : Evaluator) : Prop :=
  ∀ x, (∀ n, e x n = none) ∨ ∃ n a, ∀ m, n ≤ m → e x m = some a

def T3 (k : Catalogue) (e : Evaluator) : Prop :=
  ∀ x, k.valid x → ∀ a, Answers e x a → k.Holds x a

/-- No execution budget occurs in the derivability premise. -/
def T4 (k : Catalogue) (e : Evaluator) : Prop :=
  ∀ x, k.valid x → k.boundary x.definition x.root = true → x.start.closed = true →
    ∀ used fs, k.derives x used fs →
    (∀ p ∈ used, ∃ v, selected x.readings p = some v) →
    ∃ gs, Answers e x (.finals gs) ∧ SameSet gs fs

def T5 (program : KProgram) (e : Evaluator) : Prop :=
  ∀ x raw, Answers e (program.liftRequest x) raw →
    ∃ a b, program.decode raw = some a ∧ Answers e x b ∧ a.Agrees b

end Obligations

theorem P4.refl (std : Standard) (x : Request) : P4 std x x.start :=
  fun _ _ _ _ _ _ a ha => ⟨a, .refl a, ha⟩

theorem P2.no_rules {std : Standard} {x : Request} (h : x.signature.rules = []) :
    P2 std x [x.start] := by
  intro w hw s _ ρ _ z
  have hn : w.sig.rules = [] := by rw [hw.2.1, h]
  have hs := Frame.stationary hw.2.2.2 (s := s) (a := w.M.denotes ρ x.start)
    (fun y _ => Frame.no_rules_final hn s y)
  rw [hs z]
  simp [Model.unionOf]

end KoreLean
