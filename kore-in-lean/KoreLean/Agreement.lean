import KoreLean.Obligations

namespace KoreLean.Agreement

def setEq {α : Type} [BEq α] (xs ys : List α) : Bool :=
  xs.all ys.contains && ys.all xs.contains

theorem setEq_iff {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} :
    setEq xs ys = true ↔ SameSet xs ys := by
  simp only [setEq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

def agrees : End → End → Bool
  | .finals xs, .finals ys => setEq xs ys
  | .noModel x, .noModel y | .openPoints x, .openPoints y => setEq x.entries y.entries
  | a, b => decide (a = b)

theorem agrees_iff (a b : End) : agrees a b = true ↔ a.Agrees b := by
  cases a <;> cases b <;> simp [agrees, End.Agrees, setEq_iff]

inductive Observation where
  | liftedPending
  | undecodable (raw : End)
  | directPending (decoded : End)
  | compared (decoded direct : End) (equal : Bool)
  deriving Inhabited, Repr

/-- Compare observations of the same evaluator at independent budgets.
    A missing observation is never interpreted as agreement. -/
def observe (program : KProgram) (e : Evaluator) (x : Request) (outer inner : Nat) :
    Observation :=
  match e (program.liftRequest x) outer with
  | none => .liftedPending
  | some raw =>
    match program.decode raw with
    | none => .undecodable raw
    | some a =>
      match e x inner with
      | none => .directPending a
      | some b => .compared a b (agrees a b)

theorem compare_at {program : KProgram} {e : Evaluator} {x : Request}
    {outer inner : Nat} {raw a b : End}
    (lifted : e (program.liftRequest x) outer = some raw)
    (decoded : program.decode raw = some a) (direct : e x inner = some b) :
    observe program e x outer inner = .compared a b true ↔ a.Agrees b := by
  simp [observe, lifted, decoded, direct, agrees_iff]

/-- Agreement on all halting lifted observations is precisely the fixed point.
    An empirical run samples this predicate at particular inputs and budgets. -/
theorem t5_iff (program : KProgram) (e : Evaluator) :
    Obligations.T5 program e ↔
    ∀ x n raw, e (program.liftRequest x) n = some raw →
      ∃ m a b, observe program e x n m = .compared a b true := by
  constructor
  · intro h x n raw hl
    obtain ⟨a, b, hd, ⟨m, hm⟩, hab⟩ := h x raw ⟨n, hl⟩
    exact ⟨m, a, b, (compare_at (program := program) (e := e) (x := x) hl hd hm).mpr hab⟩
  · rintro h x raw ⟨n, hl⟩
    obtain ⟨m, a, b, ok⟩ := h x n raw hl
    cases hd : program.decode raw with
    | none => simp [observe, hl, hd] at ok
    | some decoded =>
      cases hm : e x m with
      | none => simp [observe, hl, hd, hm] at ok
      | some direct =>
        have result : decoded.Agrees direct := by
          simp only [observe, hl, hd, hm, Observation.compared.injEq] at ok
          exact (agrees_iff decoded direct).mp ok.2.2
        exact ⟨decoded, direct, rfl, ⟨m, hm⟩, result⟩

end KoreLean.Agreement
