import KoreLean.Bridge.Equivalence
import KoreLean.Proofs.Backend
import KoreLean.Proofs.Normalize

namespace KoreLean.Bridge

open Exec

/-- State the sort explicitly. The checker can validate goals about
    other sorts than the configuration sort and about open terms. -/
structure EqualityGoal where
  sort : KSort
  lhs : Pat
  rhs : Pat

namespace EqualityGoal

def check (ctx : Context) (limits : Limits) (g : EqualityGoal) : Bool :=
  ctx.sig.result? g.lhs == some g.sort && P1.patternOK ctx.sig [] g.lhs &&
    ctx.sig.result? g.rhs == some g.sort && P1.patternOK ctx.sig [] g.rhs &&
    (ctx.normalizeWith limits g.lhs).term == (ctx.normalizeWith limits g.rhs).term

/-- Compile the request's symbolic and host indexes once for a list of
    goals. A negative answer is inconclusive. Equal residuals are useful
    even when neither side has reached a normal form. -/
def checkAll (b : Backend) (x : Request) (goals : List EqualityGoal)
    (limits : Limits := {}) : Bool :=
  (P1.refusal x).isNone && goals.all (check (Context.make x (b.host x)) limits)

variable {std : Standard} {x : Request} {b : Backend} {g : EqualityGoal}
  {limits : Limits} {gs : List EqualityGoal}

theorem sound (host : b.Sound) (laws : b.Supports std) (valid : P1.Answerable x)
    (ok : g.check (Context.make x (b.host x)) limits = true) :
    Equivalent std x g.lhs g.rhs := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨left, lp⟩, right⟩, rp⟩, same⟩ := ok
  intro w hw ρ sorted
  have basis := host.basis laws valid w hw
  have normal := Normalize.normalizeWith basis (Normalize.separates valid hw basis.tokens)
    (Normalize.indexes valid hw) limits
  have localSort : ρ.Sorted x.signature KSort.var := by rw [← hw.2.1]; exact sorted
  have l := normal g.sort g.lhs (Guards.Checked.of_patternOK left lp)
  have r := normal g.sort g.rhs (Guards.Checked.of_patternOK right rp)
  exact (l.meaning ρ localSort).trans
    ((congrArg (w.M.denotes ρ) same).trans (r.meaning ρ localSort).symm)

theorem checked (host : b.Sound) (laws : b.Supports std)
    (ok : checkAll b x gs limits = true) :
    P1.Answerable x ∧ ∀ g ∈ gs, Equivalent std x g.lhs g.rhs := by
  unfold checkAll at ok
  obtain ⟨pass, allGoals⟩ := Bool.and_eq_true_iff.mp ok
  have valid := (P1.refusal_none x).mp (Option.isNone_iff_eq_none.mp pass)
  exact ⟨valid, fun g mem => sound host laws valid (List.all_eq_true.mp allGoals g mem)⟩

end EqualityGoal
end KoreLean.Bridge
