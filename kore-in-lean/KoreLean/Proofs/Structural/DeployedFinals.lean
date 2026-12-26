import KoreLean.ModelCheck
import KoreLean.Proofs.CLI

namespace KoreLean.ModelCheck
open Rulings Parser

theorem DeployedReport.finals {p : Choice → Formula → Option Nat}
    {text root initial : String} {rs : Readings} {limit : Option Nat} {fs : List Pat}
    (r : DeployedReport p text root initial rs) (rules : Judgments)
    (yes : r.decision.map DeploymentDecision.positive = some true)
    (ran : CLI.evaluate text root initial rs limit true = .answer (.finals fs) true) :
    P2 (Structural.deployed p) r.request fs ∧ P3 (Structural.deployed p) r.request := by
  obtain ⟨d,_,pos⟩ := Option.map_eq_some_iff.mp yes
  refine ⟨?_, d.sound.mp pos⟩
  have result := CLI.evaluate_sound p rules ran
  cases result with
  | halted _ _ cause =>
    rcases cause with h | h | ⟨_,_,_,h,_⟩ <;> cases h
  | @accepted x y _ src _ meaning held =>
    have eq := src.unique (RuleAliases.source r.parsed).1
    subst x
    have same := Option.some.inj (meaning.symm.trans (RuleAliases.meaning r.parsed))
    subst y
    exact held.2

end KoreLean.ModelCheck
