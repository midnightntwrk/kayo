import KoreLean.Proofs.Parser.Inverse
import KoreLean.Proofs.Parser.Run

namespace KoreLean.Parser

/-- Token-level interpretation of a comma-separated list in the grammar. -/
def separated : List (List Token) → List Token
  | [] => []
  | t :: ts => if ts.isEmpty then t else t ++ .word "," :: separated ts

def wrapped (l r : String) (items : List (List Token)) : List Token :=
  .word l :: (separated items ++ [.word r])

def Recognizes {α : Type} (p : P α) (valid : α → Prop) (tokens : α → List Token) : Prop :=
  ∀ ts x rest, p.run ts = .ok (x, rest) → valid x ∧ ts = tokens x ++ rest

end KoreLean.Parser
