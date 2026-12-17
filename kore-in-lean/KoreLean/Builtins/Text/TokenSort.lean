import KoreLean.Signature

namespace KoreLean.Builtin.Text

def tokenPoint : Point := ⟨"hookless-token-literal","kk:t440-hookless-token-dv"⟩

def hookless (sig : Signature) : KSort → Bool
  | .app n [] =>
    match sig.sorts[n]? with
    | some d =>
      d.params.isEmpty && d.hasDomainValues &&
        !hookForm d.attrs
    | none => false
  | _ => false

/-- This recognizes the reading that lets us reflect syntactic inequality.
    Singleton existence alone does not imply distinct spellings. -/
def distinctTokens (sig : Signature) (rs : Readings) (s : KSort) : Bool :=
  hookless sig s && selected rs tokenPoint == some "distinct-elements"

end KoreLean.Builtin.Text
