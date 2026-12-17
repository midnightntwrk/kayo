import KoreLean.Parser.Verbatim

namespace KoreLean.Parser

inductive LiteralFault where
  | nonASCII
  | control
  deriving Repr, DecidableEq

namespace LiteralFault

def entry : LiteralFault → String
  | .nonASCII => "kk:t492-raw-non-ascii-literal"
  | .control => "kk:t807-string-literal-control-character"

def isFault (reason : String) : Bool :=
  reason == entry .nonASCII || reason == entry .control

def matchesChar : LiteralFault → Char → Bool
  | .nonASCII, c => decide (128 ≤ c.toNat)
  | .control, c => c.toNat < 32 || c.toNat == 127

def occurs (kind : LiteralFault) : Token → Bool
  | .literal raw => raw.toList.any kind.matchesChar
  | .word _ => false

/-- The two passes read only literal tokens. A non-ASCII character
    anywhere in a literal outranks even an earlier raw control (t807 §5).
    Escapes are still ASCII spelling here. -/
def first (ts : List Token) : Option LiteralFault :=
  if ts.any (occurs .nonASCII) then some .nonASCII
  else if ts.any (occurs .control) then some .control
  else none

/-- A malformed escape, unmatched delimiter or broken sentence has no
    native grammar input. Only actual verbatim parses are reclassified. -/
def classify {α : Type} (parser : Nat → P α) (text : String) : Option LiteralFault := do
  let ts ← (Verbatim.tokens text).toOption
  let _ ← (parseTokens parser ts).toOption
  first ts

end LiteralFault

/-- t492(4) and t807(4) invalidate pattern texts too, but do not specify
    the requested start's refusal ID. The native program chooses the same
    literal entry (native/kore.k, start check around lines 2021–2030).
    Leave the alternate choice available without inventing an entry. -/
inductive StartLiteralPolicy where
  | keepParserError
  | useLiteralEntry

def literalFailure (policy : StartLiteralPolicy) (text start reason : String) :
    Option LiteralFault :=
  if !LiteralFault.isFault reason then none
  else
    match lex text with
    | .error _ => LiteralFault.classify (definitionBody Verbatim.reader) text
    | .ok _ =>
      match policy with
      | .keepParserError => none
      | .useLiteralEntry => LiteralFault.classify Verbatim.reader start

end KoreLean.Parser
