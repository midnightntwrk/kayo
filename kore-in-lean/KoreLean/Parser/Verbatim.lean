import KoreLean.Parser

namespace KoreLean.Parser.Verbatim

/-- The native grammar (kore-syntax.k, KoreString) admits raw controls
    and non-ASCII characters to let the interpreted program issue t492
    and t807. Check the escape structure on a printable copy. A space
    cannot complete an invalid hex digit or a short escape. Return only
    the original spelling, including both delimiters. -/
def literal (body : List Char) : Except String String := do
  let printable := body.map fun c =>
    if 32 ≤ c.toNat && c.toNat ≤ 126 then c else ' '
  let _ ← decode [] printable
  return String.ofList ('"' :: (body ++ ['"']))

def tokens (text : String) : Except String (List Token) :=
  scanWith literal [] [] .normal text.toList

private def tokensFast (text : String) := lexWith literal text

@[csimp] theorem tokens_eq_fast : @tokens = @tokensFast := by
  funext text
  exact (lexWith_eq literal text).symm

/-- Preserve every variadic operand list, including the empty list.
    Ordinary logical nodes retain their own syntax constructors. -/
def build (name : String) (ss : List KSort) (args : List Pat) : P Pat :=
  match name, ss with
  | "\\and", [s] | "\\or", [s] => pure (.app ⟨name, [s]⟩ args)
  | _, _ => Surface.retain name ss args

def reader (n : Nat) := readPatWith build n

/-- The result carries reserved heads and raw strings for the outer
    language's grammar. It is never an inner semantic request. -/
def definition (text : String) : Except String Definition := do
  parseTokens (definitionBody reader) (← tokens text)

def pattern (text : String) : Except String Pat := do
  parseTokens reader (← tokens text)

theorem literal_preserves {body : List Char} {s : String} (ok : literal body = .ok s) :
    s.toList = '"' :: (body ++ ['"']) := by
  unfold literal at ok
  let printable := body.map fun c => if 32 ≤ c.toNat && c.toNat ≤ 126 then c else ' '
  change (do
    let _ ← decode [] printable
    return String.ofList ('"' :: (body ++ ['"'])) : Except String String) = .ok s at ok
  cases read : decode [] printable with
  | error _ => rw [read] at ok; contradiction
  | ok _ =>
    rw [read] at ok
    change (Except.ok (String.ofList ('"' :: (body ++ ['"']))) : Except String _) = .ok s at ok
    rw [← Except.ok.inj ok, String.toList_ofList]

private theorem build_ok : Fast.Builds build build false := by
  intro w ss args p tail _ ok
  have hc : Fast.Constant (build w ss args) := by
    unfold build
    split <;> first | exact Fast.constant_pure _ | exact Fast.constant_retain _ _ _
  exact ⟨hc p tail ok, by simp [Fast.Safe]⟩

def definitionFast (text : String) :=
  match Fast.tryDefinition literal build text with
  | some d => Except.ok d
  | none => definition text

@[csimp] theorem definition_eq_fast : @definition = @definitionFast := by
  funext text
  unfold definitionFast
  split
  next d h =>
    obtain ⟨ts,lexed,parsed⟩ := Fast.tryDefinition_ok build_ok h
    unfold definition tokens
    rw [lexed]
    exact parsed
  · rfl

end KoreLean.Parser.Verbatim
