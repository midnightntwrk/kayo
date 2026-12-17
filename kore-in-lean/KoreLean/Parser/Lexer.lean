import Std

namespace KoreLean.Parser

inductive Token where
  | word (text : String)
  | literal (value : String)
  deriving Inhabited, BEq, Repr

def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def unicode (digits : List Char) : Except String Char := do
  let some ds := digits.mapM hexDigit? | throw "non-hex digit in KORE escape"
  let n := ds.foldl (fun acc d => acc * 16 + d) 0
  if n > 0x10ffff || (n >= 0xd800 && n <= 0xdfff) then
    throw "invalid Unicode scalar"
  return Char.ofNat n

def escape : Char → Except String Char
  | 'n' => .ok '\n'
  | 't' => .ok '\t'
  | 'r' => .ok '\r'
  | 'f' => .ok (Char.ofNat 12)
  | '"' => .ok '"'
  | '\\' => .ok '\\'
  | _ => .error "invalid KORE escape"

def decode (acc : List Char) : List Char → Except String String
  | [] => .ok (String.ofList acc.reverse)
  | '\\' :: 'x' :: a :: b :: rest => do
    decode ((← unicode [a,b]) :: acc) rest
  | '\\' :: 'u' :: a :: b :: c :: d :: rest => do
    decode ((← unicode [a,b,c,d]) :: acc) rest
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: rest => do
    decode ((← unicode [a,b,c,d,e,f,g,h]) :: acc) rest
  | '\\' :: c :: rest => do decode ((← escape c) :: acc) rest
  | ['\\'] => .error "truncated KORE escape"
  | c :: rest =>
    if c.toNat > 127 then .error "kk:t492-raw-non-ascii-literal"
    else if c.toNat < 32 || c.toNat == 127 then .error "kk:t807-string-literal-control-character"
    else decode (c :: acc) rest

inductive Mode where
  | normal | line | block | quoted | escaped

def flush (buf : List Char) (acc : List Token) : List Token :=
  if buf.isEmpty then acc else .word (String.ofList buf.reverse) :: acc

/-- kore-syntax.md specifies the role of whitespace without enumerating
    its characters. Use native/kore-syntax.k's ASCII layout, including
    vertical tab and form feed. Line comments still end only at LF or EOF.
    No layout character is consumed while scanning a quoted literal. -/
def layoutChar (c : Char) : Bool :=
  [' ', '\t', '\n', Char.ofNat 11, Char.ofNat 12, '\r'].contains c

/-- Both the object parser and the native grammar delimit literals here.
    The consumer selects decoded character values or exact spellings. -/
def scanWith (emit : List Char → Except String String) (buf : List Char) (acc : List Token) : Mode → List Char → Except String (List Token)
  | .normal, [] | .line, [] => .ok (flush buf acc).reverse
  | .block, [] => .error "unclosed block comment"
  | .quoted, [] | .escaped, [] => .error "unclosed string literal"
  | .line, '\n' :: cs => scanWith emit [] acc .normal cs
  | .line, _ :: cs => scanWith emit [] acc .line cs
  | .block, '*' :: '/' :: cs => scanWith emit [] acc .normal cs
  | .block, _ :: cs => scanWith emit [] acc .block cs
  | .escaped, c :: cs => scanWith emit (c :: buf) acc .quoted cs
  | .quoted, '\\' :: cs => scanWith emit ('\\' :: buf) acc .escaped cs
  | .quoted, '"' :: cs => do
    let value ← emit buf.reverse
    scanWith emit [] (.literal value :: acc) .normal cs
  | .quoted, c :: cs => scanWith emit (c :: buf) acc .quoted cs
  | .normal, '/' :: '/' :: cs => scanWith emit [] (flush buf acc) .line cs
  | .normal, '/' :: '*' :: cs => scanWith emit [] (flush buf acc) .block cs
  | .normal, '"' :: cs => scanWith emit [] (flush buf acc) .quoted cs
  | .normal, c :: cs =>
    if layoutChar c then scanWith emit [] (flush buf acc) .normal cs
    else if ['{','}','(',')','[',']',',',':','='].contains c then
      scanWith emit [] (.word (String.singleton c) :: flush buf acc) .normal cs
    else scanWith emit (c :: buf) acc .normal cs

abbrev scan (buf : List Char) (acc : List Token) (mode : Mode) (input : List Char) :=
  scanWith (decode []) buf acc mode input

def lex (text : String) : Except String (List Token) :=
  scan [] [] .normal text.toList


private def scanSlice (buf : List Char) (acc : List Token) (mode : Mode)
    (s : String.Slice) : Nat → Except String (List Token)
  | 0 => scan buf acc mode s.copy.toList
  | n+1 =>
    let tail := s.drop 1
    match mode, s.front? with
    | _, none => scan buf acc mode []
    | .line, some '\n' => scanSlice [] acc .normal tail n
    | .line, some _ => scanSlice [] acc .line tail n
    | .block, some c =>
      if c = '*' ∧ tail.front? = some '/' then scanSlice [] acc .normal (tail.drop 1) n
      else scanSlice [] acc .block tail n
    | .escaped, some c => scanSlice (c :: buf) acc .quoted tail n
    | .quoted, some '\\' => scanSlice ('\\' :: buf) acc .escaped tail n
    | .quoted, some '"' => do
      let value ← decode [] buf.reverse
      scanSlice [] (.literal value :: acc) .normal tail n
    | .quoted, some c => scanSlice (c :: buf) acc .quoted tail n
    | .normal, some c =>
      if c = '/' ∧ tail.front? = some '/' then scanSlice [] (flush buf acc) .line (tail.drop 1) n
      else if c = '/' ∧ tail.front? = some '*' then scanSlice [] (flush buf acc) .block (tail.drop 1) n
      else if c = '"' then scanSlice [] (flush buf acc) .quoted tail n
      else if layoutChar c then scanSlice [] (flush buf acc) .normal tail n
      else if ['{','}','(',')','[',']',',',':','='].contains c then
        scanSlice [] (.word (String.singleton c) :: flush buf acc) .normal tail n
      else scanSlice (c :: buf) acc .normal tail n

private theorem scanSlice_eq (b a m s n) :
    scanSlice b a m s n = scan b a m s.copy.toList := by
  induction n generalizing b a m s with
  | zero => rfl
  | succ n ih =>
    rw [scanSlice.eq_def]
    simp only [ih, String.Slice.front?_eq, String.Slice.toList_copy_drop, scan]
    cases h : s.copy.toList with
    | nil => cases m <;> rfl
    | cons c cs =>
      cases m with
      | escaped => simp [scanWith]
      | line => by_cases hc : c = '\n' <;> simp [hc, scanWith]
      | quoted =>
        by_cases h₁ : c = '\\' <;> by_cases h₂ : c = '"' <;> simp_all [scanWith]
      | block =>
        by_cases hc : c = '*'
        · subst c
          cases cs with
          | nil => rfl
          | cons d ds => by_cases hd : d = '/' <;> simp [hd, scanWith]
        · simp [hc, scanWith]
      | normal =>
        by_cases hc : c = '/'
        · subst c
          cases cs with
          | nil => rfl
          | cons d ds =>
            by_cases h₁ : d = '/' <;> by_cases h₂ : d = '*' <;> simp [h₁, h₂, scanWith]
        · by_cases hq : c = '"' <;> simp [hc, hq, scanWith]

def lexSlice (text : String) := scanSlice [] [] .normal text.toSlice text.length

@[csimp] theorem lex_eq_lexSlice : @lex = @lexSlice := by
  funext text
  simp [lexSlice, scanSlice_eq, lex]
end KoreLean.Parser
