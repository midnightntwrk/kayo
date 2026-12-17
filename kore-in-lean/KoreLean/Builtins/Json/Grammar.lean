/-! The JSON text grammar of kk:t838, read clause by clause over the
    code points of a string. No value is built: the conversions name
    none, so only membership in the grammar is decided. -/

namespace KoreLean.Builtin.Json

/-- kk:t838 (3). Exactly these four code points are whitespace. -/
def blank (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = '\r'

def skip : List Char → List Char
  | [] => []
  | c :: cs => if blank c then skip cs else c :: cs

def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def hex (c : Char) : Bool := digit c || ('A' ≤ c && c ≤ 'F') || ('a' ≤ c && c ≤ 'f')

def digits : List Char → List Char
  | [] => []
  | c :: cs => if digit c then digits cs else c :: cs

def someDigits : List Char → Option (List Char)
  | [] => none
  | c :: cs => if digit c then some (digits cs) else none

def exponent : List Char → Option (List Char)
  | [] => some []
  | c :: cs =>
    if c = 'e' || c = 'E' then
      match cs with
      | [] => none
      | s :: rest => if s = '+' || s = '-' then someDigits rest else someDigits cs
    else some (c :: cs)

def fraction : List Char → Option (List Char)
  | [] => some []
  | c :: cs => if c = '.' then (someDigits cs).bind exponent else exponent (c :: cs)

/-- kk:t838 (6). A leading zero stands alone before the fraction. -/
def magnitude : List Char → Option (List Char)
  | [] => none
  | c :: cs =>
    if c = '0' then fraction cs
    else if digit c then fraction (digits cs)
    else none

def number : List Char → Option (List Char)
  | [] => none
  | c :: cs => if c = '-' then magnitude cs else magnitude (c :: cs)

def escape (c : Char) : Bool :=
  c = '"' || c = '\\' || c = '/' || c = 'b' || c = 'f' || c = 'n' || c = 'r' || c = 't'

inductive Place where
  | plain
  | escaped
  | hex (more : Nat)

/-- kk:t838 (7). The characters after an opening quotation mark, up to
    and including the closing one. -/
def quoted : Place → List Char → Option (List Char)
  | _, [] => none
  | .plain, c :: cs =>
    if c = '"' then some cs
    else if c = '\\' then quoted .escaped cs
    else if c.toNat < 32 then none
    else quoted .plain cs
  | .escaped, c :: cs =>
    if c = 'u' then quoted (.hex 3) cs
    else if escape c then quoted .plain cs
    else none
  | .hex more, c :: cs =>
    if hex c then
      match more with
      | 0 => quoted .plain cs
      | left + 1 => quoted (.hex left) cs
    else none

def word (name : List Char) (cs : List Char) : Option (List Char) :=
  if name.isPrefixOf cs then some (cs.drop name.length) else none

/-- An exhausted budget is neither acceptance nor rejection. -/
inductive Scan where
  | rest (cs : List Char)
  | reject
  | exhausted

def Scan.ofOption : Option (List Char) → Scan
  | some cs => .rest cs
  | none => .reject

mutual

/-- kk:t838 (9), (10). A value is chosen by its first code point. -/
def value : Nat → List Char → Scan
  | 0, _ => .exhausted
  | _ + 1, [] => .reject
  | fuel + 1, c :: cs =>
    if c = '{' then
      match skip cs with
      | [] => .reject
      | d :: rest => if d = '}' then .rest rest else members fuel (d :: rest)
    else if c = '[' then
      match skip cs with
      | [] => .reject
      | d :: rest => if d = ']' then .rest rest else items fuel (d :: rest)
    else if c = '"' then .ofOption (quoted .plain cs)
    else if c = '-' || digit c then .ofOption (number (c :: cs))
    else if c = 't' then .ofOption (word "true".toList (c :: cs))
    else if c = 'f' then .ofOption (word "false".toList (c :: cs))
    else if c = 'n' then .ofOption (word "null".toList (c :: cs))
    else .reject

/-- kk:t838 (5). An item follows every comma. -/
def items : Nat → List Char → Scan
  | 0, _ => .exhausted
  | fuel + 1, cs =>
    match value fuel cs with
    | .rest after =>
      match skip after with
      | [] => .reject
      | d :: rest =>
        if d = ',' then items fuel (skip rest)
        else if d = ']' then .rest rest
        else .reject
    | other => other

def members : Nat → List Char → Scan
  | 0, _ => .exhausted
  | _ + 1, [] => .reject
  | fuel + 1, q :: body =>
    if q = '"' then
      match (quoted .plain body).map skip with
      | some (colon :: rest) =>
        if colon = ':' then
          match value fuel (skip rest) with
          | .rest after =>
            match skip after with
            | [] => .reject
            | d :: more =>
              if d = ',' then members fuel (skip more)
              else if d = '}' then .rest more
              else .reject
          | other => other
        else .reject
      | _ => .reject
    else .reject

end

/-- kk:t838 (2). One value with whitespace around it and nothing else.
    The budget exceeds every descent the text permits. -/
def valid (x : String) : Option Bool :=
  let cs := x.toList
  match value (2 * cs.length + 2) (skip cs) with
  | .rest after => some (skip after).isEmpty
  | .reject => some false
  | .exhausted => none

end KoreLean.Builtin.Json
