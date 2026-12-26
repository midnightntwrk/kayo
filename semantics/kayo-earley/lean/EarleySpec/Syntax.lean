module
public import EarleySpec.Types
public import EarleySpec.Ast

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
namespace EarleyCaseLR
def hexDigit (c : Char) : Bool :=
  c.isDigit || c == '_' || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def blockEnd : List Char → List Char
  | [] => []
  | '*' :: '/' :: rest => rest
  | _ :: rest => blockEnd rest

def quoted : List Char → Nat
  | [] => 0
  | '"' :: _ => 1
  | '\\' :: _ :: rest => quoted rest + 2
  | _ :: rest => quoted rest + 1

def lex (skipLineComment skipBlockComment : Bool) (symbols : List (List Char)) (src : String) : List String :=
  let rec loop : Nat → List Char → List String → List String
    | 0, _, acc | _, [], acc => acc.reverse
    | fuel+1, cs@(c :: rest), acc =>
      let emit := fun n => loop fuel (cs.drop n) (String.ofList (cs.take n) :: acc)
      if [9, 10, 12, 13, 32].contains c.toNat then loop fuel rest acc
      else if skipLineComment && ['/','/'].isPrefixOf cs then loop fuel (rest.dropWhile (· != '\n')) acc
      else if skipBlockComment && ['/','*'].isPrefixOf cs then loop fuel (blockEnd rest.tail) acc
      else if c == '"' then emit (1 + quoted rest)
      else if c == '0' && (rest.head? == some 'x' || rest.head? == some 'X') then
        emit (2 + (rest.tail.takeWhile hexDigit).length)
      else if c.isDigit then emit (1 + (rest.takeWhile (fun d => d.isDigit || d == '_')).length)
      else if c.isAlpha || c == '_' then
        let n := 1 + (rest.takeWhile (fun d => d.isAlphanum || d == '_')).length
        emit (max n (((symbols.find? (·.isPrefixOf cs)).map List.length).getD 0))
      else emit (((symbols.find? (·.isPrefixOf cs)).map List.length).getD 1)
  loop src.length src.toList []
inductive Value where
  | literal : String → Value
  | v0 : EarleyDoc → Value
  | v1 : EarleyStmt → Value
  | v2 : String → Value
  | v3 : RhsSpec → Value
  | v4 : SymSpec → Value
  | v5 : ProdAttr → Value
  | v6 : (List EarleyStmt) → Value
  | v7 : (List ProdAttr) → Value
  | v8 : (List String) → Value
  | v9 : (List SymSpec) → Value
def as_v0 : Value → Option EarleyDoc | .v0 x => some x | _ => none
def as_v1 : Value → Option EarleyStmt | .v1 x => some x | _ => none
def as_v2 : Value → Option String | .v2 x => some x | _ => none
def as_v3 : Value → Option RhsSpec | .v3 x => some x | _ => none
def as_v4 : Value → Option SymSpec | .v4 x => some x | _ => none
def as_v5 : Value → Option ProdAttr | .v5 x => some x | _ => none
def as_v6 : Value → Option (List EarleyStmt) | .v6 x => some x | _ => none
def as_v7 : Value → Option (List ProdAttr) | .v7 x => some x | _ => none
def as_v8 : Value → Option (List String) | .v8 x => some x | _ => none
def as_v9 : Value → Option (List SymSpec) | .v9 x => some x | _ => none
def termCount : Nat := 29
def rowOffsets : ByteArray := "AAAALAAAMAAANAAAOAAAPAAAQAAARAAASAAATAAAUAAAdAAAnAAAoAAApAAAqAAArAAAsAAA1AAA6AAA/AAAIBAARBAASBAATBAAUBAAVBAAXBAAZBAAbBAAcBAAdBAAeBAAfBAAgBAAhBAAjBAAkBAAlBAArBAA0BAA9BAAGCAAICAARCAAaCAAiCAAjCAAkCAAvCAA5CAAEDAAFDAAGDAAIDAAKDAAMDAAODAAQDAASDAATDAAVDAAXDAAYDAAiDAAjDAAkDAAlDAAtDAA2DAAAEAAKEAALEAANEAAPEAA".toUTF8
def entries : ByteArray := "BAAGAAEAAIAAIAAKAAKAAMAALAAOAAMAAQAANAASAAQAAUAAeAAKAAfAALAAkAAMAACAAcAACAAeAACAAgAACAAiAACAAkAADAAmAAOAAoAAOAAqAAAAABAAAAAvAABAAvAAEAAvAAIAAvAAKAAvAALAAvAAMAAvAANAAvAAQAAvAAAAAFAABAAGAAEAAIAAIAAKAAKAAMAALAAOAAMAAQAANAASAAQAAUAAfAAVAADAAuAAFAAwAAJAAyAAJAA0AAJAA2AAAAARAABAARAAEAARAAIAARAAKAARAALAARAAMAARAANAARAAQAARAACAA4AAPAA/AAgAAcAAnAAdAAoAAeAACAA4AAPAA/AAgAAcAAnAAdAAoAAfAAAAAxAABAAxAAEAAxAAIAAxAAKAAxAALAAxAAMAAxAANAAxAAQAAxAAAAAHAABAAHAAEAAHAAIAAHAAKAAHAALAAHAAMAAHAANAAHAAQAAHAACAACBACAAEBACAAGBACAAIBAHAAXAAPAAXAAHAA7AAPAA7AAHAAKBAPAABBAPAAMBAPAAOBAGAAQBADAASBADAAUBADAAWBACAA4AAgAArAADAAaBADAAcBARAAeBASAAgBAVAAiBAhAAxAAiAAyAApAAzAAAAALAABAALAAEAALAAIAALAAKAALAALAALAAMAALAANAALAAQAALAAAAANAABAANAAEAANAAIAANAAKAANAALAANAAMAANAANAANAAQAANAAAAAPAABAAPAAEAAPAAIAAPAAKAAPAALAAPAAMAAPAANAAPAAQAAPAAHAA9AAPAA9AAAAATAABAATAAEAATAAIAATAAKAATAALAATAAMAATAANAATAAQAATAAAAAVAABAAVAAEAAVAAIAAVAAKAAVAALAAVAAMAAVAANAAVAAQAAVAADAAZAAWAAZAAXAAZAAYAAZAAZAAZAAaAAZAAbAAZAAcAAZAATAAqBATAAsBADAA3AAWAAuBAXAAwBAYAAyBAZAA0BAaAA2BAbAA4BAcAA6BAjAA9AAlAA+AAmAA/AADAADBASAADBAVAADBAWAADBAXAADBAYAADBAZAADBAaAADBAbAADBAcAADBADAAbAASAAgBAVAAiBAWAAbAAXAAbAAYAAbAAZAAbAAaAAbAAbAAbAAcAAbAAiAAABACAAECACAAGCADAAhAAHAAhAADAAjAAHAAjAADAAlAAHAAlAADAAnAAHAAnAADAApAAHAApAADAArAAHAArAATAAICADAAzAAHAAzAADAA5AAHAAKCADAAMCADAAFBASAAFBAVAAFBAWAAFBAXAAFBAYAAFBAZAAFBAaAAFBAbAAFBAcAAFBAUAAOCAUAAQCACAASCAWAAuBAXAAwBAYAAyBAZAA0BAaAA2BAbAA4BAcAA6BAjAAJBAAAAJAABAAJAAEAAJAAIAAJAAKAAJAALAAJAAMAAJAANAAJAAQAAJAADAAdAASAAdAAVAAdAAWAAdAAXAAdAAYAAdAAZAAdAAaAAdAAbAAdAAcAAdAADAAfAASAAfAAVAAfAAWAAfAAXAAfAAYAAfAAZAAfAAaAAfAAbAAfAAcAAfAAUAAWCADAA1AAHAA1AADAAtAAHAAtAA".toUTF8
def prodMeta : ByteArray := "AAABAABAABAACAADAACAAIAACAAFAACAAFAACAAFAACAACAACAAFAACAAFAADAABAAEAABAAEAABAAFAAEAAFAAEAAGAABAAGAABAAGAABAAGAABAAGAABAAGAABAAGAAEAAHAABAAHAACAAIAABAAIAADAAJAAAAAJAABAAKAABAAKAADAALAAAAALAABAAMAABAAMAACAA".toUTF8
def reductions0 : Array (List Value → Option Value) := #[
  fun xs => xs.head?,
  fun xs => do let v0 ← xs[0]?.bind as_v6; return .v0 (EarleyDoc.Doc v0.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v2; return .v1 (EarleyStmt.Start v1),
  fun xs => do let v1 ← xs[1]?.bind as_v2; let v3 ← xs[3]?.bind as_v2; let v5 ← xs[5]?.bind as_v3; let v6 ← xs[6]?.bind as_v7; return .v1 (EarleyStmt.ProdDecl v1 v3 v5 v6),
  fun xs => do let v1 ← xs[1]?.bind as_v2; let v3 ← xs[3]?.bind as_v2; return .v1 (EarleyStmt.Prio v1 v3),
  fun xs => do let v1 ← xs[1]?.bind as_v2; let v3 ← xs[3]?.bind as_v2; return .v1 (EarleyStmt.LeftRej v1 v3),
  fun xs => do let v1 ← xs[1]?.bind as_v2; let v3 ← xs[3]?.bind as_v2; return .v1 (EarleyStmt.RightRej v1 v3),
  fun _ => Option.some (.v1 (EarleyStmt.Nullable )),
  fun xs => do let v2 ← xs[2]?.bind as_v8; return .v1 (EarleyStmt.Parse v2),
  fun xs => do let v2 ← xs[2]?.bind as_v8; return .v1 (EarleyStmt.Sppf v2),
  fun xs => do let v0 ← xs[0]?.bind as_v2; return .v2 (v0),
  fun _ => Option.some (.v3 (RhsSpec.Eps )),
  fun xs => do let v0 ← xs[0]?.bind as_v9; return .v3 (RhsSpec.Syms v0.reverse),
  fun xs => do let v2 ← xs[2]?.bind as_v2; return .v4 (SymSpec.Term v2),
  fun xs => do let v2 ← xs[2]?.bind as_v2; return .v4 (SymSpec.NonTerm v2),
  fun _ => Option.some (.v5 (ProdAttr.Left )),
  fun _ => Option.some (.v5 (ProdAttr.Right )),
  fun _ => Option.some (.v5 (ProdAttr.NonAssoc )),
  fun _ => Option.some (.v5 (ProdAttr.Prefer )),
  fun _ => Option.some (.v5 (ProdAttr.Avoid )),
  fun _ => Option.some (.v5 (ProdAttr.Bracket )),
  fun xs => do let v2 ← xs[2]?.bind as_v2; return .v5 (ProdAttr.Cost v2),
  fun xs => do let v0 ← xs[0]?.bind as_v1; return .v6 ([v0]),
  fun xs => do let v0 ← xs[0]?.bind as_v6; let v1 ← xs[1]?.bind as_v1; return .v6 (v1 :: v0),
  fun xs => do let v0 ← xs[0]?.bind as_v5; return .v7 ([v0]),
  fun xs => do let v0 ← xs[0]?.bind as_v7; let v2 ← xs[2]?.bind as_v5; return .v7 (v2 :: v0),
  fun _ => Option.some (.v7 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v7; return .v7 (v0.reverse),
  fun xs => do let v0 ← xs[0]?.bind as_v2; return .v8 ([v0]),
  fun xs => do let v0 ← xs[0]?.bind as_v8; let v2 ← xs[2]?.bind as_v2; return .v8 (v2 :: v0),
  fun _ => Option.some (.v8 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v8; return .v8 (v0.reverse)
]
def reductions1 : Array (List Value → Option Value) := #[
  fun xs => do let v0 ← xs[0]?.bind as_v4; return .v9 ([v0]),
  fun xs => do let v0 ← xs[0]?.bind as_v9; let v1 ← xs[1]?.bind as_v4; return .v9 (v1 :: v0)
]
def reductions : Array (List Value → Option Value) := reductions0 ++ reductions1
def b64 (b : UInt8) : Nat :=
  if b ≥ 65 && b ≤ 90 then (b - 65).toNat
  else if b ≥ 97 && b ≤ 122 then (b - 97).toNat + 26
  else if b ≥ 48 && b ≤ 57 then (b - 48).toNat + 52
  else if b == 43 then 62
  else 63

def readU16 (buf : ByteArray) (idx : Nat) : Nat :=
  let o := idx * 3
  b64 (buf[o]?.getD 65)
    + 64 * b64 (buf[o + 1]?.getD 65)
    + 4096 * b64 (buf[o + 2]?.getD 65)

def readU24 (buf : ByteArray) (idx : Nat) : Nat :=
  let o := idx * 4
  b64 (buf[o]?.getD 65)
    + 64 * b64 (buf[o + 1]?.getD 65)
    + 4096 * b64 (buf[o + 2]?.getD 65)
    + 262144 * b64 (buf[o + 3]?.getD 65)

def dfaScan (trans : ByteArray) (bn : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    let pair := readU16 trans (2 * k)
    let lo := pair % 256
    let hi := pair / 256
    if lo ≤ bn && bn ≤ hi then some (readU16 trans (2 * k + 1))
    else dfaScan trans bn fuel (k + 1)

def runDfa (start : Nat) (stateOff trans accept : ByteArray) (tok : String) : Bool :=
  if tok.isEmpty then false
  else
    let step (st : Nat) (b : UInt8) : Option Nat :=
      let lo := readU24 stateOff st
      let hi := readU24 stateOff (st + 1)
      dfaScan trans b.toNat (hi - lo) lo
    match tok.toUTF8.toList.foldlM step start with
    | some st => accept[st]?.getD 48 == 49
    | none => false

def dfaPrefix (start : Nat) (stateOff trans accept : ByteArray) (bs : ByteArray) (pos : Nat) : Option Nat :=
  let rec go : Nat → Nat → Nat → Option Nat → Option Nat
    | 0, _, _, best => best
    | fuel + 1, st, i, best =>
      match bs[i]? with
      | none => best
      | some b =>
        let lo := readU24 stateOff st
        let hi := readU24 stateOff (st + 1)
        match dfaScan trans b.toNat (hi - lo) lo with
        | none => best
        | some st' =>
          let nextI := i + 1
          let best' := if accept[st']?.getD 48 == 49 then some (nextI - pos) else best
          go fuel st' nextI best'
  go (bs.size - pos) start pos none

def bytesStartsWith (bs pat : ByteArray) (pos : Nat) : Bool :=
  if pos + pat.size > bs.size then false
  else
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | fuel + 1, k =>
        if bs[pos + k]? == pat[k]? then go fuel (k + 1) else false
    go pat.size 0

def isWordByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95

def isAsciiWsByte (b : UInt8) : Bool :=
  b == 9 || b == 10 || b == 12 || b == 13 || b == 32

def bsearch (col : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    if lo ≥ hi then 0
    else
      let mid := (lo + hi) / 2
      let c := readU16 entries (2 * mid)
      if col == c then readU16 entries (2 * mid + 1)
      else if col < c then bsearch col fuel lo mid
      else bsearch col fuel (mid + 1) hi

def cell (row col : Nat) : Nat :=
  let lo := readU24 rowOffsets row
  let hi := readU24 rowOffsets (row + 1)
  bsearch col (hi - lo) lo hi

def tokDfa_0 (tok : String) : Bool :=
  runDfa 0 "AAAADAAAGAAA".toUTF8 "JoABAAN0ABAAgACBAAJoABAAN0ABAAgACBAA".toUTF8 "01".toUTF8 tok
def tokPrefix_0 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAADAAAGAAA".toUTF8 "JoABAAN0ABAAgACBAAJoABAAN0ABAAgACBAA".toUTF8 "01".toUTF8 bs pos
def tokDfa_1 (tok : String) : Bool :=
  runDfa 0 "AAAABAAACAAAMAAANAAAOAAAPAAAQAAARAAASAAATAAA".toUTF8 "v8CBAAv8CCAAAkACAAL8HCAAC/NDAAgDOEAAhzOFAAt3OGAAu/OFAAwDPHAAxPPIAA0TPJAAA+LCAAg+LDAAA+LDAAA+JDAAQ+LFAAA+LFAAA+IFAA".toUTF8 "0010000000".toUTF8 tok
def tokPrefix_1 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAABAAACAAAMAAANAAAOAAAPAAAQAAARAAASAAATAAA".toUTF8 "v8CBAAv8CCAAAkACAAL8HCAAC/NDAAgDOEAAhzOFAAt3OGAAu/OFAAwDPHAAxPPIAA0TPJAAA+LCAAg+LDAAA+LDAAA+JDAAQ+LFAAA+LFAAA+IFAA".toUTF8 "0010000000".toUTF8 bs pos
def tokDfa_2 (tok : String) : Bool :=
  runDfa 0 "AAAABAAACAAA".toUTF8 "wkDBAAwkDBAA".toUTF8 "01".toUTF8 tok
def tokPrefix_2 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAABAAACAAA".toUTF8 "wkDBAAwkDBAA".toUTF8 "01".toUTF8 bs pos
def symbols := (["->", "(", ")", ",", ":", ";", ">", "[", "]"] : List String).map String.toList
def literals : List (String × Nat) := [("(", 19), (")", 20), (",", 7), ("->", 6), (":", 5), (";", 3), (">", 9), ("[", 14), ("]", 15), ("avoid", 26), ("bracket", 27), ("cost", 28), ("eps", 17), ("left", 22), ("lrej", 10), ("n", 21), ("nonassoc", 24), ("nullable", 12), ("parse", 13), ("prefer", 25), ("prio", 8), ("prod", 4), ("right", 23), ("rrej", 11), ("sppf", 16), ("start", 1), ("t", 18)]
def litsSorted : List (String × ByteArray × Bool × Nat) := [("nonassoc", "nonassoc".toUTF8, true, 24), ("nullable", "nullable".toUTF8, true, 12), ("bracket", "bracket".toUTF8, true, 27), ("prefer", "prefer".toUTF8, true, 25), ("avoid", "avoid".toUTF8, true, 26), ("parse", "parse".toUTF8, true, 13), ("right", "right".toUTF8, true, 23), ("start", "start".toUTF8, true, 1), ("cost", "cost".toUTF8, true, 28), ("left", "left".toUTF8, true, 22), ("lrej", "lrej".toUTF8, true, 10), ("prio", "prio".toUTF8, true, 8), ("prod", "prod".toUTF8, true, 4), ("rrej", "rrej".toUTF8, true, 11), ("sppf", "sppf".toUTF8, true, 16), ("eps", "eps".toUTF8, true, 17), ("->", "->".toUTF8, false, 6), ("(", "(".toUTF8, false, 19), (")", ")".toUTF8, false, 20), (",", ",".toUTF8, false, 7), (":", ":".toUTF8, false, 5), (";", ";".toUTF8, false, 3), (">", ">".toUTF8, false, 9), ("[", "[".toUTF8, false, 14), ("]", "]".toUTF8, false, 15), ("n", "n".toUTF8, true, 21), ("t", "t".toUTF8, true, 18)]
def skipDfas : List (ByteArray → Nat → Option Nat) := [tokPrefix_0, tokPrefix_1]
def hasBlockSlashStar : Bool := false
def tokens : List (Nat × (String → Option Value)) := [(2, fun t => if tokDfa_2 t then some (.v2 t) else none)]
def scanTokens : List (Nat × (ByteArray → Nat → Option Nat) × (String → Option Value)) := [(2, tokPrefix_2, fun t => some (.v2 t))]

def choose (s : Nat) (t : String) : Option (Nat × Value) := do
  if let some (_, i) := literals.find? (fun p => p.1 == t) then
    let a := cell s i
    if a != 0 then return (a, .literal t)
  for (i, read) in tokens do
    let a := cell s i
    if a != 0 then
      if let some v := read t then return (a, v)
  none

-- A maximal punctuation token can close several nested types. Prefer the
-- whole token (including shifts), then the longest prefix the LR state accepts.
def lookahead (s : Nat) (ts : List String) : Option (Nat × Value × List String) := do
  match ts with
  | [] => return (cell s 0, .literal "", [])
  | t :: rest =>
    if let some (a, v) := choose s t then return (a, v, ts)
    let cs := t.toList
    for n in (List.range cs.length).reverse do
      if n > 0 then
        let pre := String.ofList (cs.take n)
        if let some (a, v) := choose s pre then
          return (a, v, pre :: String.ofList (cs.drop n) :: rest)
    none

inductive KayoParseStatus (α : Type) where
  | accepted (v : α)
  | rejected
  | exhausted

def KayoParseStatus.ofOption {α : Type} : Option α → KayoParseStatus α
  | some v => .accepted v
  | none => .rejected

def KayoParseStatus.toOption {α : Type} : KayoParseStatus α → Option α
  | .accepted v => some v
  | .rejected => none
  | .exhausted => none

def KayoParseStatus.andThen {α β : Type} (f : α → Option β) : KayoParseStatus α → KayoParseStatus β
  | .accepted v => KayoParseStatus.ofOption (f v)
  | .rejected => .rejected
  | .exhausted => .exhausted

def KayoParseStatus.toOutcome {α : Type} : KayoParseStatus α → Outcome (Option α)
  | .accepted v => .ok (some v)
  | .rejected => .ok none
  | .exhausted => .refused "parse-fuel-exhausted"

def reduceStep (a : Nat) (states : List Nat) (vs : List Value) : Option (List Nat × List Value) :=
  let prodIdx := a / 2 - 1
  let lhs := readU16 prodMeta (2 * prodIdx)
  let count := readU16 prodMeta (2 * prodIdx + 1)
  let stack := states.drop count
  match reductions[prodIdx]?, stack.head? with
  | some reduceFn, some top =>
    let dest := cell top (termCount + lhs)
    if dest == 0 then none
    else
      match reduceFn (vs.take count).reverse with
      | some next => some ((dest - 1) :: stack, next :: vs.drop count)
      | none => none
  | _, _ => none

def tokenFuelUnits (ts : List String) : Nat :=
  ts.foldl (fun acc t => acc + t.utf8ByteSize + 1) 0

def parseLoop : Nat → List Nat → List Value → List String → KayoParseStatus Value
  | 0, _, _, _ => .exhausted
  | n + 1, states, vs, ts =>
    match states.head? with
    | none => .rejected
    | some s =>
      match lookahead s ts with
      | none => .rejected
      | some (a, v, ts') =>
        if a == 0 || a == 2 then .rejected
        else if a == 1 then KayoParseStatus.ofOption vs.head?
        else if a % 2 == 0 then
          match ts' with
          | [] => .rejected
          | _ :: rest => parseLoop n ((a / 2 - 2) :: states) (v :: vs) rest
        else
          match reduceStep a states vs with
          | none => .rejected
          | some (states', vs') => parseLoop n states' vs' ts'

def isUtf8Boundary (bs : ByteArray) (p : Nat) : Bool :=
  match bs[p]? with
  | none => true
  | some b => b < 128 || b ≥ 192

def skipTrivia (bs : ByteArray) (pos : Nat) : Option Nat :=
  let rec go : Nat → Nat → Option Nat
    | 0, p => some p
    | fuel + 1, p =>
      if p ≥ bs.size then some p
      else if skipDfas.isEmpty then
        match bs[p]? with
        | some b => if isAsciiWsByte b then go fuel (p + 1) else some p
        | none => some p
      else
        let best := skipDfas.foldl (fun acc f => match f bs p with
          | some len => if len > 0 && isUtf8Boundary bs (p + len) then max acc len else acc
          | none => acc) 0
        if best > 0 then go fuel (p + best)
        else if hasBlockSlashStar && bs[p]? == some 47 && bs[p + 1]? == some 42 then none
        else some p
  go (bs.size - pos) pos

def scanAt (s : Nat) (bs : ByteArray) (pos : Nat) : Option (Nat × Value × Nat) :=
  if pos ≥ bs.size then some (cell s 0, .literal "", 0)
  else
    let bestLit : Option (Nat × Value × Nat) :=
      litsSorted.findSome? fun (litStr, litBs, endsWord, tid) =>
        let a := cell s tid
        if litBs.size != 0 && a != 0 && bytesStartsWith bs litBs pos &&
           !(endsWord && (bs[pos + litBs.size]?.map isWordByte |>.getD false)) then
          some (a, .literal litStr, litBs.size)
        else none
    let bestTok : Option (Nat × Value × Nat) :=
      scanTokens.foldl (fun acc (tid, prefixFn, readFn) =>
        let a := cell s tid
        if a == 0 then acc
        else
          match prefixFn bs pos with
          | none => acc
          | some len =>
            let curLen := match acc with | some (_, _, l) => l | none => 0
            if len > curLen then
              match String.fromUTF8? (bs.extract pos (pos + len)) with
              | none => acc
              | some tokStr =>
                match readFn tokStr with
                | some v => some (a, v, len)
                | none => acc
            else acc
      ) none
    match bestLit, bestTok with
    | some l@(_, _, lLen), some t@(_, _, tLen) => if lLen ≥ tLen then some l else some t
    | some l, none => some l
    | none, some t => some t
    | none, none => none

def parseStrLoop : Nat → List Nat → List Value → ByteArray → Nat → KayoParseStatus Value
  | 0, _, _, _, _ => .exhausted
  | n + 1, states, vs, bs, pos =>
    match states.head? with
    | none => .rejected
    | some s =>
      match scanAt s bs pos with
      | none => .rejected
      | some (a, v, len) =>
        if a == 0 || a == 2 then .rejected
        else if a == 1 then KayoParseStatus.ofOption vs.head?
        else if a % 2 == 0 then
          if len == 0 then .rejected
          else
            match skipTrivia bs (pos + len) with
            | none => .rejected
            | some pNext => parseStrLoop n ((a / 2 - 2) :: states) (v :: vs) bs pNext
        else
          match reduceStep a states vs with
          | none => .rejected
          | some (states', vs') => parseStrLoop n states' vs' bs pos
def parseChecked (ts : List String) : KayoParseStatus EarleyDoc :=
  (parseLoop ((tokenFuelUnits ts + 2) * 182) [0] [] ts).andThen as_v0
def parse (ts : List String) : Option EarleyDoc := (parseChecked ts).toOption
def parseStrChecked (src : String) : KayoParseStatus EarleyDoc :=
  let bs := src.toUTF8
  match skipTrivia bs 0 with
  | none => .rejected
  | some p0 => (parseStrLoop ((bs.size + 2) * 182) [0] [] bs p0).andThen as_v0
def parseStr (src : String) : Option EarleyDoc := (parseStrChecked src).toOption
end EarleyCaseLR
def __kayo_fn_EarleyCase_lex (src : String) : List String := EarleyCaseLR.lex true true EarleyCaseLR.symbols src
def __kayo_fn_EarleyCase_parse (ts : List String) : Option EarleyDoc := EarleyCaseLR.parse ts
def __kayo_fn_EarleyCase_parse_str (src : String) : Option EarleyDoc :=
  EarleyCaseLR.parseStr src
def __kayo_fn_EarleyCase_parse_checked (ts : List String) : Outcome (Option EarleyDoc) :=
  (EarleyCaseLR.parseChecked ts).toOutcome
def __kayo_fn_EarleyCase_parse_str_checked (src : String) : Outcome (Option EarleyDoc) :=
  (EarleyCaseLR.parseStrChecked src).toOutcome
def __kayo_fn_EarleyCase_highlight (toks : List String) : List (String × String) :=
  toks.map (fun t =>
    let cls : String :=
      if (["avoid", "bracket", "cost", "eps", "left", "lrej", "n", "nonassoc", "nullable", "parse", "prefer", "prio", "prod", "right", "rrej", "sppf", "start", "t"] : List String).contains t then "keyword"
      else if (["->", ":", ">"] : List String).contains t then "operator"
      else if (["(", ")", ",", ";", "[", "]"] : List String).contains t then "punctuation"
      else if EarleyCaseLR.tokDfa_2 t then "ident"
      else "unknown"
    (t, cls))


end KayoSpec.EarleySpec
