module
public import Spec.Types
public import Spec.Ast

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
namespace KoreLR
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
  | v0 : KoreDoc → Value
  | v1 : KoreMode → Value
  | v2 : KoreReading → Value
  | v3 : KoreModule → Value
  | v4 : KoreSentence → Value
  | v5 : String → Value
  | v6 : KoreHead → Value
  | v7 : KoreSort → Value
  | v8 : KoreElemVar → Value
  | v9 : KoreSetVar → Value
  | v10 : KoreApp → Value
  | v11 : KorePattern → Value
  | v12 : (List KoreApp) → Value
  | v13 : (List KoreModule) → Value
  | v14 : (List KoreReading) → Value
  | v15 : (List KoreSentence) → Value
  | v16 : (List String) → Value
  | v17 : (List KoreSort) → Value
  | v18 : (List KorePattern) → Value
def as_v0 : Value → Option KoreDoc | .v0 x => some x | _ => none
def as_v1 : Value → Option KoreMode | .v1 x => some x | _ => none
def as_v2 : Value → Option KoreReading | .v2 x => some x | _ => none
def as_v3 : Value → Option KoreModule | .v3 x => some x | _ => none
def as_v4 : Value → Option KoreSentence | .v4 x => some x | _ => none
def as_v5 : Value → Option String | .v5 x => some x | _ => none
def as_v6 : Value → Option KoreHead | .v6 x => some x | _ => none
def as_v7 : Value → Option KoreSort | .v7 x => some x | _ => none
def as_v8 : Value → Option KoreElemVar | .v8 x => some x | _ => none
def as_v9 : Value → Option KoreSetVar | .v9 x => some x | _ => none
def as_v10 : Value → Option KoreApp | .v10 x => some x | _ => none
def as_v11 : Value → Option KorePattern | .v11 x => some x | _ => none
def as_v12 : Value → Option (List KoreApp) | .v12 x => some x | _ => none
def as_v13 : Value → Option (List KoreModule) | .v13 x => some x | _ => none
def as_v14 : Value → Option (List KoreReading) | .v14 x => some x | _ => none
def as_v15 : Value → Option (List KoreSentence) | .v15 x => some x | _ => none
def as_v16 : Value → Option (List String) | .v16 x => some x | _ => none
def as_v17 : Value → Option (List KoreSort) | .v17 x => some x | _ => none
def as_v18 : Value → Option (List KorePattern) | .v18 x => some x | _ => none
def termCount : Nat := 49
def rowOffsets : ByteArray := "AAAADAAAJAAAKAAALAAAMAAANAAAPAAARAAASAAAVAAAaAAAfAAAiAAAlAAAmAAAnAAAoAAAuAAAxAAA0AAA1AAA2AAA4AAA5AAA7AAA+AAADBAAIBAAKBAALBAAMBAAWBAAYBAAZBAAbBAAdBAAeBAAfBAAiBAABCAAgCAAqCAArCAAtCAAuCAAzCAA1CAA5CAA6CAA7CAA8CAA9CAA+CAA/CAAADAABDAACDAADDAAEDAAFDAAGDAAHDAAIDAAJDAAKDAALDAAMDAANDAAODAASDAAWDAAaDAAcDAAeDAAfDAAgDAAhDAAiDAAjDAAkDAAnDAAqDAAtDAAuDAAvDAA4DAA6DAA8DAAYEAAaEAAcEAAeEAAgEAAiEAAkEAAmEAAoEAAqEAAsEAAuEAAvEAAwEAAyEAA0EAA2EAA4EAA6EAA8EAA+EAA/EAAAFAAcFAAiFAAoFAAuFAAvFAAwFAAxFAAyFAAzFAA0FAA1FAA2FAA7FAAAGAABGAAFGAAJGAAKGAALGAAMGAANGAAOGAAPGAAQGAARGAASGAATGAAUGAAVGAAWGAAXGAAYGAAZGAAaGAAbGAAcGAAdGAAfGAAgGAAmGAArGAAwGAA1GAA6GAA/GAAEHAAJHAALHAANHAAPHAAQHAARHAASHAATHAAUHAAVHAAWHAAXHAAYHAAZHAAaHAAbHAAdHAAfHAAhHAAjHAAlHAAnHAAoHAApHAAqHAAtHAAwHAAyHAAzHAA0HAA1HAA2HAA3HAA4HAA5HAA6HAA8HAAYIAA0IAA6IAA7IAA8IAAYJAA3JAAWKAAyKAAOLAAQLAASLAATLAAULAAVLAAWLAAXLAAYLAA0LAAQMAARMAASMAATMAAcMAAdMAAeMAAfMAAgMAAhMAAiMAAjMAAlMAAmMAAnMAAoMAAsMAAwMAAxMAAyMAAzMAA0MAA1MAA2MAA3MAA4MAAUNAAwNAAxNAAyNAAzNAA0NAA1NAA2NAA3NAA7NAA/NAAFOAALOAANOAAPOAAROAAXOAAdOAAgOAAkOAAoOAAsOAAIPAAkPAAAQAAcQAAdQAAeQAA6QAAWRAAyRAAOSAASSAAuSAAySAAzSAA0SAA1SAA2SAA3SAA4SAA5SAA8SAA9SAA+SAA/SAAATAAETAAITAAJTAAKTAALTAAMTAANTAAWTAAfTAAlTAArTAAuTAA3TAAAUAAEUAAIUAAMUAAQUAAUUAAYUAA0UAAQVAAUVAAVVAAWVAAXVAAYVAAZVAAiVAArVAAHWAALWAAPWAAQWAAWWAAXWAAgWAA".toUTF8
def entries : ByteArray := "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".toUTF8
def prodMeta : ByteArray := "AAABAABAAEAABAANAACAABAACAABAADAADAAEAAHAAFAAFAAFAAIAAFAAIAAFAAKAAFAAKAAFAAOAAFAAIAAFAAIAAGAABAAHAAEAAHAAEAAIAABAAIAAEAAJAADAAKAADAALAAHAALAAHAAMAABAAMAABAAMAABAAMAABAAMAAGAAMAAGAAMAAHAAMAAHAAMAAHAAMAAJAAMAAJAAMAAJAAMAAJAAMAAIAAMAAIAAMAAJAAMAAJAAMAALAAMAALAAMAAHAAMAAJAAMAAHAAMAAGAAMAAGAANAABAANAADAAOAAAAAOAABAAPAABAAPAACAAQAABAAQAADAARAAAAARAABAASAAAAASAACAATAABAATAADAAUAAAAAUAABAAVAABAAVAADAAWAAAAAWAABAAXAABAAXAADAAYAAAAAYAABAA".toUTF8
def reductions0 : Array (List Value → Option Value) := #[
  fun xs => xs.head?,
  fun xs => do let v1 ← xs[1]?.bind as_v12; let v3 ← xs[3]?.bind as_v13; return .v0 (KoreDoc.Def v1 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v5; let v2 ← xs[2]?.bind as_v1; let v4 ← xs[4]?.bind as_v14; let v7 ← xs[7]?.bind as_v11; let v10 ← xs[10]?.bind as_v12; let v12 ← xs[12]?.bind as_v13; return .v0 (KoreDoc.Request v1 v2 v4 v7 v10 v12.reverse),
  fun _ => Option.some (.v1 (KoreMode.Default )),
  fun _ => Option.some (.v1 (KoreMode.Explicit )),
  fun xs => do let v0 ← xs[0]?.bind as_v5; let v2 ← xs[2]?.bind as_v5; return .v2 (KoreReading.Reading v0 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v5; let v2 ← xs[2]?.bind as_v15; let v5 ← xs[5]?.bind as_v12; return .v3 (KoreModule.Module v1 v2.reverse v5),
  fun xs => do let v1 ← xs[1]?.bind as_v5; let v3 ← xs[3]?.bind as_v12; return .v4 (KoreSentence.Import v1 v3),
  fun xs => do let v1 ← xs[1]?.bind as_v5; let v3 ← xs[3]?.bind as_v16; let v6 ← xs[6]?.bind as_v12; return .v4 (KoreSentence.SortDecl v1 v3 v6),
  fun xs => do let v1 ← xs[1]?.bind as_v5; let v3 ← xs[3]?.bind as_v16; let v6 ← xs[6]?.bind as_v12; return .v4 (KoreSentence.HookedSortDecl v1 v3 v6),
  fun xs => do let v1 ← xs[1]?.bind as_v6; let v3 ← xs[3]?.bind as_v17; let v6 ← xs[6]?.bind as_v7; let v8 ← xs[8]?.bind as_v12; return .v4 (KoreSentence.SymbolDecl v1 v3 v6 v8),
  fun xs => do let v1 ← xs[1]?.bind as_v6; let v3 ← xs[3]?.bind as_v17; let v6 ← xs[6]?.bind as_v7; let v8 ← xs[8]?.bind as_v12; return .v4 (KoreSentence.HookedSymbolDecl v1 v3 v6 v8),
  fun xs => do let v1 ← xs[1]?.bind as_v6; let v3 ← xs[3]?.bind as_v17; let v6 ← xs[6]?.bind as_v7; let v8 ← xs[8]?.bind as_v10; let v10 ← xs[10]?.bind as_v11; let v12 ← xs[12]?.bind as_v12; return .v4 (KoreSentence.AliasDecl v1 v3 v6 v8 v10 v12),
  fun xs => do let v2 ← xs[2]?.bind as_v16; let v4 ← xs[4]?.bind as_v11; let v6 ← xs[6]?.bind as_v12; return .v4 (KoreSentence.Axiom v2 v4 v6),
  fun xs => do let v2 ← xs[2]?.bind as_v16; let v4 ← xs[4]?.bind as_v11; let v6 ← xs[6]?.bind as_v12; return .v4 (KoreSentence.Claim v2 v4 v6),
  fun xs => do let v0 ← xs[0]?.bind as_v5; return .v5 (v0),
  fun xs => do let v0 ← xs[0]?.bind as_v5; let v2 ← xs[2]?.bind as_v16; return .v6 (KoreHead.Head v0 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v5; let v2 ← xs[2]?.bind as_v16; return .v6 (KoreHead.Head v0 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v5; return .v7 (KoreSort.Var v0),
  fun xs => do let v0 ← xs[0]?.bind as_v5; let v2 ← xs[2]?.bind as_v17; return .v7 (KoreSort.App v0 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v5; let v2 ← xs[2]?.bind as_v7; return .v8 (KoreElemVar.ElemVar v0 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v5; let v2 ← xs[2]?.bind as_v7; return .v9 (KoreSetVar.SetVar v0 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v5; let v2 ← xs[2]?.bind as_v17; let v5 ← xs[5]?.bind as_v18; return .v10 (KoreApp.App v0 v2 v5),
  fun xs => do let v0 ← xs[0]?.bind as_v5; let v2 ← xs[2]?.bind as_v17; let v5 ← xs[5]?.bind as_v18; return .v10 (KoreApp.App v0 v2 v5),
  fun xs => do let v0 ← xs[0]?.bind as_v8; return .v11 (KorePattern.ElemVar v0),
  fun xs => do let v0 ← xs[0]?.bind as_v9; return .v11 (KorePattern.SetVar v0),
  fun xs => do let v0 ← xs[0]?.bind as_v10; return .v11 (KorePattern.App v0),
  fun xs => do let v0 ← xs[0]?.bind as_v5; return .v11 (KorePattern.StrLit v0),
  fun xs => do let v2 ← xs[2]?.bind as_v7; return .v11 (KorePattern.Top v2),
  fun xs => do let v2 ← xs[2]?.bind as_v7; return .v11 (KorePattern.Bottom v2),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v5 ← xs[5]?.bind as_v11; return .v11 (KorePattern.Not v2 v5),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v5 ← xs[5]?.bind as_v18; return .v11 (KorePattern.And v2 v5)
]
def reductions1 : Array (List Value → Option Value) := #[
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v5 ← xs[5]?.bind as_v18; return .v11 (KorePattern.Or v2 v5),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v5 ← xs[5]?.bind as_v11; let v7 ← xs[7]?.bind as_v11; return .v11 (KorePattern.Implies v2 v5 v7),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v5 ← xs[5]?.bind as_v11; let v7 ← xs[7]?.bind as_v11; return .v11 (KorePattern.Iff v2 v5 v7),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v5 ← xs[5]?.bind as_v8; let v7 ← xs[7]?.bind as_v11; return .v11 (KorePattern.Exists v2 v5 v7),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v5 ← xs[5]?.bind as_v8; let v7 ← xs[7]?.bind as_v11; return .v11 (KorePattern.Forall v2 v5 v7),
  fun xs => do let v4 ← xs[4]?.bind as_v9; let v6 ← xs[6]?.bind as_v11; return .v11 (KorePattern.Mu v4 v6),
  fun xs => do let v4 ← xs[4]?.bind as_v9; let v6 ← xs[6]?.bind as_v11; return .v11 (KorePattern.Nu v4 v6),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v4 ← xs[4]?.bind as_v7; let v7 ← xs[7]?.bind as_v11; return .v11 (KorePattern.Ceil v2 v4 v7),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v4 ← xs[4]?.bind as_v7; let v7 ← xs[7]?.bind as_v11; return .v11 (KorePattern.Floor v2 v4 v7),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v4 ← xs[4]?.bind as_v7; let v7 ← xs[7]?.bind as_v11; let v9 ← xs[9]?.bind as_v11; return .v11 (KorePattern.Equals v2 v4 v7 v9),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v4 ← xs[4]?.bind as_v7; let v7 ← xs[7]?.bind as_v11; let v9 ← xs[9]?.bind as_v11; return .v11 (KorePattern.In v2 v4 v7 v9),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v5 ← xs[5]?.bind as_v11; return .v11 (KorePattern.Next v2 v5),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v5 ← xs[5]?.bind as_v11; let v7 ← xs[7]?.bind as_v11; return .v11 (KorePattern.Rewrites v2 v5 v7),
  fun xs => do let v2 ← xs[2]?.bind as_v7; let v5 ← xs[5]?.bind as_v5; return .v11 (KorePattern.Dv v2 v5),
  fun xs => do let v4 ← xs[4]?.bind as_v10; return .v11 (KorePattern.LeftAssoc v4),
  fun xs => do let v4 ← xs[4]?.bind as_v10; return .v11 (KorePattern.RightAssoc v4),
  fun xs => do let v0 ← xs[0]?.bind as_v10; return .v12 ([v0]),
  fun xs => do let v0 ← xs[0]?.bind as_v12; let v2 ← xs[2]?.bind as_v10; return .v12 (v2 :: v0),
  fun _ => Option.some (.v12 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v12; return .v12 (v0.reverse),
  fun xs => do let v0 ← xs[0]?.bind as_v3; return .v13 ([v0]),
  fun xs => do let v0 ← xs[0]?.bind as_v13; let v1 ← xs[1]?.bind as_v3; return .v13 (v1 :: v0),
  fun xs => do let v0 ← xs[0]?.bind as_v2; return .v14 ([v0]),
  fun xs => do let v0 ← xs[0]?.bind as_v14; let v2 ← xs[2]?.bind as_v2; return .v14 (v2 :: v0),
  fun _ => Option.some (.v14 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v14; return .v14 (v0.reverse),
  fun _ => Option.some (.v15 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v15; let v1 ← xs[1]?.bind as_v4; return .v15 (v1 :: v0),
  fun xs => do let v0 ← xs[0]?.bind as_v5; return .v16 ([v0]),
  fun xs => do let v0 ← xs[0]?.bind as_v16; let v2 ← xs[2]?.bind as_v5; return .v16 (v2 :: v0),
  fun _ => Option.some (.v16 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v16; return .v16 (v0.reverse)
]
def reductions2 : Array (List Value → Option Value) := #[
  fun xs => do let v0 ← xs[0]?.bind as_v7; return .v17 ([v0]),
  fun xs => do let v0 ← xs[0]?.bind as_v17; let v2 ← xs[2]?.bind as_v7; return .v17 (v2 :: v0),
  fun _ => Option.some (.v17 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v17; return .v17 (v0.reverse),
  fun xs => do let v0 ← xs[0]?.bind as_v11; return .v18 ([v0]),
  fun xs => do let v0 ← xs[0]?.bind as_v18; let v2 ← xs[2]?.bind as_v11; return .v18 (v2 :: v0),
  fun _ => Option.some (.v18 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v18; return .v18 (v0.reverse)
]
def reductions : Array (List Value → Option Value) := reductions0 ++ reductions1 ++ reductions2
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
  runDfa 0 "AAAACAAAEAAA".toUTF8 "J0ABAAgACBAAJ0ABAAgACBAA".toUTF8 "01".toUTF8 tok
def tokPrefix_0 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAACAAAEAAA".toUTF8 "J0ABAAgACBAAJ0ABAAgACBAA".toUTF8 "01".toUTF8 bs pos
def tokDfa_1 (tok : String) : Bool :=
  runDfa 0 "AAAABAAACAAAMAAANAAAOAAAPAAAQAAARAAASAAATAAA".toUTF8 "v8CBAAv8CCAAAkACAAL8HCAAC/NDAAgDOEAAhzOFAAt3OGAAu/OFAAwDPHAAxPPIAA0TPJAAA+LCAAg+LDAAA+LDAAA+JDAAQ+LFAAA+LFAAA+IFAA".toUTF8 "0010000000".toUTF8 tok
def tokPrefix_1 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAABAAACAAAMAAANAAAOAAAPAAAQAAARAAASAAATAAA".toUTF8 "v8CBAAv8CCAAAkACAAL8HCAAC/NDAAgDOEAAhzOFAAt3OGAAu/OFAAwDPHAAxPPIAA0TPJAAA+LCAAg+LDAAA+LDAAA+JDAAQ+LFAAA+LFAAA+IFAA".toUTF8 "0010000000".toUTF8 bs pos
def tokDfa_2 (tok : String) : Bool :=
  runDfa 0 "AAAABAAACAAANAAAaAAAbAAAcAAAdAAAeAAAfAAAgAAAhAAAhAAAiAAAjAAAkAAAlAAAmAAAnAAAoAAA".toUTF8 "v8CBAAqoCCAAAkCCAAqoCDAAr8HCAAC/NEAAgDOFAAhzOGAAt3OHAAu/OGAAwDPIAAxPPJAA0TPKAAAkCCAAqoCDAAr4CCAAv8CLAAw8HCAAC/NMAAgDONAAhzOOAAt3OPAAu/OOAAwDPQAAxPPRAA0TPSAAA+LCAAg+LEAAA+LEAAA+JEAAQ+LGAAA+LGAAA+IGAAA+LCAAg+LMAAA+LMAAA+JMAAQ+LOAAA+LOAAA+IOAA".toUTF8 "0000000000010000000".toUTF8 tok
def tokPrefix_2 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAABAAACAAANAAAaAAAbAAAcAAAdAAAeAAAfAAAgAAAhAAAhAAAiAAAjAAAkAAAlAAAmAAAnAAAoAAA".toUTF8 "v8CBAAqoCCAAAkCCAAqoCDAAr8HCAAC/NEAAgDOFAAhzOGAAt3OHAAu/OGAAwDPIAAxPPJAA0TPKAAAkCCAAqoCDAAr4CCAAv8CLAAw8HCAAC/NMAAgDONAAhzOOAAt3OPAAu/OOAAwDPQAAxPPRAA0TPSAAA+LCAAg+LEAAA+LEAAA+JEAAQ+LGAAA+LGAAA+IGAAA+LCAAg+LMAAA+LMAAA+JMAAQ+LOAAA+LOAAA+IOAA".toUTF8 "0000000000010000000".toUTF8 bs pos
def tokDfa_3 (tok : String) : Bool :=
  runDfa 0 "AAAABAAAOAAAOAAAXAAAYAAAZAAAaAAAbAAAcAAAdAAAeAAAfAAAmAAApAAAqAAAtAAAuAAAxAAA0AAA2AAA5AAA8AAA/AAADBAAEBAAHBAAKBAANBAAUBAAXBAAaBAAdBAAeBAAhBAAkBAAnBAAqBAAtBAAwBAAzBAA2BAA5BAA8BAA/BAACCAAFCAA".toUTF8 "iICBAAAECBAAiICCAAjsFBAAcxFDAAd9HBAAC/NEAAgDOFAAhzOGAAt3OHAAu/OGAAwDPIAAxPPJAA0TPKAAiICBAAVVFLAAcxFBAAmZGBAAu5GBAAyJHBAA0RHBAA1VHMAA4hHNAAA+LBAAg+LEAAA+LEAAA+JEAAQ+LGAAA+LGAAA+IGAAwADOAAwkDPAABNEPAAEREQAAFZERAAhNGPAAkRGQAAlZGRAAwkDSAABZESAAhZGSAAwADTAAwkDUAABZEUAAhZGUAAwcDVAAwkDWAABZEWAAhZGWAAwkDBAABZEBAAhZGBAAwADXAAxEDYAAwkDZAABZEZAAhZGZAAwkDaAABZEaAAhZGaAAwkDbAABZEbAAhZGbAAwADcAAxkDdAABZEdAAhZGdAAwADeAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAAwkDfAABNEfAAEREgAAFZEhAAhNGfAAkRGgAAlZGhAAwkDiAABZEiAAhZGiAAwkDjAABZEjAAhZGjAAwkDkAABZEkAAhZGkAAwcDlAAwkDmAABZEmAAhZGmAAwkDnAABZEnAAhZGnAAwkDoAABZEoAAhZGoAAwkDpAABZEpAAhZGpAAwkDqAABZEqAAhZGqAAwkDrAABZErAAhZGrAAwkDsAABZEsAAhZGsAAwkDtAABZEtAAhZGtAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAA".toUTF8 "0010000000000000000000000000000000000000000000".toUTF8 tok
def tokPrefix_3 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAABAAAOAAAOAAAXAAAYAAAZAAAaAAAbAAAcAAAdAAAeAAAfAAAmAAApAAAqAAAtAAAuAAAxAAA0AAA2AAA5AAA8AAA/AAADBAAEBAAHBAAKBAANBAAUBAAXBAAaBAAdBAAeBAAhBAAkBAAnBAAqBAAtBAAwBAAzBAA2BAA5BAA8BAA/BAACCAAFCAA".toUTF8 "iICBAAAECBAAiICCAAjsFBAAcxFDAAd9HBAAC/NEAAgDOFAAhzOGAAt3OHAAu/OGAAwDPIAAxPPJAA0TPKAAiICBAAVVFLAAcxFBAAmZGBAAu5GBAAyJHBAA0RHBAA1VHMAA4hHNAAA+LBAAg+LEAAA+LEAAA+JEAAQ+LGAAA+LGAAA+IGAAwADOAAwkDPAABNEPAAEREQAAFZERAAhNGPAAkRGQAAlZGRAAwkDSAABZESAAhZGSAAwADTAAwkDUAABZEUAAhZGUAAwcDVAAwkDWAABZEWAAhZGWAAwkDBAABZEBAAhZGBAAwADXAAxEDYAAwkDZAABZEZAAhZGZAAwkDaAABZEaAAhZGaAAwkDbAABZEbAAhZGbAAwADcAAxkDdAABZEdAAhZGdAAwADeAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAAwkDfAABNEfAAEREgAAFZEhAAhNGfAAkRGgAAlZGhAAwkDiAABZEiAAhZGiAAwkDjAABZEjAAhZGjAAwkDkAABZEkAAhZGkAAwcDlAAwkDmAABZEmAAhZGmAAwkDnAABZEnAAhZGnAAwkDoAABZEoAAhZGoAAwkDpAABZEpAAhZGpAAwkDqAABZEqAAhZGqAAwkDrAABZErAAhZGrAAwkDsAABZEsAAhZGsAAwkDtAABZEtAAhZGtAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAAwkDBAABZEBAAhZGBAA".toUTF8 "0010000000000000000000000000000000000000000000".toUTF8 bs pos
def tokDfa_4 (tok : String) : Bool :=
  runDfa 0 "AAAABAAADAAAIAAA".toUTF8 "ABEBAABpFCAAhpHCAAncCCAAt0CCAAwkDCAABpFCAAhpHCAA".toUTF8 "001".toUTF8 tok
def tokPrefix_4 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAABAAADAAAIAAA".toUTF8 "ABEBAABpFCAAhpHCAAncCCAAt0CCAAwkDCAABpFCAAhpHCAA".toUTF8 "001".toUTF8 bs pos
def tokDfa_5 (tok : String) : Bool :=
  runDfa 0 "AAAABAAADAAAIAAA".toUTF8 "cxFBAABpFCAAhpHCAAncCCAAt0CCAAwkDCAABpFCAAhpHCAA".toUTF8 "001".toUTF8 tok
def tokPrefix_5 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAABAAADAAAIAAA".toUTF8 "cxFBAABpFCAAhpHCAAncCCAAt0CCAAwkDCAABpFCAAhpHCAA".toUTF8 "001".toUTF8 bs pos
def tokDfa_6 (tok : String) : Bool :=
  runDfa 0 "AAAACAAAHAAA".toUTF8 "BpFBAAhpHBAAncCBAAt0CBAAwkDBAABpFBAAhpHBAA".toUTF8 "01".toUTF8 tok
def tokPrefix_6 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAACAAAHAAA".toUTF8 "BpFBAAhpHBAAncCBAAt0CBAAwkDBAABpFBAAhpHBAA".toUTF8 "01".toUTF8 bs pos
def symbols := (["hooked-symbol", "\\right-assoc", "\\left-assoc", "hooked-sort", "#explicit", "\\rewrites", "#default", "\\implies", "\\bottom", "\\equals", "\\exists", "\\forall", "\\floor", "\\ceil", "\\next", "#run", "\\and", "\\iff", "\\not", "\\top", "\\dv", "\\in", "\\mu", "\\nu", "\\or", ":=", "(", ")", ",", ":", "=", "[", "]", "{", "}"] : List String).map String.toList
def literals : List (String × Nat) := [("#default", 10), ("#explicit", 11), ("#run", 4), ("(", 6), (")", 7), (",", 2), (":", 20), (":=", 24), ("=", 13), ("[", 1), ("\\and", 32), ("\\bottom", 30), ("\\ceil", 40), ("\\dv", 46), ("\\equals", 42), ("\\exists", 36), ("\\floor", 41), ("\\forall", 37), ("\\iff", 35), ("\\implies", 34), ("\\in", 43), ("\\left-assoc", 47), ("\\mu", 38), ("\\next", 44), ("\\not", 31), ("\\nu", 39), ("\\or", 33), ("\\rewrites", 45), ("\\right-assoc", 48), ("\\top", 29), ("]", 3), ("alias", 22), ("axiom", 25), ("claim", 26), ("endmodule", 15), ("hooked-sort", 18), ("hooked-symbol", 21), ("import", 16), ("module", 14), ("sort", 17), ("symbol", 19), ("where", 23), ("{", 8), ("}", 9)]
def litsSorted : List (String × ByteArray × Bool × Nat) := [("hooked-symbol", "hooked-symbol".toUTF8, true, 21), ("\\right-assoc", "\\right-assoc".toUTF8, true, 48), ("\\left-assoc", "\\left-assoc".toUTF8, true, 47), ("hooked-sort", "hooked-sort".toUTF8, true, 18), ("#explicit", "#explicit".toUTF8, true, 11), ("\\rewrites", "\\rewrites".toUTF8, true, 45), ("endmodule", "endmodule".toUTF8, true, 15), ("#default", "#default".toUTF8, true, 10), ("\\implies", "\\implies".toUTF8, true, 34), ("\\bottom", "\\bottom".toUTF8, true, 30), ("\\equals", "\\equals".toUTF8, true, 42), ("\\exists", "\\exists".toUTF8, true, 36), ("\\forall", "\\forall".toUTF8, true, 37), ("\\floor", "\\floor".toUTF8, true, 41), ("import", "import".toUTF8, true, 16), ("module", "module".toUTF8, true, 14), ("symbol", "symbol".toUTF8, true, 19), ("\\ceil", "\\ceil".toUTF8, true, 40), ("\\next", "\\next".toUTF8, true, 44), ("alias", "alias".toUTF8, true, 22), ("axiom", "axiom".toUTF8, true, 25), ("claim", "claim".toUTF8, true, 26), ("where", "where".toUTF8, true, 23), ("#run", "#run".toUTF8, true, 4), ("\\and", "\\and".toUTF8, true, 32), ("\\iff", "\\iff".toUTF8, true, 35), ("\\not", "\\not".toUTF8, true, 31), ("\\top", "\\top".toUTF8, true, 29), ("sort", "sort".toUTF8, true, 17), ("\\dv", "\\dv".toUTF8, true, 46), ("\\in", "\\in".toUTF8, true, 43), ("\\mu", "\\mu".toUTF8, true, 38), ("\\nu", "\\nu".toUTF8, true, 39), ("\\or", "\\or".toUTF8, true, 33), (":=", ":=".toUTF8, false, 24), ("(", "(".toUTF8, false, 6), (")", ")".toUTF8, false, 7), (",", ",".toUTF8, false, 2), (":", ":".toUTF8, false, 20), ("=", "=".toUTF8, false, 13), ("[", "[".toUTF8, false, 1), ("]", "]".toUTF8, false, 3), ("{", "{".toUTF8, false, 8), ("}", "}".toUTF8, false, 9)]
def skipDfas : List (ByteArray → Nat → Option Nat) := [tokPrefix_0, tokPrefix_1, tokPrefix_2]
def hasBlockSlashStar : Bool := true
def tokens : List (Nat × (String → Option Value)) := [(12, fun t => if tokDfa_3 t then some (.v5 t) else none), (28, fun t => if tokDfa_4 t then some (.v5 t) else none), (27, fun t => if tokDfa_5 t then some (.v5 t) else none), (5, fun t => if tokDfa_6 t then some (.v5 t) else none)]
def scanTokens : List (Nat × (ByteArray → Nat → Option Nat) × (String → Option Value)) := [(12, tokPrefix_3, fun t => some (.v5 t)), (28, tokPrefix_4, fun t => some (.v5 t)), (27, tokPrefix_5, fun t => some (.v5 t)), (5, tokPrefix_6, fun t => some (.v5 t))]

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
def parseChecked (ts : List String) : KayoParseStatus KoreDoc :=
  (parseLoop ((tokenFuelUnits ts + 2) * 718) [0] [] ts).andThen as_v0
def parse (ts : List String) : Option KoreDoc := (parseChecked ts).toOption
def parseStrChecked (src : String) : KayoParseStatus KoreDoc :=
  let bs := src.toUTF8
  match skipTrivia bs 0 with
  | none => .rejected
  | some p0 => (parseStrLoop ((bs.size + 2) * 718) [0] [] bs p0).andThen as_v0
def parseStr (src : String) : Option KoreDoc := (parseStrChecked src).toOption
end KoreLR
def __kayo_fn_Kore_lex (src : String) : List String := KoreLR.lex true true KoreLR.symbols src
def __kayo_fn_Kore_parse (ts : List String) : Option KoreDoc := KoreLR.parse ts
def __kayo_fn_Kore_parse_str (src : String) : Option KoreDoc :=
  KoreLR.parseStr src
def __kayo_fn_Kore_parse_checked (ts : List String) : Outcome (Option KoreDoc) :=
  (KoreLR.parseChecked ts).toOutcome
def __kayo_fn_Kore_parse_str_checked (src : String) : Outcome (Option KoreDoc) :=
  (KoreLR.parseStrChecked src).toOutcome
def __kayo_fn_Kore_highlight (toks : List String) : List (String × String) :=
  toks.map (fun t =>
    let cls : String :=
      if (["alias", "axiom", "claim", "endmodule", "import", "module", "sort", "symbol", "where"] : List String).contains t then "keyword"
      else if (["#default", "#explicit", "#run", ":", ":=", "=", "\\and", "\\bottom", "\\ceil", "\\dv", "\\equals", "\\exists", "\\floor", "\\forall", "\\iff", "\\implies", "\\in", "\\left-assoc", "\\mu", "\\next", "\\not", "\\nu", "\\or", "\\rewrites", "\\right-assoc", "\\top", "hooked-sort", "hooked-symbol"] : List String).contains t then "operator"
      else if (["(", ")", ",", "[", "]", "{", "}"] : List String).contains t then "punctuation"
      else if KoreLR.tokDfa_3 t then "string"
      else if KoreLR.tokDfa_4 t then "ident"
      else if KoreLR.tokDfa_5 t then "ident"
      else if KoreLR.tokDfa_6 t then "ident"
      else "unknown"
    (t, cls))


end KayoSpec
