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
