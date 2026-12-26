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

structure TokenMatcher where
  start : Nat
  step : Nat → UInt8 → Option Nat
  accepts : Nat → Bool

def dfaMatcher (start : Nat) (stateOff trans accept : ByteArray) : TokenMatcher where
  start := start
  step st b :=
    let lo := readU24 stateOff st
    let hi := readU24 stateOff (st + 1)
    dfaScan trans b.toNat (hi - lo) lo
  accepts st := accept[st]?.getD 48 == 49

def literalMatcher (pat : ByteArray) : TokenMatcher where
  start := 0
  step st b := if pat[st]? == some b then some (st + 1) else none
  accepts st := st == pat.size

def TokenMatcher.matchesSpec (matcher : TokenMatcher) (tok : String) : Bool :=
  if tok.isEmpty then false
  else
    match tok.toUTF8.toList.foldlM matcher.step matcher.start with
    | some st => matcher.accepts st
    | none => false

def TokenMatcher.matches (matcher : TokenMatcher) (tok : String) : Bool :=
  !tok.isEmpty &&
    match tok.toUTF8.foldlM matcher.step matcher.start with
    | some st => matcher.accepts st
    | none => false

private theorem byteList (bs : ByteArray) : bs.toList = bs.data.toList := by
  let rec go (i : Nat) (acc : List UInt8) :
      ByteArray.toList.loop bs i acc = acc.reverse ++ bs.data.toList.drop i := by
    rw [ByteArray.toList.loop]
    split
    · rename_i h
      rw [go (i + 1), List.reverse_cons, List.append_assoc, List.singleton_append]
      have hn : i < bs.data.toList.length := by simpa using h
      rw [← List.getElem_cons_drop hn]
      have get : bs.get! i = bs.data[i] := by simp [ByteArray.get!, h]
      rw [get, Array.getElem_toList]
    · rename_i h
      rw [List.drop_of_length_le (by simpa using Nat.le_of_not_gt h), List.append_nil]
  termination_by bs.size - i
  unfold ByteArray.toList
  simpa using go 0 []

private theorem byteFold (bs : ByteArray) (step : Nat → UInt8 → Option Nat) (init : Nat) :
    bs.foldlM step init = bs.data.foldlM step init := by
  have loop (n i st : Nat) :
      ByteArray.foldlM.loop step bs bs.size (Nat.le_refl _) n i st =
      Array.foldlM.loop step bs.data bs.size (Nat.le_refl _) n i st := by
    induction n generalizing i st with
    | zero => simp [ByteArray.foldlM.loop, Array.foldlM.loop]
    | succ n ih =>
      rw [ByteArray.foldlM.loop, Array.foldlM.loop]
      split
      · simp only [ih] <;> rfl
      · rfl
  unfold ByteArray.foldlM Array.foldlM
  simp only [ByteArray.size_data, dite_eq_left (Nat.le_refl _)]
  exact loop _ _ _

@[csimp] theorem TokenMatcher.matchesSpec_eq_fast : @TokenMatcher.matchesSpec = @TokenMatcher.matches := by
  funext matcher tok
  unfold TokenMatcher.matchesSpec TokenMatcher.matches
  rw [byteList, Array.foldlM_toList, byteFold]
  cases tok.isEmpty <;> simp

def runDfa (start : Nat) (stateOff trans accept : ByteArray) (tok : String) : Bool :=
  (dfaMatcher start stateOff trans accept).matchesSpec tok

def TokenMatcher.prefix (matcher : TokenMatcher) (bs : ByteArray) (pos : Nat) : Option Nat :=
  let rec go : Nat → Nat → Nat → Option Nat → Option Nat
    | 0, _, _, best => best
    | fuel + 1, st, i, best =>
      match bs[i]?.bind (matcher.step st) with
      | none => best
      | some st' =>
        let nextI := i + 1
        let best' := if matcher.accepts st' then some (nextI - pos) else best
        go fuel st' nextI best'
  go (bs.size - pos) matcher.start pos none

def dfaPrefix (start : Nat) (stateOff trans accept : ByteArray) (bs : ByteArray) (pos : Nat) : Option Nat :=
  (dfaMatcher start stateOff trans accept).prefix bs pos

def bytesStartsWith (bs pat : ByteArray) (pos : Nat) : Bool :=
  if pos + pat.size > bs.size then false
  else
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | fuel + 1, k =>
        if bs[pos + k]? == pat[k]? then go fuel (k + 1) else false
    go pat.size 0

def isUtf8Boundary (bs : ByteArray) (p : Nat) : Bool :=
  match bs[p]? with
  | none => true
  | some b => b < 128 || b ≥ 192

inductive TokenPrefixDecoder where
  | text
  | bool
  | int (positiveLimit negativeLimit : Option Nat)

private inductive IntPrefixState where
  | start
  | signed (negative : Bool)
  | leadingZero (limit : Option Nat)
  | digits (base : Nat) (limit : Option Nat) (magnitude : Nat) (seen : Bool)

private def intPrefixDigit (base : Nat) (limit : Option Nat) (magnitude : Nat) (seen : Bool)
    (b : UInt8) : Option (IntPrefixState × Bool) := do
  if b == 95 then return (.digits base limit magnitude seen, seen)
  let digit ←
    if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
    else if base == 16 && 97 ≤ b && b ≤ 102 then some (b.toNat - 87)
    else if base == 16 && 65 ≤ b && b ≤ 70 then some (b.toNat - 55)
    else none
  let next ← match limit with
    | none => some 0
    | some max =>
      let next := magnitude * base + digit
      if next ≤ max then some next else none
  return (.digits base limit next true, true)

private def intPrefixFirst (limit : Option Nat) (b : UInt8) : Option (IntPrefixState × Bool) :=
  if b == 48 then some (.leadingZero limit, true)
  else intPrefixDigit 10 limit 0 false b

private def intPrefixStep (positiveLimit negativeLimit : Option Nat)
    (state : IntPrefixState) (b : UInt8) : Option (IntPrefixState × Bool) :=
  match state with
  | .start =>
    if b == 45 then some (.signed true, false)
    else if b == 43 then some (.signed false, false)
    else intPrefixFirst positiveLimit b
  | .signed negative => intPrefixFirst (if negative then negativeLimit else positiveLimit) b
  | .leadingZero limit =>
    if b == 120 || b == 88 then some (.digits 16 limit 0 false, false)
    else intPrefixDigit 10 limit 0 true b
  | .digits base limit magnitude seen => intPrefixDigit base limit magnitude seen b

private inductive PrefixDecoderState where
  | text
  | bool (len : Nat)
  | int (positiveLimit negativeLimit : Option Nat) (state : IntPrefixState)

private def TokenPrefixDecoder.start (decoder : TokenPrefixDecoder) (bs : ByteArray) :
    Option PrefixDecoderState :=
  match decoder with
  | .text => some .text
  | .bool =>
    if bytesStartsWith bs "true".toUTF8 0 then some (.bool 4)
    else if bytesStartsWith bs "false".toUTF8 0 then some (.bool 5)
    else none
  | .int pos neg => some (.int pos neg .start)

private def PrefixDecoderState.step (decoder : PrefixDecoderState) (b : UInt8) (len : Nat)
    (boundary : Bool) : Option (PrefixDecoderState × Bool) :=
  match decoder with
  | .text => some (.text, boundary)
  | .bool size => if len ≤ size then some (decoder, len == size) else none
  | .int pos neg state => (intPrefixStep pos neg state b).map (fun (next, valid) => (.int pos neg next, valid))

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

def lookaheadSpec (s : Nat) (ts : List String) : Option (Nat × Value × List String) := do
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

private structure ActiveToken where
  action : Nat
  read : String → Option Value
  matcher : TokenMatcher
  state : Nat
  decoder : PrefixDecoderState

private def scanLookahead (bs : ByteArray) : Nat → Nat → List ActiveToken →
    Option (Nat × Nat × (String → Option Value)) → Option (Nat × Nat × (String → Option Value))
  | 0, _, _, best | _, _, [], best => best
  | fuel + 1, i, active, best => Id.run do
    let some b := bs[i]? | return best
    let len := i + 1
    let boundary := isUtf8Boundary bs len
    let mut next := []
    let mut best := best
    for t in active do
      if let some state := t.matcher.step t.state b then
        if let some (decoder, valid) := t.decoder.step b len boundary then
          if valid && len > (best.map Prod.fst |>.getD 0) && t.matcher.accepts state then
            best := some (len, t.action, t.read)
          next := { t with state, decoder } :: next
    return scanLookahead bs fuel len next.reverse best

-- A maximal punctuation token can close several nested types. Prefer the
-- whole token (including shifts), then the longest prefix the LR state accepts.
def lookahead (s : Nat) (ts : List String) : Option (Nat × Value × List String) := do
  match ts with
  | [] => return (cell s 0, .literal "", [])
  | t :: rest =>
    if t.isEmpty then
      let (a, v) ← choose s t
      return (a, v, ts)
    let bs := t.toUTF8
    let literal : Option (Nat × Nat × (String → Option Value)) :=
      litsSorted.findSome? fun (lit, pat, _, tid) =>
        let a := cell s tid
        if a != 0 && bytesStartsWith bs pat 0 then
          some (pat.size, a, fun _ => some (.literal lit))
        else none
    let best := if (literal.map Prod.fst |>.getD 0) == bs.size then literal
      else
        let active := lookaheadTokens.filterMap fun (tid, matcher, decoder, read) => do
          let action := cell s tid
          if action == 0 then none else
            let decoder ← decoder.start bs
            some { action, read, matcher, state := matcher.start, decoder }
        scanLookahead bs bs.size 0 active literal
    let (len, a, read) ← best
    if len == bs.size then
      let v ← read t
      return (a, v, ts)
    let pre ← String.fromUTF8? (bs.extract 0 len)
    let v ← read pre
    let suf ← String.fromUTF8? (bs.extract len bs.size)
    return (a, v, pre :: suf :: rest)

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
