module
public import MiniKSpec.KInKayoCmp
public import MiniKSpec.KInKayoCanon
public import MiniKSpec.Types

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.MiniKSpec
structure MiniKCompilerTapes where
  src_rules : (List (List String))
  kore_out : (List String)
  parsed_rules : (List KAst)
  term : KAst
  rewritten : Bool
  deriving Repr, BEq

instance : KayoCanon MiniKCompilerTapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"kore_out: {KayoCanon.kCanon x.kore_out}", s!"parsed_rules: {KayoCanon.kCanon x.parsed_rules}", s!"rewritten: {KayoCanon.kCanon x.rewritten}", s!"src_rules: {KayoCanon.kCanon x.src_rules}", s!"term: {KayoCanon.kCanon x.term}"]}})"

instance : KayoCmp MiniKCompilerTapes where
  kCmp a b := (match (KayoCmp.kCmp a.src_rules b.src_rules) with | .eq => (match (KayoCmp.kCmp a.kore_out b.kore_out) with | .eq => (match (KayoCmp.kCmp a.parsed_rules b.parsed_rules) with | .eq => (match (KayoCmp.kCmp a.term b.term) with | .eq => (KayoCmp.kCmp a.rewritten b.rewritten) | o => o) | o => o) | o => o) | o => o)

instance : KayoKeyOrd MiniKCompilerTapes where
  kLt a b := KayoCmp.kCmp a b == .lt

instance : HasKCompilerState MiniKCompilerTapes where
  get s := { src_rules := s.src_rules, kore_out := s.kore_out, parsed_rules := s.parsed_rules }
  set s g := { s with src_rules := g.src_rules, kore_out := g.kore_out, parsed_rules := g.parsed_rules }

abbrev MiniKCompilerState := Unit

structure MiniKCompilerCfg where
  tapes : MiniKCompilerTapes
  state : MiniKCompilerState
  deriving Repr, BEq

instance : KayoCmp MiniKCompilerCfg where
  kCmp a b := match KayoCmp.kCmp a.tapes b.tapes with | .eq => KayoCmp.kCmp a.state b.state | o => o

instance : KayoKeyOrd MiniKCompilerCfg where
  kLt a b := KayoCmp.kCmp a b == .lt

structure MiniKCompilerStepRec where
  tapes : MiniKCompilerTapes
  state : MiniKCompilerState
  event : Option KEvent
  deriving Repr, BEq

instance : KayoCanon MiniKCompilerStepRec where
  kCanon s :=
    let x := s.tapes
    s!"step(MiniKCompiler, state={KayoCanon.kCanon s.state}, tapes=\{{String.intercalate ", " [s!"kore_out: {KayoCanon.kCanon x.kore_out}", s!"parsed_rules: {KayoCanon.kCanon x.parsed_rules}", s!"rewritten: {KayoCanon.kCanon x.rewritten}", s!"src_rules: {KayoCanon.kCanon x.src_rules}", s!"term: {KayoCanon.kCanon x.term}"]}}, event={KayoCanon.kCanon s.event})"

instance : KayoCmp MiniKCompilerStepRec where
  kCmp a b := match KayoCmp.kCmp a.tapes b.tapes with | .eq => (match KayoCmp.kCmp a.state b.state with | .eq => KayoCmp.kCmp a.event b.event | o => o) | o => o

instance : KayoKeyOrd MiniKCompilerStepRec where
  kLt a b := KayoCmp.kCmp a b == .lt

namespace MiniKLR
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
  | v0 : KAst → Value
  | v1 : String → Value
  | v2 : Int → Value
def as_v0 : Value → Option KAst | .v0 x => some x | _ => none
def as_v1 : Value → Option String | .v1 x => some x | _ => none
def as_v2 : Value → Option Int | .v2 x => some x | _ => none
def termCount : Nat := 6
def rowOffsets : ByteArray := "AAAAEAAAIAAALAAAOAAAQAAASAAAWAAAaAAAdAAAgAAA".toUTF8
def entries : ByteArray := "BAAGAAEAAIAAFAAKAAHAAFAABAAGAAEAAIAAFAAKAAHAAGAAAAAJAACAAJAADAAJAAAAALAACAALAADAALAAAAABAADAAQAACAASAADAAQAABAAGAAEAAIAAFAAKAAHAAJAABAAGAAEAAIAAFAAKAAHAAKAAAAAHAACAAHAADAAHAAAAAFAACAAFAADAAQAA".toUTF8
def prodMeta : ByteArray := "AAABAABAAEAABAADAABAABAABAABAA".toUTF8
def reductions : Array (List Value → Option Value) := #[
  fun xs => xs.head?,
  fun xs => do let v1 ← xs[1]?.bind as_v0; let v3 ← xs[3]?.bind as_v0; return .v0 (KAst.Rule v1 v3),
  fun xs => do let v0 ← xs[0]?.bind as_v0; let v2 ← xs[2]?.bind as_v0; return .v0 (KAst.Add v0 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v2; return .v0 (KAst.Lit v0),
  fun xs => do let v0 ← xs[0]?.bind as_v1; return .v0 (KAst.Var v0)
]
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

theorem TokenMatcher.matchesSpec_eq_fast : @TokenMatcher.matchesSpec = @TokenMatcher.matches := by
  funext matcher tok
  unfold TokenMatcher.matchesSpec TokenMatcher.matches
  rw [byteList, Array.foldlM_toList, byteFold]
  cases tok.isEmpty <;> simp

def runDfa (start : Nat) (stateOff trans accept : ByteArray) (tok : String) : Bool :=
  (dfaMatcher start stateOff trans accept).matches tok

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

inductive IntPrefixState where
  | start
  | signed (negative : Bool)
  | leadingZero (limit : Option Nat)
  | digits (base : Nat) (limit : Option Nat) (magnitude : Nat) (seen : Bool)

def intPrefixDigit (base : Nat) (limit : Option Nat) (magnitude : Nat) (seen : Bool)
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

def intPrefixFirst (limit : Option Nat) (b : UInt8) : Option (IntPrefixState × Bool) :=
  if b == 48 then some (.leadingZero limit, true)
  else intPrefixDigit 10 limit 0 false b

def intPrefixStep (positiveLimit negativeLimit : Option Nat)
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

inductive PrefixDecoderState where
  | text
  | bool (len : Nat)
  | int (positiveLimit negativeLimit : Option Nat) (state : IntPrefixState)

def TokenPrefixDecoder.start (decoder : TokenPrefixDecoder) (bs : ByteArray) :
    Option PrefixDecoderState :=
  match decoder with
  | .text => some .text
  | .bool =>
    if bytesStartsWith bs "true".toUTF8 0 then some (.bool 4)
    else if bytesStartsWith bs "false".toUTF8 0 then some (.bool 5)
    else none
  | .int pos neg => some (.int pos neg .start)

def PrefixDecoderState.step (decoder : PrefixDecoderState) (b : UInt8) (len : Nat)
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

def tokMatcher_0 : TokenMatcher :=
  dfaMatcher 0 "AAAADAAAGAAA".toUTF8 "JoABAAN0ABAAgACBAAJoABAAN0ABAAgACBAA".toUTF8 "01".toUTF8
def tokDfa_0 (tok : String) : Bool := tokMatcher_0.matchesSpec tok
def tokPrefix_0 (bs : ByteArray) (pos : Nat) : Option Nat := tokMatcher_0.prefix bs pos
def tokMatcher_1 : TokenMatcher :=
  dfaMatcher 0 "AAAABAAACAAA".toUTF8 "wkDBAAwkDBAA".toUTF8 "01".toUTF8
def tokDfa_1 (tok : String) : Bool := tokMatcher_1.matchesSpec tok
def tokPrefix_1 (bs : ByteArray) (pos : Nat) : Option Nat := tokMatcher_1.prefix bs pos
def tokMatcher_2 : TokenMatcher :=
  dfaMatcher 0 "AAAADAAAHAAA".toUTF8 "BpFBAAf9FBAAhpHBAAwkDBAABpFBAAf9FBAAhpHBAA".toUTF8 "01".toUTF8
def tokDfa_2 (tok : String) : Bool := tokMatcher_2.matchesSpec tok
def tokPrefix_2 (bs : ByteArray) (pos : Nat) : Option Nat := tokMatcher_2.prefix bs pos
def symbols := (["=>", "+"] : List String).map String.toList
def literals : List (String × Nat) := [("+", 3), ("=>", 2), ("rule", 1)]
def litsSorted : List (String × ByteArray × Bool × Nat) := [("rule", "rule".toUTF8, true, 1), ("=>", "=>".toUTF8, false, 2), ("+", "+".toUTF8, false, 3)]
def skipDfas : List (ByteArray → Nat → Option Nat) := [tokPrefix_0]
def hasBlockSlashStar : Bool := false
def readTok_1 (t : String) : Option Value := (kayoParseIntTok t).map (fun n => .v2 n)
def readTok_2 (t : String) : Option Value := some (.v1 t)
def tokens : List (Nat × (String → Option Value)) := [(4, fun t => if tokDfa_1 t then readTok_1 t else none), (5, fun t => if tokDfa_2 t then readTok_2 t else none)]
def scanTokens : List (Nat × (ByteArray → Nat → Option Nat) × (String → Option Value)) := [(4, tokPrefix_1, readTok_1), (5, tokPrefix_2, readTok_2)]
def lookaheadTokens : List (Nat × TokenMatcher × TokenPrefixDecoder × (String → Option Value)) := [(4, tokMatcher_1, .int none none, readTok_1), (5, tokMatcher_2, .text, readTok_2)]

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

structure ActiveToken where
  action : Nat
  read : String → Option Value
  matcher : TokenMatcher
  state : Nat
  decoder : PrefixDecoderState

def scanLookahead (bs : ByteArray) : Nat → Nat → List ActiveToken →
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
def parseChecked (ts : List String) : KayoParseStatus KAst :=
  (parseLoop ((tokenFuelUnits ts + 2) * 25) [0] [] ts).andThen as_v0
def parse (ts : List String) : Option KAst := (parseChecked ts).toOption
def parseStrChecked (src : String) : KayoParseStatus KAst :=
  let bs := src.toUTF8
  match skipTrivia bs 0 with
  | none => .rejected
  | some p0 => (parseStrLoop ((bs.size + 2) * 25) [0] [] bs p0).andThen as_v0
def parseStr (src : String) : Option KAst := (parseStrChecked src).toOption
end MiniKLR
def __kayo_fn_MiniK_lex (src : String) : List String := MiniKLR.lex true true MiniKLR.symbols src
def __kayo_fn_MiniK_parse (ts : List String) : Option KAst := MiniKLR.parse ts
def __kayo_fn_MiniK_parse_str (src : String) : Option KAst :=
  MiniKLR.parseStr src
def __kayo_fn_MiniK_parse_checked (ts : List String) : Outcome (Option KAst) :=
  (MiniKLR.parseChecked ts).toOutcome
def __kayo_fn_MiniK_parse_str_checked (src : String) : Outcome (Option KAst) :=
  (MiniKLR.parseStrChecked src).toOutcome
def __kayo_fn_MiniK_highlight (toks : List String) : List (String × String) :=
  toks.map (fun t =>
    let cls : String :=
      if (["rule"] : List String).contains t then "keyword"
      else if (["+", "=>"] : List String).contains t then "operator"
      else if MiniKLR.tokDfa_1 t then "number"
      else if MiniKLR.tokDfa_2 t then "ident"
      else "unknown"
    (t, cls))

def __kayo_fn_int_digit (n : Int) : String :=
  Id.run ((pure (toString (n : Int))) : Id String)
def __kayo_fn_emit_kore_term (t : KAst) : String :=
  Id.run ((match t with | (KAst.Lit n) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "\\dv{SortInt{}}(\"" (__kayo_fn_int_digit n)) "\")")) | (KAst.Var x) => (pure (KayoConcat.kConcat x ":SortInt{}")) | (KAst.Add a b) => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "Lbl'_Plus_'{}(" (__kayo_fn_emit_kore_term a)) ", ") (__kayo_fn_emit_kore_term b)) ")")) | (KAst.Rule l r) => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "axiom{} \\rewrites{SortInt{}}(" (__kayo_fn_emit_kore_term l)) ", ") (__kayo_fn_emit_kore_term r)) ")"))) : Id String)
termination_by structural t
def __kayo_fn_match_and_subst (pat : KAst) (subj : KAst) (rhs : KAst) : (Option KAst) :=
  (match (pat, subj) with | ((KAst.Add (KAst.Var x) (KAst.Lit 0)), (KAst.Add a (KAst.Lit 0))) => (match rhs with | (KAst.Var y) => (if (x == y) then (Option.some a) else Option.none) | _ => Option.none) | _ => Option.none)
def MiniKCompiler_rule_compile_rule_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  (let src_rules := __kayo_cfg.tapes.src_rules; let kore_out := __kayo_cfg.tapes.kore_out; let parsed_rules := __kayo_cfg.tapes.parsed_rules; let term := __kayo_cfg.tapes.term; let rewritten := __kayo_cfg.tapes.rewritten; (match __kayo_cfg.tapes.src_rules with | __k_lh_6 :: __k_lt_7 => (let toks := __k_lh_6; (let rest := __k_lt_7; (let prs := __kayo_cfg.tapes.parsed_rules; (let ks := __kayo_cfg.tapes.kore_out; (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_MiniK_parse toks)); KayoRule.unwrap __k_tr_1); (let parsed := __k_wl_0; (do let __k_wev_2 ← (pure (KEvent.Compiled (__kayo_fn_emit_kore_term parsed))); (do let __k_nt_3 ← (pure rest); let __k_nt_4 ← (pure (prs ++ [parsed])); let __k_nt_5 ← (pure (ks ++ [(__kayo_fn_emit_kore_term parsed)])); pure ({ tapes := { __kayo_cfg.tapes with src_rules := __k_nt_3, kore_out := __k_nt_5, parsed_rules := __k_nt_4 }, state := __kayo_cfg.state }, (Option.some __k_wev_2)))))))))) | [] => KayoRule.propNone))

def MiniKCompiler_rule_apply_k_rule_1 (__kayo_hooks : __KayoHooks) (__kayo_cfg : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  (let src_rules := __kayo_cfg.tapes.src_rules; let kore_out := __kayo_cfg.tapes.kore_out; let parsed_rules := __kayo_cfg.tapes.parsed_rules; let term := __kayo_cfg.tapes.term; let rewritten := __kayo_cfg.tapes.rewritten; (match __kayo_cfg.tapes.src_rules with | [] => (match __kayo_cfg.tapes.parsed_rules with | __k_lh_5 :: __k_lt_6 => (match __k_lh_5 with | KAst.Rule __k_cv_7 __k_cv_8 => (let lhs := __k_cv_7; (let rhs := __k_cv_8; (let t := __kayo_cfg.tapes.term; (if __kayo_cfg.tapes.rewritten == false then (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_match_and_subst lhs t rhs)); KayoRule.unwrap __k_tr_1); (let next_t := __k_wl_0; (do let __k_wev_2 ← (pure (KEvent.Rewrote next_t)); (do let __k_nt_3 ← (pure next_t); let __k_nt_4 ← (pure true); pure ({ tapes := { __kayo_cfg.tapes with term := __k_nt_3, rewritten := __k_nt_4 }, state := __kayo_cfg.state }, (Option.some __k_wev_2)))))) else KayoRule.propNone)))) | _ => KayoRule.propNone) | [] => KayoRule.propNone) | _ => KayoRule.propNone))

inductive MiniKCompilerLabel where
  | auto

inductive MiniKCompilerAutoFrom (hooks : __KayoHooks) (c : MiniKCompilerCfg) : Nat → KayoStepOut MiniKCompilerCfg KEvent → Prop where
  | rule_compile_rule_0 {out : KayoStepOut MiniKCompilerCfg KEvent} (hit : MiniKCompiler_rule_compile_rule_0 hooks c = KayoStepOut.toRule out) : MiniKCompilerAutoFrom hooks c 2 out
  | skip_compile_rule_0 {out : KayoStepOut MiniKCompilerCfg KEvent} (skip : MiniKCompiler_rule_compile_rule_0 hooks c = .propNone) (next : MiniKCompilerAutoFrom hooks c 1 out) : MiniKCompilerAutoFrom hooks c 2 out
  | rule_apply_k_rule_1 {out : KayoStepOut MiniKCompilerCfg KEvent} (hit : MiniKCompiler_rule_apply_k_rule_1 hooks c = KayoStepOut.toRule out) : MiniKCompilerAutoFrom hooks c 1 out
  | skip_apply_k_rule_1 {out : KayoStepOut MiniKCompilerCfg KEvent} (skip : MiniKCompiler_rule_apply_k_rule_1 hooks c = .propNone) (next : MiniKCompilerAutoFrom hooks c 0 out) : MiniKCompilerAutoFrom hooks c 1 out

inductive MiniKCompilerStep (hooks : __KayoHooks) : MiniKCompilerCfg → MiniKCompilerLabel → KayoStepOut MiniKCompilerCfg KEvent → Prop where
  | auto {c : MiniKCompilerCfg} {out : KayoStepOut MiniKCompilerCfg KEvent} (h : MiniKCompilerAutoFrom hooks c 2 out) : MiniKCompilerStep hooks c .auto out

def MiniKCompiler_step_from (hooks : __KayoHooks) (c : MiniKCompilerCfg) : Nat → KayoRule (MiniKCompilerCfg × Option KEvent)
  | 0 => .propNone
  | k + 1 =>
    let rest := fun _ : Unit => MiniKCompiler_step_from hooks c k
    match k with
      | 1 => kayoDispatch (MiniKCompiler_rule_compile_rule_0 hooks c) rest
      | 0 => kayoDispatch (MiniKCompiler_rule_apply_k_rule_1 hooks c) rest
      | _ => .propNone

def MiniKCompiler_step_fn (hooks : __KayoHooks) (c : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  MiniKCompiler_step_from hooks c 2

def MiniKCompiler_eval_label (hooks : __KayoHooks) (c : MiniKCompilerCfg) : MiniKCompilerLabel → KayoRule (MiniKCompilerCfg × Option KEvent)
  | .auto => MiniKCompiler_step_fn hooks c

def MiniKCompilerAutoStep (hooks : __KayoHooks) (c : MiniKCompilerCfg) (ev : Option KEvent) (c' : MiniKCompilerCfg) : Prop :=
  MiniKCompilerStep hooks c .auto (.ok c' ev)

def MiniKCompilerHandledStep (hooks : __KayoHooks) (c : MiniKCompilerCfg) (ev : Option KEvent) (c' : MiniKCompilerCfg) : Prop :=
  ∃ lbl, MiniKCompilerStep hooks c lbl (.ok c' ev)

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : MiniKCompilerCfg} {ev ev₁ ev₂ : Option KEvent} {code : String}

theorem MiniKCompiler_auto_from_sound {out : KayoStepOut MiniKCompilerCfg KEvent}
    (h : MiniKCompiler_step_fn hooks c = KayoStepOut.toRule out) : MiniKCompilerAutoFrom hooks c 2 out := by
  unfold MiniKCompiler_step_fn at h
  unfold MiniKCompiler_step_from at h
  dsimp only at h
  rcases kayoDispatch_toRule.mp h with hit | ⟨skip, h⟩
  · exact .rule_compile_rule_0 hit
  refine .skip_compile_rule_0 skip ?_
  unfold MiniKCompiler_step_from at h
  dsimp only at h
  rcases kayoDispatch_toRule.mp h with hit | ⟨skip, h⟩
  · exact .rule_apply_k_rule_1 hit
  refine .skip_apply_k_rule_1 skip ?_
  unfold MiniKCompiler_step_from at h
  cases out <;> cases h

theorem MiniKCompiler_auto_from_complete {k : Nat} {out : KayoStepOut MiniKCompilerCfg KEvent}
    (h : MiniKCompilerAutoFrom hooks c k out) : MiniKCompiler_step_from hooks c k = KayoStepOut.toRule out := by
  induction h with
  | rule_compile_rule_0 hit => rw [MiniKCompiler_step_from]; exact kayoDispatch_toRule.mpr (.inl hit)
  | skip_compile_rule_0 skip _ ih => rw [MiniKCompiler_step_from]; exact kayoDispatch_toRule.mpr (.inr ⟨skip, ih⟩)
  | rule_apply_k_rule_1 hit => rw [MiniKCompiler_step_from]; exact kayoDispatch_toRule.mpr (.inl hit)
  | skip_apply_k_rule_1 skip _ ih => rw [MiniKCompiler_step_from]; exact kayoDispatch_toRule.mpr (.inr ⟨skip, ih⟩)


theorem MiniKCompiler_step_sound (h : MiniKCompiler_step_fn hooks c = .ok (c', ev)) : MiniKCompilerAutoStep hooks c ev c' :=
  .auto (MiniKCompiler_auto_from_sound (out := .ok c' ev) h)

theorem MiniKCompiler_step_complete (h : MiniKCompilerAutoStep hooks c ev c') : MiniKCompiler_step_fn hooks c = .ok (c', ev) := by
  cases h with
  | auto ha => exact MiniKCompiler_auto_from_complete ha

theorem MiniKCompiler_step_refused_sound (h : MiniKCompiler_step_fn hooks c = .refused code) : MiniKCompilerStep hooks c .auto (.refused code) :=
  .auto (MiniKCompiler_auto_from_sound (out := .refused code) h)

theorem MiniKCompiler_step_refused_complete (h : MiniKCompilerStep hooks c .auto (.refused code)) : MiniKCompiler_step_fn hooks c = .refused code := by
  cases h with
  | auto ha => exact MiniKCompiler_auto_from_complete ha

theorem MiniKCompiler_step_timeout_sound (h : MiniKCompiler_step_fn hooks c = .timeout) : MiniKCompilerStep hooks c .auto .timeout :=
  .auto (MiniKCompiler_auto_from_sound (out := .timeout) h)

theorem MiniKCompiler_step_timeout_complete (h : MiniKCompilerStep hooks c .auto .timeout) : MiniKCompiler_step_fn hooks c = .timeout := by
  cases h with
  | auto ha => exact MiniKCompiler_auto_from_complete ha

theorem MiniKCompiler_labeled_step_sound {lbl : MiniKCompilerLabel} {out : KayoStepOut MiniKCompilerCfg KEvent}
    (h : MiniKCompiler_eval_label hooks c lbl = KayoStepOut.toRule out) : MiniKCompilerStep hooks c lbl out := by
  cases lbl with
  | auto => exact .auto (MiniKCompiler_auto_from_sound h)

theorem MiniKCompiler_labeled_step_complete {lbl : MiniKCompilerLabel} {out : KayoStepOut MiniKCompilerCfg KEvent}
    (h : MiniKCompilerStep hooks c lbl out) :
    MiniKCompiler_eval_label hooks c lbl = KayoStepOut.toRule out := by
  unfold MiniKCompiler_eval_label
  cases h with
  | auto h => exact MiniKCompiler_auto_from_complete h

theorem MiniKCompiler_step_deterministic (a : MiniKCompilerAutoStep hooks c ev₁ c₁) (b : MiniKCompilerAutoStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((MiniKCompiler_step_complete a).symm.trans (MiniKCompiler_step_complete b)))

theorem MiniKCompiler_labeled_deterministic {lbl : MiniKCompilerLabel} {out₁ out₂ : KayoStepOut MiniKCompilerCfg KEvent}
    (a : MiniKCompilerStep hooks c lbl out₁) (b : MiniKCompilerStep hooks c lbl out₂) : out₁ = out₂ := by
  have eq := (MiniKCompiler_labeled_step_complete a).symm.trans (MiniKCompiler_labeled_step_complete b)
  cases out₁ <;> cases out₂ <;> simp_all [KayoStepOut.toRule]

def MiniKCompilerStepRel (hooks : __KayoHooks) (c c' : MiniKCompilerCfg) : Prop := ∃ ev, MiniKCompilerAutoStep hooks c ev c'

def MiniKCompilerHandledStepRel (hooks : __KayoHooks) (c c' : MiniKCompilerCfg) : Prop := ∃ ev, MiniKCompilerHandledStep hooks c ev c'

theorem MiniKCompiler_deterministic (hooks : __KayoHooks) : Deterministic (MiniKCompilerStepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (MiniKCompiler_step_deterministic h k).1

abbrev MiniKCompilerStar (hooks : __KayoHooks) := Star (MiniKCompilerStepRel hooks)
abbrev MiniKCompilerPreserved (hooks : __KayoHooks) := Preserved (MiniKCompilerStepRel hooks)
abbrev MiniKCompilerProgress (hooks : __KayoHooks) := Progress (MiniKCompilerStepRel hooks)
abbrev MiniKCompilerHandledStar (hooks : __KayoHooks) := Star (MiniKCompilerHandledStepRel hooks)
abbrev MiniKCompilerHandledPreserved (hooks : __KayoHooks) := Preserved (MiniKCompilerHandledStepRel hooks)
end

def MiniKCompiler_init_trace (tapes : MiniKCompilerTapes) : List MiniKCompilerStepRec :=
  [{ tapes := tapes, state := (), event := Option.none }]

def MiniKCompiler_step_exec (hooks : __KayoHooks) (c : MiniKCompilerCfg) : Outcome (Option (MiniKCompilerCfg × Option KEvent)) :=
  match MiniKCompiler_step_fn hooks c with
  | .ok r => .ok (Option.some r)
  | .timeout => .timeout
  | .refused code => .refused code
  | .propNone => .ok Option.none

def MiniKCompiler_run_loop (__kayo_hooks : __KayoHooks) (n : Nat) (tr : List MiniKCompilerStepRec) (handler : MiniKCompilerCfg → Outcome (Option (MiniKCompilerCfg × Option KEvent))) : Outcome (List MiniKCompilerStepRec) :=
  kayoRunLoop (fun r => { tapes := r.tapes, state := r.state }) (fun c ev => { tapes := c.tapes, state := c.state, event := ev }) (MiniKCompiler_step_exec __kayo_hooks) handler n tr

def MiniKCompiler_run_with (__kayo_hooks : __KayoHooks) (tapes : MiniKCompilerTapes) (handler : MiniKCompilerCfg → Outcome (Option (MiniKCompilerCfg × Option KEvent))) : Outcome (List MiniKCompilerStepRec) :=
  MiniKCompiler_run_loop __kayo_hooks 200000 (MiniKCompiler_init_trace tapes) handler

def MiniKCompiler_resume (__kayo_hooks : __KayoHooks) (tr : List MiniKCompilerStepRec) : Outcome (List MiniKCompilerStepRec) :=
  MiniKCompiler_run_loop __kayo_hooks 200000 tr (fun _ => .ok Option.none)

def MiniKCompilerTrace (hooks : __KayoHooks) : List MiniKCompilerStepRec → Prop :=
  KayoTrace (fun r => { tapes := r.tapes, state := r.state }) (fun r => r.event) (MiniKCompilerStep hooks)

def MiniKCompilerRun (hooks : __KayoHooks) : List MiniKCompilerStepRec → Prop :=
  KayoRun (fun r => r.state = () ∧ r.event = Option.none)
    (fun r => { tapes := r.tapes, state := r.state }) (fun r => r.event) (MiniKCompilerStep hooks)

theorem MiniKCompiler_step_exec_sound (hooks : __KayoHooks) (c nxt : MiniKCompilerCfg) (ev : Option KEvent)
    (h : MiniKCompiler_step_exec hooks c = .ok (Option.some (nxt, ev))) :
    ∃ lbl, MiniKCompilerStep hooks c lbl (.ok nxt ev) := by
  unfold MiniKCompiler_step_exec at h
  cases h_fn : MiniKCompiler_step_fn hooks c with
  | ok pair =>
    rw [h_fn] at h
    have eq := Option.some.inj (Outcome.ok.inj h)
    subst eq
    exact ⟨.auto, MiniKCompiler_step_sound h_fn⟩
  | timeout => rw [h_fn] at h; cases h
  | refused _ => rw [h_fn] at h; cases h
  | propNone => rw [h_fn] at h; cases h

theorem MiniKCompiler_run_with_sound (hooks : __KayoHooks) (tapes : MiniKCompilerTapes)
    (handler : MiniKCompilerCfg → Outcome (Option (MiniKCompilerCfg × Option KEvent)))
    (h_handler : ∀ c nxt ev, handler c = .ok (Option.some (nxt, ev)) → ∃ lbl, MiniKCompilerStep hooks c lbl (.ok nxt ev))
    {tr : List MiniKCompilerStepRec}
    (h_run : MiniKCompiler_run_with hooks tapes handler = .ok tr) :
    MiniKCompilerRun hooks tr :=
  kayoRunLoop_sound
    (fun _ _ => rfl) (fun _ _ => rfl)
    (MiniKCompiler_step_exec_sound hooks) h_handler
    200000 (MiniKCompiler_init_trace tapes) tr (KayoRun.single ⟨rfl, rfl⟩) h_run

def __kayo_query_compiled_kore_and_term (__kayo_hooks : __KayoHooks) (trace : (List MiniKCompilerStepRec)) : Outcome ((List String) × (KAst × (List (String × String)))) :=
  (do let __k_lv_1 ← (do let __k_fb_0 ← (KayoLift.kLift (kayoFieldLast trace)); pure (__k_fb_0).tapes); (let last := __k_lv_1; (pure ((last).kore_out, ((last).term, (__kayo_fn_MiniK_highlight ["rule", "X", "+", "0", "=>", "X"]))))))

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_lv_7 ← (do let __k_hk_0 ← (pure __kayo_hooks); let __kayo_hooks := __k_hk_0; let __k_mt_2 ← (pure [["rule", "X", "+", "0", "=>", "X"]]); let __k_mt_3 ← (pure ([] : List String)); let __k_mt_4 ← (pure ([] : List KAst)); let __k_mt_5 ← (pure (KAst.Add (KAst.Lit (7 : Int)) (KAst.Lit (0 : Int)))); let __k_mt_6 ← (pure false); let __k_tp_1 := ({ src_rules := __k_mt_2, kore_out := __k_mt_3, parsed_rules := __k_mt_4, term := __k_mt_5, rewritten := __k_mt_6 } : MiniKCompilerTapes); (MiniKCompiler_run_with __k_hk_0 __k_tp_1 (fun _ => pure Option.none))); (let t := __k_lv_7; (__kayo_query_compiled_kore_and_term __kayo_hooks t)))
  kayoFormatOutcome res


end KayoSpec.MiniKSpec
