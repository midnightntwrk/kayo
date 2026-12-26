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


@[inline] private def layoutFast (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == Char.ofNat 11 || c == Char.ofNat 12 || c == '\r'

@[csimp] theorem layoutChar_eq_fast : @layoutChar = @layoutFast := by
  funext c
  simp only [layoutChar, layoutFast, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_assoc]

@[inline] private def punctuationFast (c : Char) : Bool :=
  c == '{' || c == '}' || c == '(' || c == ')' || c == '[' || c == ']' ||
    c == ',' || c == ':' || c == '='

private theorem punctuationFast_eq (c : Char) :
    punctuationFast c = ['{','}','(',')','[',']',',',':','='].contains c := by
  simp only [punctuationFast, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_assoc]

@[inline] private def flushRange {s : String} (first pos : s.Pos) (ordered : first ≤ pos)
    (acc : List Token) : List Token :=
  if first == pos then acc else .word (s.slice first pos ordered).copy :: acc

@[inline] private def peek {s : String} (pos : s.Pos) : Char :=
  if h : pos = s.endPos then '\x00' else pos.get h

private def scanPos (emit : List Char → Except String String) {s : String}
    (first pos : s.Pos) (ordered : first ≤ pos) (acc : List Token) (mode : Mode) :
    Nat → Except String (List Token)
  | 0 => scanWith emit (s.slice first pos ordered).copy.toList.reverse acc mode (s.sliceFrom pos).copy.toList
  | n+1 =>
    if h : pos = s.endPos then
      match mode with
      | .normal | .line => .ok (flushRange first pos ordered acc).reverse
      | .block => .error "unclosed block comment"
      | .quoted | .escaped => .error "unclosed string literal"
    else
      let c := pos.get h
      let next := pos.next h
      match mode with
      | .line => scanPos emit next next (Std.le_refl _) acc (if c == '\n' then .normal else .line) n
      | .block =>
        if c == '*' && peek next == '/' then
          let after := next.nextn 1
          scanPos emit after after (Std.le_refl _) acc .normal n
        else scanPos emit next next (Std.le_refl _) acc .block n
      | .escaped => scanPos emit first next (Std.le_trans ordered String.Pos.le_next) acc .quoted n
      | .quoted =>
        if c == '"' then do
          let value ← emit (s.slice first pos ordered).copy.toList
          scanPos emit next next (Std.le_refl _) (.literal value :: acc) .normal n
        else
          scanPos emit first next (Std.le_trans ordered String.Pos.le_next) acc
            (if c == '\\' then .escaped else .quoted) n
      | .normal =>
        if c == '/' && peek next == '/' then
          let after := next.nextn 1
          scanPos emit after after (Std.le_refl _) (flushRange first pos ordered acc) .line n
        else if c == '/' && peek next == '*' then
          let after := next.nextn 1
          scanPos emit after after (Std.le_refl _) (flushRange first pos ordered acc) .block n
        else if c == '"' then
          scanPos emit next next (Std.le_refl _) (flushRange first pos ordered acc) .quoted n
        else if layoutChar c then
          scanPos emit next next (Std.le_refl _) (flushRange first pos ordered acc) .normal n
        else if punctuationFast c then
          scanPos emit next next (Std.le_refl _) (.word (String.singleton c) :: flushRange first pos ordered acc) .normal n
        else scanPos emit first next (Std.le_trans ordered String.Pos.le_next) acc .normal n

private theorem flushRange_eq {s : String} (first pos : s.Pos) (h : first ≤ pos) (acc : List Token) :
    flushRange first pos h acc = flush (s.slice first pos h).copy.toList.reverse acc := by
  by_cases eq : first = pos
  · subst first
    simp [flushRange, flush, String.copy_slice_self]
  · have nonempty : (s.slice first pos h).copy.toList ≠ [] := by
      have lt : first.offset.byteIdx < pos.offset.byteIdx := String.Pos.lt_iff.mp (Std.lt_of_le_of_ne h eq)
      simpa [String.toList_eq_nil_iff, String.Slice.isEmpty_iff] using Nat.ne_of_gt (Nat.sub_pos_of_lt lt)
    simp [flushRange, flush, eq, nonempty, List.isEmpty_iff]

private theorem scanTail_next {s : String} (p : s.Pos) (h : p ≠ s.endPos) :
    (s.sliceFrom p).copy.toList = p.get h :: (s.sliceFrom (p.next h)).copy.toList := by
  rw [(p.splits_next_right h).copy_sliceFrom_eq]
  simp

private theorem scanBuf_next {s : String} (first p : s.Pos) (h : first ≤ p) (hp : p ≠ s.endPos) :
    (s.slice first (p.next hp) (Std.le_trans h String.Pos.le_next)).copy.toList.reverse =
      p.get hp :: (s.slice first p h).copy.toList.reverse := by
  have eq := (String.splits_slice (Std.le_trans h String.Pos.le_next)
    (p.slice first (p.next hp) h String.Pos.le_next)).eq_append
  simp [String.copy_slice_next] at eq
  simp [eq]

private theorem peek_eq {s : String} (p : s.Pos) :
    peek p = (s.sliceFrom p).copy.toList.headD '\x00' := by
  unfold peek
  split
  next h => simp [h, String.copy_sliceFrom_startPos]
  next h => simp [scanTail_next p h]

private theorem scanTail_nextn {s : String} (p : s.Pos) :
    (s.sliceFrom (p.nextn 1)).copy.toList = (s.sliceFrom p).copy.toList.tail := by
  by_cases h : p = s.endPos
  · simp [h, String.copy_sliceFrom_startPos]
  · rw [String.Pos.nextn_add_one, dite_eq_right h, String.Pos.nextn_zero]
    simp [scanTail_next p h]

private theorem scanPos_eq (emit : List Char → Except String String) {s : String}
    (first pos : s.Pos) (h : first ≤ pos) (acc : List Token) (mode : Mode) (n : Nat) :
    scanPos emit first pos h acc mode n =
      scanWith emit (s.slice first pos h).copy.toList.reverse acc mode (s.sliceFrom pos).copy.toList := by
  induction n generalizing first pos acc mode with
  | zero => rfl
  | succ n ih =>
    rw [scanPos.eq_def]
    dsimp only
    split
    next hp =>
      subst pos
      cases mode <;> simp [String.copy_sliceFrom_startPos, scanWith, flushRange_eq]
    next hp =>
      rw [scanTail_next pos hp]
      cases mode <;> simp only [ih, String.copy_slice_self, String.toList_empty, List.reverse_nil,
        scanTail_nextn, peek_eq, flushRange_eq, scanBuf_next first pos h hp, punctuationFast_eq]
      case line => by_cases hc : pos.get hp = '\n' <;> simp [hc, scanWith]
      case escaped => rw [scanWith]
      case quoted =>
        by_cases hc : pos.get hp = '"' <;> by_cases hs : pos.get hp = '\\' <;> simp_all [scanWith]
      case block =>
        by_cases hc : pos.get hp = '*'
        · cases (s.sliceFrom (pos.next hp)).copy.toList with
          | nil => simp [hc, scanWith]
          | cons d ds => by_cases hd : d = '/' <;> simp [hc, hd, scanWith]
        · simp [hc, scanWith]
      case normal =>
        by_cases hc : pos.get hp = '/'
        · cases (s.sliceFrom (pos.next hp)).copy.toList with
          | nil => simp [hc, scanWith]
          | cons d ds =>
            by_cases h₁ : d = '/' <;> by_cases h₂ : d = '*' <;> simp [hc, h₁, h₂, scanWith]
        · by_cases hq : pos.get hp = '"' <;> simp [hc, hq, scanWith]

def lexWith (emit : List Char → Except String String) (text : String) : Except String (List Token) :=
  scanPos emit text.startPos text.startPos (Std.le_refl _) [] .normal text.utf8ByteSize

theorem lexWith_eq (emit : List Char → Except String String) (text : String) :
    lexWith emit text = scanWith emit [] [] .normal text.toList := by
  simp [lexWith, scanPos_eq]

def lexSlice (text : String) := lexWith (decode []) text

@[csimp] theorem lex_eq_lexSlice : @lex = @lexSlice := by
  funext text
  exact (lexWith_eq (decode []) text).symm

/-- Raw string matching could mistake the contents of a literal or
    comment for sugar. Test the token names after lexical analysis. -/
def Surface.isAssoc : Token → Bool
  | .word s => s == "\\left-assoc" || s == "\\right-assoc"
  | _ => false

inductive FastToken where
  | lbrace | rbrace | lparen | rparen | lbracket | rbracket | comma | colon | equal
  | word (s : String)
  | literal (s : String)
  deriving Inhabited

@[inline] def FastToken.erase : FastToken → Token
  | .lbrace => .word "{" | .rbrace => .word "}"
  | .lparen => .word "(" | .rparen => .word ")"
  | .lbracket => .word "[" | .rbracket => .word "]"
  | .comma => .word "," | .colon => .word ":" | .equal => .word "="
  | .word s => .word s | .literal s => .literal s

private def punct : Char → FastToken
  | '{' => .lbrace | '}' => .rbrace | '(' => .lparen | ')' => .rparen
  | '[' => .lbracket | ']' => .rbracket | ',' => .comma | ':' => .colon | '=' => .equal
  | c => .word (String.singleton c)

private theorem erase_punct (c : Char) : (punct c).erase = .word (String.singleton c) := by
  unfold punct
  split <;> rfl

structure TokenBuffer where
  items : Array FastToken
  hasAssoc : Bool
  exactAssoc : hasAssoc = (items.toList.map FastToken.erase).any Surface.isAssoc

namespace TokenBuffer

def tokens (b : TokenBuffer) := b.items.toList.map FastToken.erase

@[inline] def push (b : TokenBuffer) (t : FastToken) : TokenBuffer :=
  ⟨b.items.push t, b.hasAssoc || (match t with
    | .word s => Surface.isAssoc (.word s)
    | _ => false), by
      simp only [Array.toList_push, List.map_append, List.any_append, List.map_singleton,
        List.any_cons, List.any_nil, Bool.or_false, b.exactAssoc]
      cases t <;> rfl⟩

private theorem tokens_push (b : TokenBuffer) (t : FastToken) :
    (b.push t).tokens.reverse = t.erase :: b.tokens.reverse := by
  simp [tokens, push]

private def wrap : Token → FastToken
  | .word s => .word s
  | .literal s => .literal s

private theorem roundtrip (ts : List Token) :
    ((ts.map wrap).toArray.toList.map FastToken.erase) = ts := by
  have he (t : Token) : (wrap t).erase = t := by cases t <;> rfl
  simp [Function.comp_def, he]

private def ofList (ts : List Token) : TokenBuffer :=
  ⟨(ts.map wrap).toArray, ts.any Surface.isAssoc, by rw [roundtrip]⟩

end TokenBuffer

private structure Scanner where
  out : TokenBuffer
  words : Std.HashSet String

@[inline] private def Scanner.push (acc : Scanner) (t : FastToken) : Scanner :=
  { acc with out := acc.out.push t }

private def pushWord (out : TokenBuffer) (words : Std.HashSet String) (word : String) : Scanner :=
  ⟨out.push (.word word), if words.contains word then words else words.insert word⟩

@[noinline] private def pushShared (out : TokenBuffer) (words : Std.HashSet String)
    (word : String) : Scanner :=
  match words.get? word with
  | some shared => ⟨out.push (.word shared), words⟩
  | none => ⟨out.push (.word word), words.insert word⟩

@[csimp] private theorem pushWord_eq_shared : @pushWord = @pushShared := by
  funext out words word
  unfold pushWord pushShared
  cases h : words.contains word with
  | false => rw [Std.HashSet.get?_eq_none_of_contains_eq_false h]; rfl
  | true => rw [Std.HashSet.get?_eq_some_of_contains h]; rfl

@[inline] private def flushBuffer {s : String} (first pos : s.Pos) (ordered : first ≤ pos)
    (acc : Scanner) : Scanner :=
  if first == pos then acc else pushWord acc.out acc.words (s.slice first pos ordered).copy

private theorem flushBuffer_eq {s : String} (first pos : s.Pos) (ordered : first ≤ pos)
    (acc : Scanner) :
    (flushBuffer first pos ordered acc).out.tokens.reverse =
    flushRange first pos ordered acc.out.tokens.reverse := by
  unfold flushBuffer flushRange
  split
  · rfl
  · exact TokenBuffer.tokens_push ..

private def scanBuffer (emit : List Char → Except String String) {s : String}
    (first pos : s.Pos) (ordered : first ≤ pos) (acc : Scanner) (mode : Mode) :
    Nat → Except String (TokenBuffer)
  | 0 => (scanWith emit (s.slice first pos ordered).copy.toList.reverse acc.out.tokens.reverse mode
      (s.sliceFrom pos).copy.toList).map TokenBuffer.ofList
  | n+1 =>
    if h : pos = s.endPos then
      match mode with
      | .normal | .line => .ok (flushBuffer first pos ordered acc).out
      | .block => .error "unclosed block comment"
      | .quoted | .escaped => .error "unclosed string literal"
    else
      let c := pos.get h
      let next := pos.next h
      match mode with
      | .line => scanBuffer emit next next (Std.le_refl _) acc (if c == '\n' then .normal else .line) n
      | .block =>
        if c == '*' && peek next == '/' then
          let after := next.nextn 1
          scanBuffer emit after after (Std.le_refl _) acc .normal n
        else scanBuffer emit next next (Std.le_refl _) acc .block n
      | .escaped => scanBuffer emit first next (Std.le_trans ordered String.Pos.le_next) acc .quoted n
      | .quoted =>
        if c == '"' then do
          let value ← emit (s.slice first pos ordered).copy.toList
          scanBuffer emit next next (Std.le_refl _) (acc.push (.literal value)) .normal n
        else
          scanBuffer emit first next (Std.le_trans ordered String.Pos.le_next) acc
            (if c == '\\' then .escaped else .quoted) n
      | .normal =>
        if c == '/' && peek next == '/' then
          let after := next.nextn 1
          scanBuffer emit after after (Std.le_refl _) (flushBuffer first pos ordered acc) .line n
        else if c == '/' && peek next == '*' then
          let after := next.nextn 1
          scanBuffer emit after after (Std.le_refl _) (flushBuffer first pos ordered acc) .block n
        else if c == '"' then
          scanBuffer emit next next (Std.le_refl _) (flushBuffer first pos ordered acc) .quoted n
        else if layoutChar c then
          scanBuffer emit next next (Std.le_refl _) (flushBuffer first pos ordered acc) .normal n
        else if punctuationFast c then
          scanBuffer emit next next (Std.le_refl _) ((flushBuffer first pos ordered acc).push (punct c)) .normal n
        else scanBuffer emit first next (Std.le_trans ordered String.Pos.le_next) acc .normal n

private theorem scanBuffer_eq (emit : List Char → Except String String) {s : String}
    (first pos : s.Pos) (ordered : first ≤ pos) (acc : Scanner) (mode : Mode) (n : Nat) :
    (scanBuffer emit first pos ordered acc mode n).map TokenBuffer.tokens =
      scanPos emit first pos ordered acc.out.tokens.reverse mode n := by
  induction n generalizing first pos acc mode with
  | zero =>
    rw [scanBuffer, scanPos]
    cases scanWith emit (s.slice first pos ordered).copy.toList.reverse acc.out.tokens.reverse mode
        (s.sliceFrom pos).copy.toList with
    | error => rfl
    | ok ts => exact congrArg Except.ok (TokenBuffer.roundtrip ts)
  | succ n ih =>
    rw [scanBuffer.eq_def, scanPos.eq_def]
    dsimp only
    split
    · cases mode <;> try rfl
      all_goals rw [← flushBuffer_eq, List.reverse_reverse]; rfl
    · cases mode <;> dsimp only
      case quoted =>
        split
        · cases emit (s.slice first pos ordered).copy.toList <;> simp only [bind, Except.bind] <;> first | rfl | rw [ih, Scanner.push, TokenBuffer.tokens_push]; rfl
        · exact ih ..
      all_goals repeat' first | apply ih | (rw [ih]; simp only [Scanner.push, TokenBuffer.tokens_push, erase_punct, flushBuffer_eq]) | split

def tokenize (emit : List Char → Except String String) (text : String) :=
  scanBuffer emit text.startPos text.startPos (Std.le_refl _) ⟨⟨#[],false,rfl⟩, {}⟩
    .normal (text.utf8ByteSize + 1)

theorem tokenize_erase (emit : List Char → Except String String) (text : String) :
    (tokenize emit text).map TokenBuffer.tokens = scanWith emit [] [] .normal text.toList := by
  simp [tokenize, scanBuffer_eq, scanPos_eq, TokenBuffer.tokens]

end KoreLean.Parser
