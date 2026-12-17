import KoreLean.Parser.Lexer
import KoreLean.Syntax

namespace KoreLean.Parser

abbrev P := StateT (List Token) (Except String)

def nextToken : P Token := do
  match ← get with
  | [] => throw "unexpected end of input"
  | t :: ts => set ts; return t

def word : P String := do
  let .word s ← nextToken | throw "expected a word"
  return s

def atWord (s : String) : P Bool := do
  return (← get).head? == some (.word s)

def expect (s : String) : P Unit := do
  let actual ← word
  unless actual == s do throw s!"expected '{s}', got '{actual}'"

def identOK (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all (fun x => x.isAlphanum || x == '\'' || x == '-') &&
    !["module","endmodule","import","sort","hooked-sort","symbol","hooked-symbol",
      "axiom","claim","alias","where"].contains s

def ident : P String := do
  let s ← word
  unless identOK s do throw s!"invalid identifier '{s}'"
  return s

def symbolOK (s : String) : Bool :=
  match s.toList with
  | '\\' :: cs => identOK (String.ofList cs)
  | _ => identOK s

def symbol : P String := do
  let s ← word
  unless symbolOK s do throw s!"invalid symbol '{s}'"
  return s

def more {α : Type} (p : P α) (stop : String) (acc : List α) : Nat → P (List α)
  | 0 => throw "unterminated list"
  | n + 1 => do
    let x ← p
    if ← atWord stop then
      expect stop
      return (x :: acc).reverse
    expect ","
    more p stop (x :: acc) n

def bracket {α : Type} (n : Nat) (l r : String) (p : P α) : P (List α) := do
  expect l
  if ← atWord r then
    expect r
    return []
  more p r [] n

def readSort : Nat → P KSort
  | 0 => throw "expected sort"
  | n + 1 => do
    let name ← ident
    if ← atWord "{" then
      return .app name (← bracket (n+1) "{" "}" (readSort n))
    return .var name

def chain (op : Pat → Pat → Pat) (unit : Pat) : List Pat → Pat
  | [] => unit
  | x :: xs => if xs.isEmpty then x else op x (chain op unit xs)

/-- Unlike t691 sugar, a matching-logic conjunction or disjunction
    has its own written sort. Keep it at arity one via the corresponding
    unit. This exposes the operand's sort obligation to ordinary P1.
    Empty and two-or-more operand forms keep their previous expansion. -/
def junction (op : Binary) (s : KSort) (unit : Pat) : List Pat → Pat
  | [p] => .bin op s p unit
  | ps => chain (Pat.bin op s) unit ps

def assoc (left : Bool) (h : Head) : List Pat → P Pat
  | [] => throw "kk:t691-assoc-chain"
  | x :: xs =>
    if left then pure (xs.foldl (fun a b => Pat.app h [a,b]) x)
    else pure (chain (fun a b => Pat.app h [a,b]) x (x :: xs))

def logicalNames : List String :=
  ["\\top","\\bottom","\\not","\\and","\\or","\\implies","\\iff","\\exists","\\forall",
   "\\mu","\\nu","\\ceil","\\floor","\\equals","\\in","\\next","\\rewrites","\\dv",
   "\\left-assoc","\\right-assoc"]

def application (name : String) (ss : List KSort) (args : List Pat) : P Pat := do
  match name, ss, args with
  | "\\top", [s], [] => return .top s
  | "\\bottom", [s], [] => return .bot s
  | "\\not", [s], [p] => return .un .neg s p
  | "\\next", [s], [p] => return .un .next s p
  | "\\and", [s], ps => return junction .conj s (.top s) ps
  | "\\or", [s], ps => return junction .disj s (.bot s) ps
  | "\\implies", [s], [p,q] => return .bin .imp s p q
  | "\\iff", [s], [p,q] => return .bin .iff s p q
  | "\\rewrites", [s], [p,q] => return .bin .rewrites s p q
  | "\\exists", [s], [.var x,p] =>
    if x.isSet then throw "expected an element variable"
    return .bind .ex s x p
  | "\\forall", [s], [.var x,p] =>
    if x.isSet then throw "expected an element variable"
    return .bind .all s x p
  | "\\mu", [], [.var x,p] =>
    unless x.isSet do throw "expected a set variable"
    return .bind .mu x.ty x p
  | "\\nu", [], [.var x,p] =>
    unless x.isSet do throw "expected a set variable"
    return .bind .nu x.ty x p
  | "\\ceil", [a,s], [p] => return .test .ceil a s p
  | "\\floor", [a,s], [p] => return .test .floor a s p
  | "\\equals", [a,s], [p,q] => return .cmp .eq a s p q
  | "\\in", [a,s], [p,q] => return .cmp .mem a s p q
  | "\\dv", [s], [.lit t] => return .dv s t
  | "\\left-assoc", [], [.app h ps] => assoc true h ps
  | "\\right-assoc", [], [.app h ps] => assoc false h ps
  | _, _, _ =>
    if logicalNames.contains name then throw s!"malformed connective '{name}'"
    return .app ⟨name, ss⟩ args

/-- Some argument positions require a specific written production.
    Inspect these before singleton and associative sugar lose their outer head. -/
def argumentShape (name : String) (ts : List Token) : Bool :=
  match name with
  | "\\dv" => match ts with
    | .word "(" :: .literal _ :: _ => true
    | _ => false
  | "\\exists" | "\\forall" | "\\mu" | "\\nu" => match ts with
    | .word "(" :: .word _ :: .word ":" :: _ => true
    | _ => false
  | "\\left-assoc" | "\\right-assoc" => match ts with
    | .word "(" :: .word n :: .word "{" :: _ => !logicalNames.contains n
    | _ => false
  | _ => true

def readArguments (name : String) (n : Nat) (p : P Pat) : P (List Pat) := do
  unless argumentShape name (← get) do throw s!"malformed arguments of '{name}'"
  bracket (n+1) "(" ")" p

/-- A callback selects how a written application enters the result.
    The ordinary parser desugars here. Surface validation can retain
    selected heads without a second implementation of the grammar. -/
def readPatWith (build : String → List KSort → List Pat → P Pat) : Nat → P Pat
  | 0 => throw "expected pattern"
  | n + 1 => do
    match ← nextToken with
    | .literal s => return .lit s
    | .word name =>
      if ← atWord ":" then
        expect ":"
        let (v, isSet) := match name.toList with
          | '@' :: cs => (String.ofList cs, true)
          | _ => (name, false)
        unless identOK v do throw "invalid variable name"
        return .var ⟨v, ← readSort n, isSet⟩
      unless symbolOK name do throw s!"invalid symbol '{name}'"
      let ss ← bracket (n+1) "{" "}" (readSort n)
      let ps ← readArguments name n (readPatWith build n)
      build name ss ps

abbrev readPat (n : Nat) := readPatWith application n

/-- Every recursive descent consumes at least one token. This bound comes
    from the input itself and is independent of the evaluator's budget. -/
def parseTokens {α : Type} (p : Nat → P α) (tokens : List Token) : Except String α := do
  let (x, tail) ← (p (tokens.length + 1)).run tokens
  unless tail.isEmpty do throw "unexpected trailing tokens"
  return x

def parseAll {α : Type} (p : Nat → P α) (text : String) : Except String α := do
  parseTokens p (← lex text)

def pattern (text : String) := parseAll readPat text

namespace Surface

/-- Keep t691 sugar in the *written* tree, even at zero or one operand.
    These applications of reserved words must never enter model semantics.
    Ordinary parsing, including the shape check on the inner application,
    is shared. A separate call to the normal parser constructs every Request. -/
def retain (name : String) (ss : List KSort) (args : List Pat) : P Pat :=
  match name, ss, args with
  | "\\left-assoc", [], [.app h ps] => pure (.app ⟨name, []⟩ [.app h ps])
  | "\\right-assoc", [], [.app h ps] => pure (.app ⟨name, []⟩ [.app h ps])
  | _, _, _ => application name ss args

end Surface

end KoreLean.Parser
