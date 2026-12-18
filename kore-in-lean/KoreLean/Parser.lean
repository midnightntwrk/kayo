import KoreLean.Parser.Pattern
import KoreLean.Signature

namespace KoreLean.Parser

/-- An attribute and the left side of an alias must be written as ordinary
    applications. General pattern parsing may erase a connective around a
    singleton argument, so inspecting its result would admit extra syntax. -/
def applicationPatternWith (read : Nat → P Pat) (n : Nat) (reason : String) : P Pat := do
  let .word name ← nextToken | throw reason
  unless symbolOK name && !logicalNames.contains name do throw reason
  unless ← atWord "{" do throw reason
  let ss ← bracket (n+1) "{" "}" (readSort n)
  let ps ← bracket (n+1) "(" ")" (read n)
  return .app ⟨name, ss⟩ ps

abbrev applicationPattern (n : Nat) (reason : String) := applicationPatternWith readPat n reason

/-- The payloads of attributes follow their own vocabulary. They are
    excluded from the module-scoped P1 checks on formula bodies. -/
def attrsWith (read : Nat → P Pat) (n : Nat) : P Attrs :=
  bracket n "[" "]" (applicationPatternWith read n "expected an attribute application")

abbrev attrs (n : Nat) := attrsWith readPat n

def readSymbolWith (read : Nat → P Pat) (n : Nat) (tag : String) : P Sentence := do
  let name ← symbol
  let params ← bracket n "{" "}" ident
  let args ← bracket n "(" ")" (readSort n)
  expect ":"
  let result ← readSort n
  if tag == "alias" then
    expect "where"
    let lhs ← applicationPatternWith read n "kk:t419-alias-sentence"
    expect ":"
    expect "="
    let rhs ← read n
    return .aliasDecl ⟨name, params, args, result, false, ← attrsWith read n⟩ lhs rhs
  return .symbol ⟨name, params, args, result, tag == "hooked-symbol", ← attrsWith read n⟩

abbrev readSymbol (n : Nat) (tag : String) := readSymbolWith readPat n tag

def sentenceWith (read : Nat → P Pat) (n : Nat) : P Sentence := do
  let tag ← word
  match tag with
  | "import" => return .imports (← ident) (← attrsWith read n)
  | "sort" | "hooked-sort" =>
    let name ← ident
    let params ← bracket n "{" "}" ident
    return .sortDecl ⟨name, params, tag == "hooked-sort", ← attrsWith read n⟩
  | "symbol" | "hooked-symbol" | "alias" => readSymbolWith read n tag
  | "axiom" | "claim" =>
    let params ← bracket n "{" "}" ident
    let f : Formula := ⟨params, ← read n, ← attrsWith read n⟩
    return if tag == "axiom" then .ax f else .claim f
  | _ => throw s!"expected sentence, got '{tag}'"

abbrev sentence (n : Nat) := sentenceWith readPat n

def sentencesWith (read : Nat → P Pat) (acc : List Sentence) : Nat → P (List Sentence)
  | 0 => throw "missing endmodule"
  | n + 1 => do
    if ← atWord "endmodule" then
      expect "endmodule"
      return acc.reverse
    let s ← sentenceWith read n
    sentencesWith read (s :: acc) n

abbrev sentences (acc : List Sentence) (n : Nat) := sentencesWith readPat acc n

def modulesWith (read : Nat → P Pat) (acc : List KModule) : Nat → P (List KModule)
  | 0 => throw "expected module"
  | n + 1 => do
    if (← get).isEmpty then return acc.reverse
    expect "module"
    let name ← ident
    let ss ← sentencesWith read [] n
    let a ← attrsWith read n
    modulesWith read (⟨name, ss, a⟩ :: acc) n

abbrev modules (acc : List KModule) (n : Nat) := modulesWith readPat acc n

def definitionBody (read : Nat → P Pat) (n : Nat) : P Definition := do
  let a ← attrsWith read n
  let ms ← modulesWith read [] n
  if ms.isEmpty then throw "expected at least one module"
  return ⟨a, ms⟩

def definitionWith (read : Nat → P Pat) (text : String) : Except String Definition :=
  parseAll (definitionBody read) text

def definition (text : String) := definitionWith readPat text

def request (text root start : String) (r : Readings := []) : Except String Request := do
  return ⟨← definition text, root, ← pattern start, r, [], .auto⟩

end KoreLean.Parser
