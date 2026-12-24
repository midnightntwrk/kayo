module

public import KayoPlausible.Testable

@[expose] public section
namespace KayoPlausible

structure Diagnostic where
  name : String
  result : CheckResult
  deriving Repr

def falsifyLaw {P : Sort _} (name : String) (cfg : Config) (prop : P) [Testable prop] :
    Diagnostic :=
  ⟨name, check cfg prop⟩

def falsifyLawGuarded {P : Sort _} (name : String) (guards : GuardDict) (cfg : Config) (prop : P)
    [Testable prop] : Diagnostic :=
  falsifyLaw name { cfg with guards } prop

instance : ToString Diagnostic where
  toString d := match d.result with
    | .passed n => s!"PASS {d.name} ({n} tests)"
    | .gaveUp n k => s!"GAVE UP {d.name} ({n} passed, {k} discards)"
    | .falsified w k seed => s!"FALSIFIED {d.name} [{w}] ({k} shrinks, seed {seed})"

def jsonHexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def escapeJsonChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
    let n := c.toNat
    if n == 0x08 then "\\b"
    else if n == 0x0c then "\\f"
    else if n < 0x20 then
      let hi := jsonHexDigit ((n / 16) % 16)
      let lo := jsonHexDigit (n % 16)
      String.ofList ['\\', 'u', '0', '0', hi, lo]
    else String.singleton c

def jsonString (s : String) : String :=
  let escaped := s.toList.foldl (fun acc c => acc ++ escapeJsonChar c) ""
  "\"" ++ escaped ++ "\""

def Diagnostic.toJsonLine (d : Diagnostic) (elapsedNs : Nat) : String :=
  let head := "\"name\":" ++ jsonString d.name
  let body := match d.result with
    | .passed n =>
      "\"status\":\"passed\",\"tests\":" ++ toString n
    | .gaveUp n k =>
      "\"status\":\"gaveUp\",\"passed\":" ++ toString n ++ ",\"discards\":" ++ toString k
    | .falsified w k seed =>
      "\"status\":\"falsified\",\"witness\":" ++ jsonString w ++
      ",\"shrinkSteps\":" ++ toString k ++
      ",\"seed\":" ++ jsonString (toString seed)
  "{" ++ head ++ "," ++ body ++ ",\"elapsedNs\":" ++ toString elapsedNs ++ "}"

def Diagnostic.toJsonArray (items : Array String) : String :=
  "[" ++ String.intercalate "," items.toList ++ "]"

end KayoPlausible
