import KoreLean.Builtins.Interface

namespace KoreLean.Builtin

namespace Scalar

def bool? : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def intBinary? (key out : String) (i j : Int) : Option String :=
  match out, key with
  | "INT.Int", "INT.add" => some (toString (i + j))
  | "INT.Int", "INT.sub" => some (toString (i - j))
  | "INT.Int", "INT.mul" => some (toString (i * j))
  | "BOOL.Bool", "INT.eq" => some (toString (i == j))
  | "BOOL.Bool", "INT.ne" => some (toString (i != j))
  | "BOOL.Bool", "INT.lt" => some (toString (decide (i < j)))
  | "BOOL.Bool", "INT.le" => some (toString (decide (i ≤ j)))
  | "BOOL.Bool", "INT.gt" => some (toString (decide (i > j)))
  | "BOOL.Bool", "INT.ge" => some (toString (decide (i ≥ j)))
  | _, _ => none

def boolBinary? (key : String) (i j : Bool) : Option String :=
  match key with
  | "BOOL.and" => some (toString (i && j))
  | "BOOL.or" => some (toString (i || j))
  | "BOOL.xor" => some (toString (i != j))
  | "BOOL.ne" => some (toString (i != j))
  | "BOOL.eq" => some (toString (i == j))
  | "BOOL.implies" => some (toString (!i || j))
  | _ => none

def textBinary? (key out x y : String) : Option String :=
  match out, key with
  | "STRING.String", "STRING.concat" => some (x ++ y)
  | "BOOL.Bool", "STRING.eq" => some (toString (x == y))
  | _, _ => none

def binary? (key a b out x y : String) : Option String := do
  guard (a == b)
  match a with
  | "INT.Int" =>
    let i ← intToken? x
    let j ← intToken? y
    intBinary? key out i j
  | "BOOL.Bool" =>
    guard (out == "BOOL.Bool")
    let i ← bool? x
    let j ← bool? y
    boolBinary? key i j
  | "STRING.String" => textBinary? key out x y
  | _ => none

end Scalar

def scalar? (sig : Signature) (c : Call) : Option Pat := do
  let out ← domainName? sig c.op.result
  match c.args with
  | [.dv s x, .dv t y] =>
    let a ← domainName? sig s
    let b ← domainName? sig t
    let value ← Scalar.binary? c.key a b out x y
    return .dv c.op.result value
  | [.dv s x] =>
    let a ← domainName? sig s
    guard (c.key == "BOOL.not" && a == "BOOL.Bool" && out == a && s == c.op.result)
    let b ← Scalar.bool? x
    return .dv c.op.result (toString (!b))
  | _ => none

def scalarHost : Host := fun sig _ c =>
  match Division.call? sig c with
  | some result => result
  | none =>
    match scalar? sig c with
    | some p => .value p
    | none => .unknown

def scalarPlugin : Plugin := ⟨fun sig _ => ScalarLaws sig, scalarHost⟩

end KoreLean.Builtin
