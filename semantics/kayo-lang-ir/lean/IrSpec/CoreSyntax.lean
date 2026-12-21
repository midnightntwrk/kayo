module
public import IrSpec.Types
public import IrSpec.CoreAst

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
namespace CoreDumpLR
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
  | v0 : CoreProgram → Value
  | v1 : DataDecl → Value
  | v2 : ParamName → Value
  | v3 : FieldTy → Value
  | v4 : Variant → Value
  | v5 : CoreConst → Value
  | v6 : CoreFn → Value
  | v7 : Param → Value
  | v8 : CoreTest → Value
  | v9 : CoreTy → Value
  | v10 : Signed → Value
  | v11 : VarId → Value
  | v12 : MaybeExpr → Value
  | v13 : CoreExpr → Value
  | v14 : Node → Value
  | v15 : FieldExpr → Value
  | v16 : Arm → Value
  | v17 : CorePat → Value
  | v18 : BitPart → Value
  | v19 : FieldPat → Value
  | v20 : BuiltinOp → Value
  | v21 : (List DataDecl) → Value
  | v22 : (List CoreConst) → Value
  | v23 : (List CoreFn) → Value
  | v24 : (List CoreTest) → Value
  | v25 : (List ParamName) → Value
  | v26 : (List FieldTy) → Value
  | v27 : (List Variant) → Value
  | v28 : (List CoreTy) → Value
  | v29 : (List Param) → Value
  | v30 : (List CoreExpr) → Value
  | v31 : (List FieldExpr) → Value
  | v32 : (List Arm) → Value
  | v33 : (List CorePat) → Value
  | v34 : (List FieldPat) → Value
  | v35 : (List BitPart) → Value
  | v36 : String → Value
  | v37 : Int → Value
def as_v0 : Value → Option CoreProgram | .v0 x => some x | _ => none
def as_v1 : Value → Option DataDecl | .v1 x => some x | _ => none
def as_v2 : Value → Option ParamName | .v2 x => some x | _ => none
def as_v3 : Value → Option FieldTy | .v3 x => some x | _ => none
def as_v4 : Value → Option Variant | .v4 x => some x | _ => none
def as_v5 : Value → Option CoreConst | .v5 x => some x | _ => none
def as_v6 : Value → Option CoreFn | .v6 x => some x | _ => none
def as_v7 : Value → Option Param | .v7 x => some x | _ => none
def as_v8 : Value → Option CoreTest | .v8 x => some x | _ => none
def as_v9 : Value → Option CoreTy | .v9 x => some x | _ => none
def as_v10 : Value → Option Signed | .v10 x => some x | _ => none
def as_v11 : Value → Option VarId | .v11 x => some x | _ => none
def as_v12 : Value → Option MaybeExpr | .v12 x => some x | _ => none
def as_v13 : Value → Option CoreExpr | .v13 x => some x | _ => none
def as_v14 : Value → Option Node | .v14 x => some x | _ => none
def as_v15 : Value → Option FieldExpr | .v15 x => some x | _ => none
def as_v16 : Value → Option Arm | .v16 x => some x | _ => none
def as_v17 : Value → Option CorePat | .v17 x => some x | _ => none
def as_v18 : Value → Option BitPart | .v18 x => some x | _ => none
def as_v19 : Value → Option FieldPat | .v19 x => some x | _ => none
def as_v20 : Value → Option BuiltinOp | .v20 x => some x | _ => none
def as_v21 : Value → Option (List DataDecl) | .v21 x => some x | _ => none
def as_v22 : Value → Option (List CoreConst) | .v22 x => some x | _ => none
def as_v23 : Value → Option (List CoreFn) | .v23 x => some x | _ => none
def as_v24 : Value → Option (List CoreTest) | .v24 x => some x | _ => none
def as_v25 : Value → Option (List ParamName) | .v25 x => some x | _ => none
def as_v26 : Value → Option (List FieldTy) | .v26 x => some x | _ => none
def as_v27 : Value → Option (List Variant) | .v27 x => some x | _ => none
def as_v28 : Value → Option (List CoreTy) | .v28 x => some x | _ => none
def as_v29 : Value → Option (List Param) | .v29 x => some x | _ => none
def as_v30 : Value → Option (List CoreExpr) | .v30 x => some x | _ => none
def as_v31 : Value → Option (List FieldExpr) | .v31 x => some x | _ => none
def as_v32 : Value → Option (List Arm) | .v32 x => some x | _ => none
def as_v33 : Value → Option (List CorePat) | .v33 x => some x | _ => none
def as_v34 : Value → Option (List FieldPat) | .v34 x => some x | _ => none
def as_v35 : Value → Option (List BitPart) | .v35 x => some x | _ => none
def as_v36 : Value → Option String | .v36 x => some x | _ => none
def as_v37 : Value → Option Int | .v37 x => some x | _ => none
def termCount : Nat := 150
def rowOffsets : ByteArray := "AAAACAAAJAAAKAAASAAATAAAUAAAaAAAgAAAhAAAiAAAjAAAnAAAsAAAvAAAyAAA1AAA2AAA5AAA8AAA/AAACBAApBAAqBAAsBAAtBAAuBAAwBAAyBAAzBAA1BAA2BAA6BAA9BAABCAACCAAECAAHCAAKCAAOCAAwCAAzCAA1CAA4CAA7CAAiDAAmDAAnDAAoDAApDAAqDAAtDAAuDAAvDAAwDAAxDAAzDAA0DAA2DAA4DAA5DAA7DAA9DAAAEAACEAAEEAAFEAAgFAAhFAAiFAAjFAAkFAAlFAAnFAApFAArFAAtFAAuFAAvFAAxFAAyFAA1FAA7FAA8FAA/FAAFGAAGGAAIGAAMGAANGAAOGAAPGAAQGAARGAASGAAXGAAYGAAaGAAcGAAdGAAeGAAfGAAiGAAkGAAmGAAoGAAqGAAsGAAuGAAwGAAyGAA0GAA2GAA4GAA6GAA8GAA+GAAAHAACHAAEHAAGHAAIHAAKHAAMHAAOHAAQHAASHAAUHAAWHAAYHAAaHAAcHAAeHAAgHAAiHAAkHAAmHAAoHAAqHAAsHAAuHAAwHAAyHAA0HAA2HAA4HAA6HAA7HAA8HAA9HAA+HAA/HAAAIAABIAACIAADIAAEIAAFIAAGIAAHIAAIIAAJIAAKIAALIAAMIAANIAAOIAAPIAAQIAARIAASIAATIAAUIAAVIAAWIAAXIAAYIAAZIAAaIAAbIAAcIAAdIAAeIAAfIAAgIAAhIAAiIAAjIAAkIAAlIAAmIAAnIAAoIAApIAAqIAArIAAuIAAxIAAyIAAzIAA1IAA3IAA7IAARJAAUJAAWJAAZJAAbJAAcJAAeJAAmJAAnJAAqJAAtJAAwJAAzJAA2JAA3JAA4JAA5JAA6JAA8JAA9JAA/JAABKAADKAAFKAAHKAAJKAALKAANKAAPKAARKAATKAAVKAAXKAAZKAAbKAAdKAAeKAAgKAAiKAAkKAAmKAAoKAAqKAAsKAAuKAAwKAAyKAA0KAA2KAA4KAA6KAA8KAA+KAAALAABLAADLAAFLAAHLAAJLAALLAANLAAPLAARLAATLAAVLAAXLAAZLAAbLAAdLAAfLAAhLAAkLAAnLAAqLAAtLAAuLAAvLAAwLAAxLAA0LAA1LAA2LAA3LAA4LAA6LAA8LAA9LAA/LAABMAADMAAEMAAFMAAGMAAIMAAKMAAMMAAOMAASMAATMAAVMAAXMAAZMAAdMAAeMAAgMAAhMAAkMAAlMAAmMAAqMAAtMAAwMAAyMAA0MAA2MAA4MAA7MAA+MAACNAADNAAENAAINAAMNAANNAAPNAAQNAAUNAAVNAAWNAAYNAAZNAAaNAAeNAAfNAAgNAAiNAAkNAAoNAAsNAAtNAAvNAAwNAAyNAA0NAA2NAA5NAA8NAA+NAACOAAFOAAGOAAIOAAKOAALOAAPOAATOAAUOAAYOAAZOAAdOAAhOAAlOAAmOAApOAAtOAAxOAA1OAA2OAA3OAA7OAA8OAA+OAABPAAFPAAGPAAIPAAJPAAMPAAOPAAQPAASPAAUPAAWPAAXPAAYPAAcPAAfPAAiPAAmPAAqPAAuPAAxPAA1PAA5PAA9PAA+PAA/PAADQAAGQAAHQAAJQAANQAAPQAATQAAWQAAZQAAdQAAeQAAgQAAhQAAjQAAlQAAoQAArQAA".toUTF8
def entries : ByteArray := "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".toUTF8
def prodMeta : ByteArray := "AAABAABAAFAACAAIAACAAIAADAABAAEAAEAAFAAEAAFAAFAAFAAFAAGAAEAAHAANAAIAAEAAJAADAAKAABAAKAAEAALAABAALAACAAMAABAANAABAANAABAAOAAEAAPAABAAPAABAAPAACAAPAADAAPAABAAPAABAAPAACAAPAACAAPAACAAPAADAAPAADAAPAACAAPAABAAPAACAAPAACAAPAACAAPAADAAPAAGAAPAAFAAPAADAAPAADAAPAAEAAPAAEAAPAAEAAPAADAAPAADAAPAADAAPAAFAAPAAEAAPAADAAPAADAAPAAFAAPAADAAQAAEAARAACAASAADAASAAEAASAAFAASAADAASAADAASAAEAASAAEAASAAEAASAAFAASAAFAASAAFAASAAEAASAADAASAAEAASAAEAASAAGAASAAGAASAAFAASAAEAASAADAASAAEAASAAFAATAADAATAADAAUAAEAAUAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAABAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAADAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAADAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAVAACAAWAAAAAWAACAAXAAAAAXAACAAYAAAAAYAACAAZAAAAAZAACAAaAAAAAaAACAAbAAAAAbAACAAcAAAAAcAACAAdAAAAAdAACAAeAAAAAeAACAAfAAAAAfAACAAgAAAAAgAACAAhAAAAAhAACAAiAAAAAiAACAAjAAAAAjAACAAkAAAAAkAACAA".toUTF8
def reductions0 : Array (List Value → Option Value) := #[
  fun xs => xs.head?,
  fun xs => do let v1 ← xs[1]?.bind as_v21; let v2 ← xs[2]?.bind as_v22; let v3 ← xs[3]?.bind as_v23; let v4 ← xs[4]?.bind as_v24; return .v0 (CoreProgram.Program v1.reverse v2.reverse v3.reverse v4.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v3 ← xs[3]?.bind as_v25; let v6 ← xs[6]?.bind as_v26; return .v1 (DataDecl.Struct v1 v3.reverse v6.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v3 ← xs[3]?.bind as_v25; let v6 ← xs[6]?.bind as_v27; return .v1 (DataDecl.Enum v1 v3.reverse v6.reverse),
  fun xs => do let v0 ← xs[0]?.bind as_v36; return .v2 (ParamName.Name v0),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v9; return .v3 (FieldTy.Field v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v4 (Variant.Unit v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v3 ← xs[3]?.bind as_v28; return .v4 (Variant.Tuple v1 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v3 ← xs[3]?.bind as_v26; return .v4 (Variant.Record v1 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v9; let v3 ← xs[3]?.bind as_v13; return .v5 (CoreConst.Const v1 v2 v3),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v36; let v4 ← xs[4]?.bind as_v25; let v7 ← xs[7]?.bind as_v29; let v9 ← xs[9]?.bind as_v9; let v10 ← xs[10]?.bind as_v12; let v11 ← xs[11]?.bind as_v12; let v12 ← xs[12]?.bind as_v13; return .v6 (CoreFn.Fn v1 v2 v4.reverse v7.reverse v9 v10 v11 v12),
  fun xs => do let v1 ← xs[1]?.bind as_v11; let v2 ← xs[2]?.bind as_v9; return .v7 (Param.Arg v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v13; return .v8 (CoreTest.Test v1 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v36; return .v9 (CoreTy.Atom v0),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v28; return .v9 (CoreTy.App v1 v2.reverse),
  fun xs => do let v0 ← xs[0]?.bind as_v37; return .v10 (Signed.Positive v0),
  fun xs => do let v1 ← xs[1]?.bind as_v37; return .v10 (Signed.Negative v1),
  fun xs => do let v0 ← xs[0]?.bind as_v37; return .v11 (VarId.Id v0),
  fun _ => some (.v12 (MaybeExpr.Absent )),
  fun xs => do let v0 ← xs[0]?.bind as_v13; return .v12 (MaybeExpr.Present v0),
  fun xs => do let v1 ← xs[1]?.bind as_v9; let v2 ← xs[2]?.bind as_v14; return .v13 (CoreExpr.Typed v1 v2),
  fun _ => some (.v14 (Node.Unconstrained )),
  fun _ => some (.v14 (Node.Unit )),
  fun xs => do let v1 ← xs[1]?.bind as_v10; return .v14 (Node.Num v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v37; return .v14 (Node.Float v1 v2),
  fun _ => some (.v14 (Node.True )),
  fun _ => some (.v14 (Node.False )),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v14 (Node.Text v1),
  fun xs => do let v1 ← xs[1]?.bind as_v11; return .v14 (Node.Var v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v14 (Node.Const v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v13; return .v14 (Node.Coerce v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v13; let v2 ← xs[2]?.bind as_v13; return .v14 (Node.Pair v1 v2)
]
def reductions1 : Array (List Value → Option Value) := #[
  fun xs => do let v1 ← xs[1]?.bind as_v13; return .v14 (Node.Some v1),
  fun _ => some (.v14 (Node.None )),
  fun xs => do let v1 ← xs[1]?.bind as_v13; return .v14 (Node.Ok v1),
  fun xs => do let v1 ← xs[1]?.bind as_v13; return .v14 (Node.Err v1),
  fun xs => do let v1 ← xs[1]?.bind as_v30; return .v14 (Node.List v1.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v13; let v2 ← xs[2]?.bind as_v13; return .v14 (Node.Cons v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v13; let v2 ← xs[2]?.bind as_v13; let v3 ← xs[3]?.bind as_v11; let v4 ← xs[4]?.bind as_v11; let v5 ← xs[5]?.bind as_v13; return .v14 (Node.Fold v1 v2 v3 v4 v5),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v11; let v3 ← xs[3]?.bind as_v11; let v4 ← xs[4]?.bind as_v13; return .v14 (Node.Quant v1 v2 v3 v4),
  fun xs => do let v1 ← xs[1]?.bind as_v20; let v2 ← xs[2]?.bind as_v30; return .v14 (Node.Builtin v1 v2.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v30; return .v14 (Node.Call v1 v2.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v36; let v3 ← xs[3]?.bind as_v30; return .v14 (Node.Ctor v1 v2 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v36; let v3 ← xs[3]?.bind as_v31; return .v14 (Node.Variant v1 v2 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v12; let v3 ← xs[3]?.bind as_v31; return .v14 (Node.Record v1 v2 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v13; return .v14 (Node.Field v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v13; return .v14 (Node.Try v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v13; let v2 ← xs[2]?.bind as_v12; return .v14 (Node.Assert v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v17; let v2 ← xs[2]?.bind as_v9; let v3 ← xs[3]?.bind as_v13; let v4 ← xs[4]?.bind as_v13; return .v14 (Node.Let v1 v2 v3 v4),
  fun xs => do let v1 ← xs[1]?.bind as_v13; let v2 ← xs[2]?.bind as_v13; let v3 ← xs[3]?.bind as_v13; return .v14 (Node.If v1 v2 v3),
  fun xs => do let v1 ← xs[1]?.bind as_v13; let v2 ← xs[2]?.bind as_v32; return .v14 (Node.Match v1 v2.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v13; return .v14 (Node.Unary v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v36; let v3 ← xs[3]?.bind as_v13; let v4 ← xs[4]?.bind as_v13; return .v14 (Node.Binary v1 v2 v3 v4),
  fun xs => do let v1 ← xs[1]?.bind as_v13; let v2 ← xs[2]?.bind as_v17; return .v14 (Node.Is v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v13; return .v15 (FieldExpr.Field v1 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v17; let v1 ← xs[1]?.bind as_v13; return .v16 (Arm.Case v0 v1),
  fun _ => some (.v17 (CorePat.Wild )),
  fun xs => do let v2 ← xs[2]?.bind as_v10; return .v17 (CorePat.Num v2),
  fun xs => do let v2 ← xs[2]?.bind as_v36; let v3 ← xs[3]?.bind as_v37; return .v17 (CorePat.Float v2 v3),
  fun _ => some (.v17 (CorePat.True )),
  fun _ => some (.v17 (CorePat.False )),
  fun xs => do let v2 ← xs[2]?.bind as_v36; return .v17 (CorePat.Text v2),
  fun xs => do let v2 ← xs[2]?.bind as_v11; return .v17 (CorePat.Bind v2),
  fun xs => do let v2 ← xs[2]?.bind as_v11; return .v17 (CorePat.EqVar v2)
]
def reductions2 : Array (List Value → Option Value) := #[
  fun xs => do let v2 ← xs[2]?.bind as_v11; let v3 ← xs[3]?.bind as_v17; return .v17 (CorePat.At v2 v3),
  fun xs => do let v2 ← xs[2]?.bind as_v17; let v3 ← xs[3]?.bind as_v17; return .v17 (CorePat.Or v2 v3),
  fun xs => do let v2 ← xs[2]?.bind as_v17; let v3 ← xs[3]?.bind as_v17; return .v17 (CorePat.Pair v2 v3),
  fun xs => do let v2 ← xs[2]?.bind as_v17; return .v17 (CorePat.Some v2),
  fun _ => some (.v17 (CorePat.None )),
  fun xs => do let v2 ← xs[2]?.bind as_v17; return .v17 (CorePat.Ok v2),
  fun xs => do let v2 ← xs[2]?.bind as_v17; return .v17 (CorePat.Err v2),
  fun xs => do let v2 ← xs[2]?.bind as_v36; let v3 ← xs[3]?.bind as_v36; let v4 ← xs[4]?.bind as_v33; return .v17 (CorePat.Ctor v2 v3 v4.reverse),
  fun xs => do let v2 ← xs[2]?.bind as_v36; let v3 ← xs[3]?.bind as_v36; let v4 ← xs[4]?.bind as_v34; return .v17 (CorePat.Variant v2 v3 v4.reverse),
  fun xs => do let v2 ← xs[2]?.bind as_v36; let v3 ← xs[3]?.bind as_v34; return .v17 (CorePat.Record v2 v3.reverse),
  fun xs => do let v2 ← xs[2]?.bind as_v35; return .v17 (CorePat.Bits v2.reverse),
  fun _ => some (.v17 (CorePat.Nil )),
  fun xs => do let v2 ← xs[2]?.bind as_v17; return .v17 (CorePat.Single v2),
  fun xs => do let v2 ← xs[2]?.bind as_v17; let v3 ← xs[3]?.bind as_v17; return .v17 (CorePat.Cons v2 v3),
  fun xs => do let v1 ← xs[1]?.bind as_v37; let v2 ← xs[2]?.bind as_v37; return .v18 (BitPart.Lit v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v11; let v2 ← xs[2]?.bind as_v37; return .v18 (BitPart.Take v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v17; return .v19 (FieldPat.Field v1 v2),
  fun _ => some (.v19 (FieldPat.Rest )),
  fun _ => some (.v20 (BuiltinOp.MapEmpty )),
  fun _ => some (.v20 (BuiltinOp.MapInsert )),
  fun _ => some (.v20 (BuiltinOp.MapGet )),
  fun _ => some (.v20 (BuiltinOp.MapGetOr )),
  fun _ => some (.v20 (BuiltinOp.MapContains )),
  fun _ => some (.v20 (BuiltinOp.MapRemove )),
  fun _ => some (.v20 (BuiltinOp.MapEntries )),
  fun _ => some (.v20 (BuiltinOp.SetEmpty )),
  fun _ => some (.v20 (BuiltinOp.SetInsert )),
  fun _ => some (.v20 (BuiltinOp.SetContains )),
  fun _ => some (.v20 (BuiltinOp.ListLen )),
  fun _ => some (.v20 (BuiltinOp.ListPush )),
  fun _ => some (.v20 (BuiltinOp.ListGet )),
  fun _ => some (.v20 (BuiltinOp.ListGetOr ))
]
def reductions3 : Array (List Value → Option Value) := #[
  fun _ => some (.v20 (BuiltinOp.ListSet )),
  fun _ => some (.v20 (BuiltinOp.ListTake )),
  fun _ => some (.v20 (BuiltinOp.ListDrop )),
  fun _ => some (.v20 (BuiltinOp.ListReverse )),
  fun _ => some (.v20 (BuiltinOp.ListConcat )),
  fun _ => some (.v20 (BuiltinOp.StrLen )),
  fun _ => some (.v20 (BuiltinOp.StrConcat )),
  fun _ => some (.v20 (BuiltinOp.StrStartsWith )),
  fun _ => some (.v20 (BuiltinOp.StrEndsWith )),
  fun _ => some (.v20 (BuiltinOp.StrStripPrefix )),
  fun _ => some (.v20 (BuiltinOp.StrStripSuffix )),
  fun _ => some (.v20 (BuiltinOp.StrSlice )),
  fun _ => some (.v20 (BuiltinOp.StrByteAt )),
  fun _ => some (.v20 (BuiltinOp.StrUnescapeLit )),
  fun _ => some (.v20 (BuiltinOp.BytesEmpty )),
  fun _ => some (.v20 (BuiltinOp.BytesFromU8 )),
  fun _ => some (.v20 (BuiltinOp.BytesFromList )),
  fun _ => some (.v20 (BuiltinOp.BytesZeros )),
  fun _ => some (.v20 (BuiltinOp.BytesLen )),
  fun _ => some (.v20 (BuiltinOp.BytesGet )),
  fun _ => some (.v20 (BuiltinOp.BytesGetOr )),
  fun _ => some (.v20 (BuiltinOp.BytesSlice )),
  fun _ => some (.v20 (BuiltinOp.BytesConcat )),
  fun _ => some (.v20 (BuiltinOp.BytesToU256Be )),
  fun _ => some (.v20 (BuiltinOp.BytesFromU256Be )),
  fun _ => some (.v20 (BuiltinOp.U256ToHex )),
  fun _ => some (.v20 (BuiltinOp.U256FromHex )),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntWrappingAdd v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntWrappingSub v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntWrappingMul v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntCheckedAdd v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntCheckedSub v1)
]
def reductions4 : Array (List Value → Option Value) := #[
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntCheckedMul v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntCheckedDiv v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntCheckedRem v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntTruncDiv v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntTruncRem v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntSaturatingAdd v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntSaturatingSub v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntSaturatingMul v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntToStr v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v36; return .v20 (BuiltinOp.IntCast v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatFromBits v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatToBits v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatIsNaN v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatIsInfinite v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatNeg v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatAbs v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatAdd v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatSub v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatMul v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatDiv v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatRem v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatSqrt v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatIeeeEq v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatIeeeLt v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatIeeeLe v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatIeeeGt v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.FloatIeeeGe v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; let v2 ← xs[2]?.bind as_v36; return .v20 (BuiltinOp.FloatCast v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntClz v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntCtz v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntPopcnt v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntRotl v1)
]
def reductions5 : Array (List Value → Option Value) := #[
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntRotr v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntLtS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntLeS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntGtS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntGeS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntDivS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntRemS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntCheckedDivS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntCheckedRemS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntShrSMasked v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntShrSSat v1),
  fun xs => do let v1 ← xs[1]?.bind as_v36; return .v20 (BuiltinOp.IntSext v1),
  fun _ => some (.v21 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v21; let v1 ← xs[1]?.bind as_v1; return .v21 (v1 :: v0),
  fun _ => some (.v22 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v22; let v1 ← xs[1]?.bind as_v5; return .v22 (v1 :: v0),
  fun _ => some (.v23 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v23; let v1 ← xs[1]?.bind as_v6; return .v23 (v1 :: v0),
  fun _ => some (.v24 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v24; let v1 ← xs[1]?.bind as_v8; return .v24 (v1 :: v0),
  fun _ => some (.v25 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v25; let v1 ← xs[1]?.bind as_v2; return .v25 (v1 :: v0),
  fun _ => some (.v26 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v26; let v1 ← xs[1]?.bind as_v3; return .v26 (v1 :: v0),
  fun _ => some (.v27 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v27; let v1 ← xs[1]?.bind as_v4; return .v27 (v1 :: v0),
  fun _ => some (.v28 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v28; let v1 ← xs[1]?.bind as_v9; return .v28 (v1 :: v0),
  fun _ => some (.v29 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v29; let v1 ← xs[1]?.bind as_v7; return .v29 (v1 :: v0),
  fun _ => some (.v30 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v30; let v1 ← xs[1]?.bind as_v13; return .v30 (v1 :: v0)
]
def reductions6 : Array (List Value → Option Value) := #[
  fun _ => some (.v31 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v31; let v1 ← xs[1]?.bind as_v15; return .v31 (v1 :: v0),
  fun _ => some (.v32 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v32; let v1 ← xs[1]?.bind as_v16; return .v32 (v1 :: v0),
  fun _ => some (.v33 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v33; let v1 ← xs[1]?.bind as_v17; return .v33 (v1 :: v0),
  fun _ => some (.v34 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v34; let v1 ← xs[1]?.bind as_v19; return .v34 (v1 :: v0),
  fun _ => some (.v35 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v35; let v1 ← xs[1]?.bind as_v18; return .v35 (v1 :: v0)
]
def reductions : Array (List Value → Option Value) := reductions0 ++ reductions1 ++ reductions2 ++ reductions3 ++ reductions4 ++ reductions5 ++ reductions6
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
  runDfa 0 "AAAABAAAOAAAOAAAYAAAZAAAaAAAbAAAcAAAdAAAeAAAfAAAgAAAhAAAiAAAjAAAkAAAlAAAmAAA".toUTF8 "iICBAAAECBAAiICCAAjsFBAAcxFDAAd9HBAAC/NEAAgDOFAAhzOGAAt3OHAAu/OGAAwDPIAAxPPJAA0TPKAAAkABAAL8HBAAC/NLAAgDOMAAhzONAAt3OOAAu/ONAAwDPPAAxPPQAA0TPRAAA+LBAAg+LEAAA+LEAAA+JEAAQ+LGAAA+LGAAA+IGAAA+LBAAg+LLAAA+LLAAA+JLAAQ+LNAAA+LNAAA+INAA".toUTF8 "001000000000000000".toUTF8 tok
def tokPrefix_1 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAABAAAOAAAOAAAYAAAZAAAaAAAbAAAcAAAdAAAeAAAfAAAgAAAhAAAiAAAjAAAkAAAlAAAmAAA".toUTF8 "iICBAAAECBAAiICCAAjsFBAAcxFDAAd9HBAAC/NEAAgDOFAAhzOGAAt3OHAAu/OGAAwDPIAAxPPJAA0TPKAAAkABAAL8HBAAC/NLAAgDOMAAhzONAAt3OOAAu/ONAAwDPPAAxPPQAA0TPRAAA+LBAAg+LEAAA+LEAAA+JEAAQ+LGAAA+LGAAA+IGAAA+LBAAg+LLAAA+LLAAA+JLAAQ+LNAAA+LNAAA+INAA".toUTF8 "001000000000000000".toUTF8 bs pos
def tokDfa_2 (tok : String) : Bool :=
  runDfa 0 "AAAABAAACAAA".toUTF8 "wkDBAAwkDBAA".toUTF8 "01".toUTF8 tok
def tokPrefix_2 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAABAAACAAA".toUTF8 "wkDBAAwkDBAA".toUTF8 "01".toUTF8 bs pos
def tokDfa_3 (tok : String) : Bool :=
  runDfa 0 "AAAADAAAHAAA".toUTF8 "BpFBAAf9FBAAhpHBAAwkDBAABpFBAAf9FBAAhpHBAA".toUTF8 "01".toUTF8 tok
def tokPrefix_3 (bs : ByteArray) (pos : Nat) : Option Nat :=
  dfaPrefix 0 "AAAADAAAHAAA".toUTF8 "BpFBAAf9FBAAhpHBAAwkDBAABpFBAAf9FBAAhpHBAA".toUTF8 "01".toUTF8 bs pos
def symbols := (["..", "(", ")", "-", "[", "]"] : List String).map String.toList
def literals : List (String × Nat) := [("(", 7), (")", 8), ("-", 16), ("..", 59), ("BytesConcat", 96), ("BytesEmpty", 88), ("BytesFromList", 90), ("BytesFromU256Be", 98), ("BytesFromU8", 89), ("BytesGet", 93), ("BytesGetOr", 94), ("BytesLen", 92), ("BytesSlice", 95), ("BytesToU256Be", 97), ("BytesZeros", 91), ("FloatAbs", 121), ("FloatAdd", 122), ("FloatCast", 133), ("FloatDiv", 125), ("FloatFromBits", 116), ("FloatIeeeEq", 128), ("FloatIeeeGe", 132), ("FloatIeeeGt", 131), ("FloatIeeeLe", 130), ("FloatIeeeLt", 129), ("FloatIsInfinite", 119), ("FloatIsNaN", 118), ("FloatMul", 124), ("FloatNeg", 120), ("FloatRem", 126), ("FloatSqrt", 127), ("FloatSub", 123), ("FloatToBits", 117), ("IntCast", 115), ("IntCheckedAdd", 104), ("IntCheckedDiv", 107), ("IntCheckedDivS", 145), ("IntCheckedMul", 106), ("IntCheckedRem", 108), ("IntCheckedRemS", 146), ("IntCheckedSub", 105), ("IntClz", 134), ("IntCtz", 135), ("IntDivS", 143), ("IntGeS", 142), ("IntGtS", 141), ("IntLeS", 140), ("IntLtS", 139), ("IntPopcnt", 136), ("IntRemS", 144), ("IntRotl", 137), ("IntRotr", 138), ("IntSaturatingAdd", 111), ("IntSaturatingMul", 113), ("IntSaturatingSub", 112), ("IntSext", 149), ("IntShrSMasked", 147), ("IntShrSSat", 148), ("IntToStr", 114), ("IntTruncDiv", 109), ("IntTruncRem", 110), ("IntWrappingAdd", 101), ("IntWrappingMul", 103), ("IntWrappingSub", 102), ("ListConcat", 78), ("ListDrop", 76), ("ListGet", 72), ("ListGetOr", 73), ("ListLen", 70), ("ListPush", 71), ("ListReverse", 77), ("ListSet", 74), ("ListTake", 75), ("MapContains", 64), ("MapEmpty", 60), ("MapEntries", 66), ("MapGet", 62), ("MapGetOr", 63), ("MapInsert", 61), ("MapRemove", 65), ("SetContains", 69), ("SetEmpty", 67), ("SetInsert", 68), ("StrByteAt", 86), ("StrConcat", 80), ("StrEndsWith", 82), ("StrLen", 79), ("StrSlice", 85), ("StrStartsWith", 81), ("StrStripPrefix", 83), ("StrStripSuffix", 84), ("StrUnescapeLit", 87), ("U256FromHex", 100), ("U256ToHex", 99), ("[", 4), ("]", 5), ("_", 17), ("assert", 42), ("at", 52), ("binary", 47), ("bind", 50), ("bits", 54), ("builtin", 36), ("call", 37), ("coerce", 26), ("cons", 33), ("const", 12), ("core1", 1), ("ctor", 38), ("enum", 6), ("eqvar", 51), ("err", 31), ("false", 22), ("field", 40), ("float", 20), ("fn", 13), ("fold", 34), ("if", 44), ("is", 48), ("let", 43), ("list", 32), ("lit", 57), ("match", 45), ("nil", 55), ("none", 29), ("num", 19), ("ok", 30), ("or", 53), ("pair", 27), ("quant", 35), ("record", 11), ("single", 56), ("some", 28), ("str", 23), ("struct", 2), ("take", 58), ("test", 14), ("true", 21), ("try", 41), ("tuple", 10), ("unary", 46), ("unconstrained", 18), ("unit", 9), ("var", 25), ("variant", 39), ("wild", 49)]
def litsSorted : List (String × ByteArray × Bool × Nat) := [("IntSaturatingAdd", "IntSaturatingAdd".toUTF8, true, 111), ("IntSaturatingMul", "IntSaturatingMul".toUTF8, true, 113), ("IntSaturatingSub", "IntSaturatingSub".toUTF8, true, 112), ("BytesFromU256Be", "BytesFromU256Be".toUTF8, true, 98), ("FloatIsInfinite", "FloatIsInfinite".toUTF8, true, 119), ("IntCheckedDivS", "IntCheckedDivS".toUTF8, true, 145), ("IntCheckedRemS", "IntCheckedRemS".toUTF8, true, 146), ("IntWrappingAdd", "IntWrappingAdd".toUTF8, true, 101), ("IntWrappingMul", "IntWrappingMul".toUTF8, true, 103), ("IntWrappingSub", "IntWrappingSub".toUTF8, true, 102), ("StrStripPrefix", "StrStripPrefix".toUTF8, true, 83), ("StrStripSuffix", "StrStripSuffix".toUTF8, true, 84), ("StrUnescapeLit", "StrUnescapeLit".toUTF8, true, 87), ("BytesFromList", "BytesFromList".toUTF8, true, 90), ("BytesToU256Be", "BytesToU256Be".toUTF8, true, 97), ("FloatFromBits", "FloatFromBits".toUTF8, true, 116), ("IntCheckedAdd", "IntCheckedAdd".toUTF8, true, 104), ("IntCheckedDiv", "IntCheckedDiv".toUTF8, true, 107), ("IntCheckedMul", "IntCheckedMul".toUTF8, true, 106), ("IntCheckedRem", "IntCheckedRem".toUTF8, true, 108), ("IntCheckedSub", "IntCheckedSub".toUTF8, true, 105), ("IntShrSMasked", "IntShrSMasked".toUTF8, true, 147), ("StrStartsWith", "StrStartsWith".toUTF8, true, 81), ("unconstrained", "unconstrained".toUTF8, true, 18), ("BytesConcat", "BytesConcat".toUTF8, true, 96), ("BytesFromU8", "BytesFromU8".toUTF8, true, 89), ("FloatIeeeEq", "FloatIeeeEq".toUTF8, true, 128), ("FloatIeeeGe", "FloatIeeeGe".toUTF8, true, 132), ("FloatIeeeGt", "FloatIeeeGt".toUTF8, true, 131), ("FloatIeeeLe", "FloatIeeeLe".toUTF8, true, 130), ("FloatIeeeLt", "FloatIeeeLt".toUTF8, true, 129), ("FloatToBits", "FloatToBits".toUTF8, true, 117), ("IntTruncDiv", "IntTruncDiv".toUTF8, true, 109), ("IntTruncRem", "IntTruncRem".toUTF8, true, 110), ("ListReverse", "ListReverse".toUTF8, true, 77), ("MapContains", "MapContains".toUTF8, true, 64), ("SetContains", "SetContains".toUTF8, true, 69), ("StrEndsWith", "StrEndsWith".toUTF8, true, 82), ("U256FromHex", "U256FromHex".toUTF8, true, 100), ("BytesEmpty", "BytesEmpty".toUTF8, true, 88), ("BytesGetOr", "BytesGetOr".toUTF8, true, 94), ("BytesSlice", "BytesSlice".toUTF8, true, 95), ("BytesZeros", "BytesZeros".toUTF8, true, 91), ("FloatIsNaN", "FloatIsNaN".toUTF8, true, 118), ("IntShrSSat", "IntShrSSat".toUTF8, true, 148), ("ListConcat", "ListConcat".toUTF8, true, 78), ("MapEntries", "MapEntries".toUTF8, true, 66), ("FloatCast", "FloatCast".toUTF8, true, 133), ("FloatSqrt", "FloatSqrt".toUTF8, true, 127), ("IntPopcnt", "IntPopcnt".toUTF8, true, 136), ("ListGetOr", "ListGetOr".toUTF8, true, 73), ("MapInsert", "MapInsert".toUTF8, true, 61), ("MapRemove", "MapRemove".toUTF8, true, 65), ("SetInsert", "SetInsert".toUTF8, true, 68), ("StrByteAt", "StrByteAt".toUTF8, true, 86), ("StrConcat", "StrConcat".toUTF8, true, 80), ("U256ToHex", "U256ToHex".toUTF8, true, 99), ("BytesGet", "BytesGet".toUTF8, true, 93), ("BytesLen", "BytesLen".toUTF8, true, 92), ("FloatAbs", "FloatAbs".toUTF8, true, 121), ("FloatAdd", "FloatAdd".toUTF8, true, 122), ("FloatDiv", "FloatDiv".toUTF8, true, 125), ("FloatMul", "FloatMul".toUTF8, true, 124), ("FloatNeg", "FloatNeg".toUTF8, true, 120), ("FloatRem", "FloatRem".toUTF8, true, 126), ("FloatSub", "FloatSub".toUTF8, true, 123), ("IntToStr", "IntToStr".toUTF8, true, 114), ("ListDrop", "ListDrop".toUTF8, true, 76), ("ListPush", "ListPush".toUTF8, true, 71), ("ListTake", "ListTake".toUTF8, true, 75), ("MapEmpty", "MapEmpty".toUTF8, true, 60), ("MapGetOr", "MapGetOr".toUTF8, true, 63), ("SetEmpty", "SetEmpty".toUTF8, true, 67), ("StrSlice", "StrSlice".toUTF8, true, 85), ("IntCast", "IntCast".toUTF8, true, 115), ("IntDivS", "IntDivS".toUTF8, true, 143), ("IntRemS", "IntRemS".toUTF8, true, 144), ("IntRotl", "IntRotl".toUTF8, true, 137), ("IntRotr", "IntRotr".toUTF8, true, 138), ("IntSext", "IntSext".toUTF8, true, 149), ("ListGet", "ListGet".toUTF8, true, 72), ("ListLen", "ListLen".toUTF8, true, 70), ("ListSet", "ListSet".toUTF8, true, 74), ("builtin", "builtin".toUTF8, true, 36), ("variant", "variant".toUTF8, true, 39), ("IntClz", "IntClz".toUTF8, true, 134), ("IntCtz", "IntCtz".toUTF8, true, 135), ("IntGeS", "IntGeS".toUTF8, true, 142), ("IntGtS", "IntGtS".toUTF8, true, 141), ("IntLeS", "IntLeS".toUTF8, true, 140), ("IntLtS", "IntLtS".toUTF8, true, 139), ("MapGet", "MapGet".toUTF8, true, 62), ("StrLen", "StrLen".toUTF8, true, 79), ("assert", "assert".toUTF8, true, 42), ("binary", "binary".toUTF8, true, 47), ("coerce", "coerce".toUTF8, true, 26), ("record", "record".toUTF8, true, 11), ("single", "single".toUTF8, true, 56), ("struct", "struct".toUTF8, true, 2), ("const", "const".toUTF8, true, 12), ("core1", "core1".toUTF8, true, 1), ("eqvar", "eqvar".toUTF8, true, 51), ("false", "false".toUTF8, true, 22), ("field", "field".toUTF8, true, 40), ("float", "float".toUTF8, true, 20), ("match", "match".toUTF8, true, 45), ("quant", "quant".toUTF8, true, 35), ("tuple", "tuple".toUTF8, true, 10), ("unary", "unary".toUTF8, true, 46), ("bind", "bind".toUTF8, true, 50), ("bits", "bits".toUTF8, true, 54), ("call", "call".toUTF8, true, 37), ("cons", "cons".toUTF8, true, 33), ("ctor", "ctor".toUTF8, true, 38), ("enum", "enum".toUTF8, true, 6), ("fold", "fold".toUTF8, true, 34), ("list", "list".toUTF8, true, 32), ("none", "none".toUTF8, true, 29), ("pair", "pair".toUTF8, true, 27), ("some", "some".toUTF8, true, 28), ("take", "take".toUTF8, true, 58), ("test", "test".toUTF8, true, 14), ("true", "true".toUTF8, true, 21), ("unit", "unit".toUTF8, true, 9), ("wild", "wild".toUTF8, true, 49), ("err", "err".toUTF8, true, 31), ("let", "let".toUTF8, true, 43), ("lit", "lit".toUTF8, true, 57), ("nil", "nil".toUTF8, true, 55), ("num", "num".toUTF8, true, 19), ("str", "str".toUTF8, true, 23), ("try", "try".toUTF8, true, 41), ("var", "var".toUTF8, true, 25), ("..", "..".toUTF8, false, 59), ("at", "at".toUTF8, true, 52), ("fn", "fn".toUTF8, true, 13), ("if", "if".toUTF8, true, 44), ("is", "is".toUTF8, true, 48), ("ok", "ok".toUTF8, true, 30), ("or", "or".toUTF8, true, 53), ("(", "(".toUTF8, false, 7), (")", ")".toUTF8, false, 8), ("-", "-".toUTF8, false, 16), ("[", "[".toUTF8, false, 4), ("]", "]".toUTF8, false, 5), ("_", "_".toUTF8, true, 17)]
def skipDfas : List (ByteArray → Nat → Option Nat) := [tokPrefix_0]
def hasBlockSlashStar : Bool := false
def tokens : List (Nat × (String → Option Value)) := [(24, fun t => if tokDfa_1 t then some (.v36 t) else none), (15, fun t => if tokDfa_2 t then (kayoParseIntTok t).map (fun n => .v37 n) else none), (3, fun t => if tokDfa_3 t then some (.v36 t) else none)]
def scanTokens : List (Nat × (ByteArray → Nat → Option Nat) × (String → Option Value)) := [(24, tokPrefix_1, fun t => some (.v36 t)), (15, tokPrefix_2, fun t => (kayoParseIntTok t).map (fun n => .v37 n)), (3, tokPrefix_3, fun t => some (.v36 t))]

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
def parseChecked (ts : List String) : KayoParseStatus CoreProgram :=
  (parseLoop ((tokenFuelUnits ts + 2) * 1034) [0] [] ts).andThen as_v0
def parse (ts : List String) : Option CoreProgram := (parseChecked ts).toOption
def parseStrChecked (src : String) : KayoParseStatus CoreProgram :=
  let bs := src.toUTF8
  match skipTrivia bs 0 with
  | none => .rejected
  | some p0 => (parseStrLoop ((bs.size + 2) * 1034) [0] [] bs p0).andThen as_v0
def parseStr (src : String) : Option CoreProgram := (parseStrChecked src).toOption
end CoreDumpLR
def __kayo_fn_CoreDump_lex (src : String) : List String := CoreDumpLR.lex true true CoreDumpLR.symbols src
def __kayo_fn_CoreDump_parse (ts : List String) : Option CoreProgram := CoreDumpLR.parse ts
def __kayo_fn_CoreDump_parse_str (src : String) : Option CoreProgram :=
  CoreDumpLR.parseStr src
def __kayo_fn_CoreDump_parse_checked (ts : List String) : Outcome (Option CoreProgram) :=
  (CoreDumpLR.parseChecked ts).toOutcome
def __kayo_fn_CoreDump_parse_str_checked (src : String) : Outcome (Option CoreProgram) :=
  (CoreDumpLR.parseStrChecked src).toOutcome
def __kayo_fn_CoreDump_highlight (toks : List String) : List (String × String) :=
  toks.map (fun t =>
    let cls : String :=
      if (["BytesConcat", "BytesEmpty", "BytesFromList", "BytesFromU256Be", "BytesFromU8", "BytesGet", "BytesGetOr", "BytesLen", "BytesSlice", "BytesToU256Be", "BytesZeros", "FloatAbs", "FloatAdd", "FloatCast", "FloatDiv", "FloatFromBits", "FloatIeeeEq", "FloatIeeeGe", "FloatIeeeGt", "FloatIeeeLe", "FloatIeeeLt", "FloatIsInfinite", "FloatIsNaN", "FloatMul", "FloatNeg", "FloatRem", "FloatSqrt", "FloatSub", "FloatToBits", "IntCast", "IntCheckedAdd", "IntCheckedDiv", "IntCheckedDivS", "IntCheckedMul", "IntCheckedRem", "IntCheckedRemS", "IntCheckedSub", "IntClz", "IntCtz", "IntDivS", "IntGeS", "IntGtS", "IntLeS", "IntLtS", "IntPopcnt", "IntRemS", "IntRotl", "IntRotr", "IntSaturatingAdd", "IntSaturatingMul", "IntSaturatingSub", "IntSext", "IntShrSMasked", "IntShrSSat", "IntToStr", "IntTruncDiv", "IntTruncRem", "IntWrappingAdd", "IntWrappingMul", "IntWrappingSub", "ListConcat", "ListDrop", "ListGet", "ListGetOr", "ListLen", "ListPush", "ListReverse", "ListSet", "ListTake", "MapContains", "MapEmpty", "MapEntries", "MapGet", "MapGetOr", "MapInsert", "MapRemove", "SetContains", "SetEmpty", "SetInsert", "StrByteAt", "StrConcat", "StrEndsWith", "StrLen", "StrSlice", "StrStartsWith", "StrStripPrefix", "StrStripSuffix", "StrUnescapeLit", "U256FromHex", "U256ToHex", "_", "assert", "at", "binary", "bind", "bits", "builtin", "call", "coerce", "cons", "const", "core1", "ctor", "enum", "eqvar", "err", "false", "field", "float", "fn", "fold", "if", "is", "let", "list", "lit", "match", "nil", "none", "num", "ok", "or", "pair", "quant", "record", "single", "some", "str", "struct", "take", "test", "true", "try", "tuple", "unary", "unconstrained", "unit", "var", "variant", "wild"] : List String).contains t then "keyword"
      else if (["-", ".."] : List String).contains t then "operator"
      else if (["(", ")", "[", "]"] : List String).contains t then "punctuation"
      else if CoreDumpLR.tokDfa_1 t then "ident"
      else if CoreDumpLR.tokDfa_2 t then "number"
      else if CoreDumpLR.tokDfa_3 t then "ident"
      else "unknown"
    (t, cls))


end KayoSpec.IrSpec
