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
  | v10 : NatTerm → Value
  | v11 : Signed → Value
  | v12 : VarId → Value
  | v13 : MaybeExpr → Value
  | v14 : CoreExpr → Value
  | v15 : Node → Value
  | v16 : FieldExpr → Value
  | v17 : Arm → Value
  | v18 : CorePat → Value
  | v19 : BitPart → Value
  | v20 : FieldPat → Value
  | v21 : BuiltinOp → Value
  | v22 : (List DataDecl) → Value
  | v23 : (List CoreConst) → Value
  | v24 : (List CoreFn) → Value
  | v25 : (List CoreTest) → Value
  | v26 : (List ParamName) → Value
  | v27 : (List FieldTy) → Value
  | v28 : (List Variant) → Value
  | v29 : (List CoreTy) → Value
  | v30 : (List Param) → Value
  | v31 : (List NatTerm) → Value
  | v32 : (List CoreExpr) → Value
  | v33 : (List FieldExpr) → Value
  | v34 : (List Arm) → Value
  | v35 : (List CorePat) → Value
  | v36 : (List FieldPat) → Value
  | v37 : (List BitPart) → Value
  | v38 : String → Value
  | v39 : Int → Value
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
def as_v10 : Value → Option NatTerm | .v10 x => some x | _ => none
def as_v11 : Value → Option Signed | .v11 x => some x | _ => none
def as_v12 : Value → Option VarId | .v12 x => some x | _ => none
def as_v13 : Value → Option MaybeExpr | .v13 x => some x | _ => none
def as_v14 : Value → Option CoreExpr | .v14 x => some x | _ => none
def as_v15 : Value → Option Node | .v15 x => some x | _ => none
def as_v16 : Value → Option FieldExpr | .v16 x => some x | _ => none
def as_v17 : Value → Option Arm | .v17 x => some x | _ => none
def as_v18 : Value → Option CorePat | .v18 x => some x | _ => none
def as_v19 : Value → Option BitPart | .v19 x => some x | _ => none
def as_v20 : Value → Option FieldPat | .v20 x => some x | _ => none
def as_v21 : Value → Option BuiltinOp | .v21 x => some x | _ => none
def as_v22 : Value → Option (List DataDecl) | .v22 x => some x | _ => none
def as_v23 : Value → Option (List CoreConst) | .v23 x => some x | _ => none
def as_v24 : Value → Option (List CoreFn) | .v24 x => some x | _ => none
def as_v25 : Value → Option (List CoreTest) | .v25 x => some x | _ => none
def as_v26 : Value → Option (List ParamName) | .v26 x => some x | _ => none
def as_v27 : Value → Option (List FieldTy) | .v27 x => some x | _ => none
def as_v28 : Value → Option (List Variant) | .v28 x => some x | _ => none
def as_v29 : Value → Option (List CoreTy) | .v29 x => some x | _ => none
def as_v30 : Value → Option (List Param) | .v30 x => some x | _ => none
def as_v31 : Value → Option (List NatTerm) | .v31 x => some x | _ => none
def as_v32 : Value → Option (List CoreExpr) | .v32 x => some x | _ => none
def as_v33 : Value → Option (List FieldExpr) | .v33 x => some x | _ => none
def as_v34 : Value → Option (List Arm) | .v34 x => some x | _ => none
def as_v35 : Value → Option (List CorePat) | .v35 x => some x | _ => none
def as_v36 : Value → Option (List FieldPat) | .v36 x => some x | _ => none
def as_v37 : Value → Option (List BitPart) | .v37 x => some x | _ => none
def as_v38 : Value → Option String | .v38 x => some x | _ => none
def as_v39 : Value → Option Int | .v39 x => some x | _ => none
def termCount : Nat := 152
def rowOffsets : ByteArray := "AAAACAAAJAAAKAAASAAATAAAUAAAaAAAgAAAhAAAiAAAjAAAnAAAsAAAwAAA0AAA4AAA5AAA8AAA/AAADBAAHBAAuBAAvBAAwBAAyBAAzBAA0BAA2BAA5BAA6BAA7BAA+BAA/BAAECAAHCAALCAAPCAAQCAASCAAVCAAWCAAZCAAeCAAgCAAhCAAkCAAGDAAKDAAMDAAPDAARDAAUDAA7DAAAEAACEAAFEAAGEAAHEAAIEAAJEAAMEAANEAAOEAAPEAAQEAASEAATEAAVEAAXEAAYEAAaEAAcEAAfEAAhEAAjEAAkEAA/FAAAGAABGAACGAADGAAEGAAGGAAIGAAKGAAMGAANGAAOGAAQGAARGAAVGAAbGAAcGAAfGAAiGAAjGAApGAAqGAAsGAAtGAAUHAAWHAAXHAAbHAAcHAAdHAAeHAAjHAAkHAAmHAAoHAApHAAqHAArHAAuHAAwHAAyHAA0HAA2HAA4HAA6HAA8HAA+HAAAIAACIAAEIAAGIAAIIAAKIAAMIAAOIAAQIAASIAAUIAAWIAAYIAAaIAAcIAAeIAAgIAAiIAAkIAAmIAAoIAAqIAAsIAAuIAAwIAAyIAA0IAA2IAA4IAA6IAA8IAA+IAAAJAACJAAEJAAGJAAHJAAIJAAJJAAKJAALJAAMJAANJAAOJAAPJAAQJAARJAASJAATJAAUJAAVJAAWJAAXJAAYJAAZJAAaJAAbJAAcJAAdJAAeJAAfJAAgJAAhJAAiJAAjJAAkJAAlJAAmJAAnJAAoJAApJAAqJAArJAAsJAAtJAAuJAAvJAAwJAAxJAAyJAAzJAA0JAA1JAA2JAA3JAA6JAA+JAA/JAAAKAACKAAEKAAIKAAeKAAiKAAkKAAnKAApKAAqKAAsKAA0KAA1KAA5KAA6KAA9KAAALAADLAAGLAAJLAAKLAALLAAMLAAOLAAPLAARLAATLAAVLAAXLAAZLAAbLAAdLAAfLAAhLAAjLAAlLAAnLAApLAArLAAtLAAvLAAwLAAyLAA0LAA2LAA4LAA6LAA8LAA+LAAAMAACMAAEMAAGMAAIMAAKMAAMMAAOMAAQMAASMAATMAAVMAAXMAAZMAAbMAAdMAAfMAAhMAAjMAAlMAAnMAApMAArMAAtMAAvMAAxMAAzMAA2MAA6MAA9MAAANAADNAAENAAFNAAGNAAHNAAKNAALNAAMNAANNAAONAAQNAASNAATNAAVNAAXNAAZNAAaNAAbNAAcNAAeNAAgNAAiNAAkNAAoNAApNAArNAAtNAAvNAAzNAA0NAA2NAA3NAA6NAA7NAA+NAA/NAAEOAAHOAAIOAALOAANOAAPOAAROAATOAAYOAAbOAAeOAAiOAAjOAAkOAAoOAAsOAAtOAAvOAAwOAA0OAA1OAA2OAA4OAA5OAA6OAA+OAA/OAAAPAACPAAEPAAIPAAMPAANPAAPPAAQPAASPAAUPAAWPAAZPAAcPAAePAAjPAAmPAAoPAApPAArPAAtPAAuPAAzPAA3PAA7PAA8PAAAQAABQAAFQAAJQAANQAAOQAARQAAVQAAZQAAdQAAeQAAfQAAjQAAkQAAmQAApQAAtQAAuQAAwQAAxQAA1QAA3QAA5QAA7QAA9QAA/QAAARAADRAAERAAIRAALRAAORAASRAAWRAAaRAAdRAAhRAAlRAApRAAqRAArRAAvRAAzRAA0RAA3RAA5RAA9RAA/RAADSAAGSAAJSAANSAAOSAAQSAARSAATSAAVSAAYSAAbSAA".toUTF8
def entries : ByteArray := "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".toUTF8
def prodMeta : ByteArray := "AAABAABAAFAACAAIAACAAIAADAABAADAAEAADAAGAAEAAEAAFAAEAAFAAFAAFAAFAAGAAEAAHAANAAIAAEAAJAADAAKAABAAKAAEAAKAAFAALAAEAAMAABAAMAACAANAABAAOAABAAOAABAAPAAEAAQAABAAQAABAAQAACAAQAADAAQAABAAQAABAAQAACAAQAACAAQAACAAQAADAAQAADAAQAACAAQAABAAQAACAAQAACAAQAACAAQAADAAQAAGAAQAAFAAQAADAAQAADAAQAAHAAQAAEAAQAAEAAQAAEAAQAADAAQAADAAQAADAAQAAFAAQAAEAAQAADAAQAADAAQAAFAAQAADAARAAEAASAACAATAADAATAAEAATAAFAATAADAATAADAATAAEAATAAEAATAAEAATAAFAATAAFAATAAFAATAAEAATAADAATAAEAATAAEAATAAGAATAAGAATAAFAATAAEAATAADAATAAEAATAAFAAUAADAAUAADAAVAAEAAVAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAADAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAADAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAXAAAAAXAACAAYAAAAAYAACAAZAAAAAZAACAAaAAAAAaAACAAbAAAAAbAACAAcAAAAAcAACAAdAAAAAdAACAAeAAAAAeAACAAfAAAAAfAACAAgAAAAAgAACAAhAAAAAhAACAAiAAAAAiAACAAjAAAAAjAACAAkAAAAAkAACAAlAAAAAlAACAAmAAAAAmAACAA".toUTF8
def reductions0 : Array (List Value → Option Value) := #[
  fun xs => xs.head?,
  fun xs => do let v1 ← xs[1]?.bind as_v22; let v2 ← xs[2]?.bind as_v23; let v3 ← xs[3]?.bind as_v24; let v4 ← xs[4]?.bind as_v25; return .v0 (CoreProgram.Program v1.reverse v2.reverse v3.reverse v4.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v3 ← xs[3]?.bind as_v26; let v6 ← xs[6]?.bind as_v27; return .v1 (DataDecl.Struct v1 v3.reverse v6.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v3 ← xs[3]?.bind as_v26; let v6 ← xs[6]?.bind as_v28; return .v1 (DataDecl.Enum v1 v3.reverse v6.reverse),
  fun xs => do let v0 ← xs[0]?.bind as_v38; return .v2 (ParamName.Name v0),
  fun xs => do let v2 ← xs[2]?.bind as_v38; return .v2 (ParamName.ConstNat v2),
  fun xs => do let v2 ← xs[2]?.bind as_v38; let v4 ← xs[4]?.bind as_v39; return .v2 (ParamName.ConstNatMin v2 v4),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v9; return .v3 (FieldTy.Field v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v4 (Variant.Unit v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v3 ← xs[3]?.bind as_v29; return .v4 (Variant.Tuple v1 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v3 ← xs[3]?.bind as_v27; return .v4 (Variant.Record v1 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v9; let v3 ← xs[3]?.bind as_v14; return .v5 (CoreConst.Const v1 v2 v3),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v38; let v4 ← xs[4]?.bind as_v26; let v7 ← xs[7]?.bind as_v30; let v9 ← xs[9]?.bind as_v9; let v10 ← xs[10]?.bind as_v13; let v11 ← xs[11]?.bind as_v13; let v12 ← xs[12]?.bind as_v14; return .v6 (CoreFn.Fn v1 v2 v4.reverse v7.reverse v9 v10 v11 v12),
  fun xs => do let v1 ← xs[1]?.bind as_v12; let v2 ← xs[2]?.bind as_v9; return .v7 (Param.Arg v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v14; return .v8 (CoreTest.Test v1 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v38; return .v9 (CoreTy.Atom v0),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v29; return .v9 (CoreTy.App v1 v2.reverse),
  fun xs => do let v2 ← xs[2]?.bind as_v11; let v3 ← xs[3]?.bind as_v31; return .v9 (CoreTy.Nat v2 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v11; return .v10 (NatTerm.Term v1 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v39; return .v11 (Signed.Positive v0),
  fun xs => do let v1 ← xs[1]?.bind as_v39; return .v11 (Signed.Negative v1),
  fun xs => do let v0 ← xs[0]?.bind as_v39; return .v12 (VarId.Id v0),
  fun _ => some (.v13 (MaybeExpr.Absent )),
  fun xs => do let v0 ← xs[0]?.bind as_v14; return .v13 (MaybeExpr.Present v0),
  fun xs => do let v1 ← xs[1]?.bind as_v9; let v2 ← xs[2]?.bind as_v15; return .v14 (CoreExpr.Typed v1 v2),
  fun _ => some (.v15 (Node.Unconstrained )),
  fun _ => some (.v15 (Node.Unit )),
  fun xs => do let v1 ← xs[1]?.bind as_v11; return .v15 (Node.Num v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v39; return .v15 (Node.Float v1 v2),
  fun _ => some (.v15 (Node.True )),
  fun _ => some (.v15 (Node.False )),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v15 (Node.Text v1)
]
def reductions1 : Array (List Value → Option Value) := #[
  fun xs => do let v1 ← xs[1]?.bind as_v12; return .v15 (Node.Var v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v15 (Node.Const v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v14; return .v15 (Node.Coerce v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v14; let v2 ← xs[2]?.bind as_v14; return .v15 (Node.Pair v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v14; return .v15 (Node.Some v1),
  fun _ => some (.v15 (Node.None )),
  fun xs => do let v1 ← xs[1]?.bind as_v14; return .v15 (Node.Ok v1),
  fun xs => do let v1 ← xs[1]?.bind as_v14; return .v15 (Node.Err v1),
  fun xs => do let v1 ← xs[1]?.bind as_v32; return .v15 (Node.List v1.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v14; let v2 ← xs[2]?.bind as_v14; return .v15 (Node.Cons v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v14; let v2 ← xs[2]?.bind as_v14; let v3 ← xs[3]?.bind as_v12; let v4 ← xs[4]?.bind as_v12; let v5 ← xs[5]?.bind as_v14; return .v15 (Node.Fold v1 v2 v3 v4 v5),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v12; let v3 ← xs[3]?.bind as_v12; let v4 ← xs[4]?.bind as_v14; return .v15 (Node.Quant v1 v2 v3 v4),
  fun xs => do let v1 ← xs[1]?.bind as_v21; let v2 ← xs[2]?.bind as_v32; return .v15 (Node.Builtin v1 v2.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v32; return .v15 (Node.Call v1 v2.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v3 ← xs[3]?.bind as_v9; let v4 ← xs[4]?.bind as_v29; let v6 ← xs[6]?.bind as_v32; return .v15 (Node.CallInst v1 v3 v4.reverse v6.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v38; let v3 ← xs[3]?.bind as_v32; return .v15 (Node.Ctor v1 v2 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v38; let v3 ← xs[3]?.bind as_v33; return .v15 (Node.Variant v1 v2 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v13; let v3 ← xs[3]?.bind as_v33; return .v15 (Node.Record v1 v2 v3.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v14; return .v15 (Node.Field v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v14; return .v15 (Node.Try v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v14; let v2 ← xs[2]?.bind as_v13; return .v15 (Node.Assert v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v18; let v2 ← xs[2]?.bind as_v9; let v3 ← xs[3]?.bind as_v14; let v4 ← xs[4]?.bind as_v14; return .v15 (Node.Let v1 v2 v3 v4),
  fun xs => do let v1 ← xs[1]?.bind as_v14; let v2 ← xs[2]?.bind as_v14; let v3 ← xs[3]?.bind as_v14; return .v15 (Node.If v1 v2 v3),
  fun xs => do let v1 ← xs[1]?.bind as_v14; let v2 ← xs[2]?.bind as_v34; return .v15 (Node.Match v1 v2.reverse),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v14; return .v15 (Node.Unary v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v38; let v3 ← xs[3]?.bind as_v14; let v4 ← xs[4]?.bind as_v14; return .v15 (Node.Binary v1 v2 v3 v4),
  fun xs => do let v1 ← xs[1]?.bind as_v14; let v2 ← xs[2]?.bind as_v18; return .v15 (Node.Is v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v14; return .v16 (FieldExpr.Field v1 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v18; let v1 ← xs[1]?.bind as_v14; return .v17 (Arm.Case v0 v1),
  fun _ => some (.v18 (CorePat.Wild )),
  fun xs => do let v2 ← xs[2]?.bind as_v11; return .v18 (CorePat.Num v2),
  fun xs => do let v2 ← xs[2]?.bind as_v38; let v3 ← xs[3]?.bind as_v39; return .v18 (CorePat.Float v2 v3)
]
def reductions2 : Array (List Value → Option Value) := #[
  fun _ => some (.v18 (CorePat.True )),
  fun _ => some (.v18 (CorePat.False )),
  fun xs => do let v2 ← xs[2]?.bind as_v38; return .v18 (CorePat.Text v2),
  fun xs => do let v2 ← xs[2]?.bind as_v12; return .v18 (CorePat.Bind v2),
  fun xs => do let v2 ← xs[2]?.bind as_v12; return .v18 (CorePat.EqVar v2),
  fun xs => do let v2 ← xs[2]?.bind as_v12; let v3 ← xs[3]?.bind as_v18; return .v18 (CorePat.At v2 v3),
  fun xs => do let v2 ← xs[2]?.bind as_v18; let v3 ← xs[3]?.bind as_v18; return .v18 (CorePat.Or v2 v3),
  fun xs => do let v2 ← xs[2]?.bind as_v18; let v3 ← xs[3]?.bind as_v18; return .v18 (CorePat.Pair v2 v3),
  fun xs => do let v2 ← xs[2]?.bind as_v18; return .v18 (CorePat.Some v2),
  fun _ => some (.v18 (CorePat.None )),
  fun xs => do let v2 ← xs[2]?.bind as_v18; return .v18 (CorePat.Ok v2),
  fun xs => do let v2 ← xs[2]?.bind as_v18; return .v18 (CorePat.Err v2),
  fun xs => do let v2 ← xs[2]?.bind as_v38; let v3 ← xs[3]?.bind as_v38; let v4 ← xs[4]?.bind as_v35; return .v18 (CorePat.Ctor v2 v3 v4.reverse),
  fun xs => do let v2 ← xs[2]?.bind as_v38; let v3 ← xs[3]?.bind as_v38; let v4 ← xs[4]?.bind as_v36; return .v18 (CorePat.Variant v2 v3 v4.reverse),
  fun xs => do let v2 ← xs[2]?.bind as_v38; let v3 ← xs[3]?.bind as_v36; return .v18 (CorePat.Record v2 v3.reverse),
  fun xs => do let v2 ← xs[2]?.bind as_v37; return .v18 (CorePat.Bits v2.reverse),
  fun _ => some (.v18 (CorePat.Nil )),
  fun xs => do let v2 ← xs[2]?.bind as_v18; return .v18 (CorePat.Single v2),
  fun xs => do let v2 ← xs[2]?.bind as_v18; let v3 ← xs[3]?.bind as_v18; return .v18 (CorePat.Cons v2 v3),
  fun xs => do let v1 ← xs[1]?.bind as_v39; let v2 ← xs[2]?.bind as_v39; return .v19 (BitPart.Lit v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v12; let v2 ← xs[2]?.bind as_v39; return .v19 (BitPart.Take v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v18; return .v20 (FieldPat.Field v1 v2),
  fun _ => some (.v20 (FieldPat.Rest )),
  fun _ => some (.v21 (BuiltinOp.MapEmpty )),
  fun _ => some (.v21 (BuiltinOp.MapInsert )),
  fun _ => some (.v21 (BuiltinOp.MapGet )),
  fun _ => some (.v21 (BuiltinOp.MapGetOr )),
  fun _ => some (.v21 (BuiltinOp.MapContains )),
  fun _ => some (.v21 (BuiltinOp.MapRemove )),
  fun _ => some (.v21 (BuiltinOp.MapEntries )),
  fun _ => some (.v21 (BuiltinOp.SetEmpty )),
  fun _ => some (.v21 (BuiltinOp.SetInsert ))
]
def reductions3 : Array (List Value → Option Value) := #[
  fun _ => some (.v21 (BuiltinOp.SetContains )),
  fun _ => some (.v21 (BuiltinOp.ListLen )),
  fun _ => some (.v21 (BuiltinOp.ListPush )),
  fun _ => some (.v21 (BuiltinOp.ListGet )),
  fun _ => some (.v21 (BuiltinOp.ListGetOr )),
  fun _ => some (.v21 (BuiltinOp.ListSet )),
  fun _ => some (.v21 (BuiltinOp.ListTake )),
  fun _ => some (.v21 (BuiltinOp.ListDrop )),
  fun _ => some (.v21 (BuiltinOp.ListReverse )),
  fun _ => some (.v21 (BuiltinOp.ListConcat )),
  fun _ => some (.v21 (BuiltinOp.StrLen )),
  fun _ => some (.v21 (BuiltinOp.StrConcat )),
  fun _ => some (.v21 (BuiltinOp.StrStartsWith )),
  fun _ => some (.v21 (BuiltinOp.StrEndsWith )),
  fun _ => some (.v21 (BuiltinOp.StrStripPrefix )),
  fun _ => some (.v21 (BuiltinOp.StrStripSuffix )),
  fun _ => some (.v21 (BuiltinOp.StrSlice )),
  fun _ => some (.v21 (BuiltinOp.StrByteAt )),
  fun _ => some (.v21 (BuiltinOp.StrUnescapeLit )),
  fun _ => some (.v21 (BuiltinOp.BytesEmpty )),
  fun _ => some (.v21 (BuiltinOp.BytesFromU8 )),
  fun _ => some (.v21 (BuiltinOp.BytesFromList )),
  fun _ => some (.v21 (BuiltinOp.BytesZeros )),
  fun _ => some (.v21 (BuiltinOp.BytesLen )),
  fun _ => some (.v21 (BuiltinOp.BytesGet )),
  fun _ => some (.v21 (BuiltinOp.BytesGetOr )),
  fun _ => some (.v21 (BuiltinOp.BytesSlice )),
  fun _ => some (.v21 (BuiltinOp.BytesConcat )),
  fun _ => some (.v21 (BuiltinOp.BytesToU256Be )),
  fun _ => some (.v21 (BuiltinOp.BytesFromU256Be )),
  fun _ => some (.v21 (BuiltinOp.U256ToHex )),
  fun _ => some (.v21 (BuiltinOp.U256FromHex ))
]
def reductions4 : Array (List Value → Option Value) := #[
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntWrappingAdd v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntWrappingSub v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntWrappingMul v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntCheckedAdd v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntCheckedSub v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntCheckedMul v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntCheckedDiv v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntCheckedRem v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntTruncDiv v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntTruncRem v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntSaturatingAdd v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntSaturatingSub v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntSaturatingMul v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntToStr v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v38; return .v21 (BuiltinOp.IntCast v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatFromBits v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatToBits v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatIsNaN v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatIsInfinite v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatNeg v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatAbs v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatAdd v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatSub v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatMul v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatDiv v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatRem v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatSqrt v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatIeeeEq v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatIeeeLt v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatIeeeLe v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatIeeeGt v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatIeeeGe v1)
]
def reductions5 : Array (List Value → Option Value) := #[
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v38; return .v21 (BuiltinOp.FloatCast v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntClz v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntCtz v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntPopcnt v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntRotl v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntRotr v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntLtS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntLeS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntGtS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntGeS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntDivS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntRemS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntCheckedDivS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntCheckedRemS v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntShrSMasked v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntShrSSat v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.IntSext v1),
  fun _ => some (.v22 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v22; let v1 ← xs[1]?.bind as_v1; return .v22 (v1 :: v0),
  fun _ => some (.v23 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v23; let v1 ← xs[1]?.bind as_v5; return .v23 (v1 :: v0),
  fun _ => some (.v24 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v24; let v1 ← xs[1]?.bind as_v6; return .v24 (v1 :: v0),
  fun _ => some (.v25 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v25; let v1 ← xs[1]?.bind as_v8; return .v25 (v1 :: v0),
  fun _ => some (.v26 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v26; let v1 ← xs[1]?.bind as_v2; return .v26 (v1 :: v0),
  fun _ => some (.v27 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v27; let v1 ← xs[1]?.bind as_v3; return .v27 (v1 :: v0),
  fun _ => some (.v28 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v28; let v1 ← xs[1]?.bind as_v4; return .v28 (v1 :: v0),
  fun _ => some (.v29 ([]))
]
def reductions6 : Array (List Value → Option Value) := #[
  fun xs => do let v0 ← xs[0]?.bind as_v29; let v1 ← xs[1]?.bind as_v9; return .v29 (v1 :: v0),
  fun _ => some (.v30 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v30; let v1 ← xs[1]?.bind as_v7; return .v30 (v1 :: v0),
  fun _ => some (.v31 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v31; let v1 ← xs[1]?.bind as_v10; return .v31 (v1 :: v0),
  fun _ => some (.v32 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v32; let v1 ← xs[1]?.bind as_v14; return .v32 (v1 :: v0),
  fun _ => some (.v33 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v33; let v1 ← xs[1]?.bind as_v16; return .v33 (v1 :: v0),
  fun _ => some (.v34 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v34; let v1 ← xs[1]?.bind as_v17; return .v34 (v1 :: v0),
  fun _ => some (.v35 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v35; let v1 ← xs[1]?.bind as_v18; return .v35 (v1 :: v0),
  fun _ => some (.v36 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v36; let v1 ← xs[1]?.bind as_v20; return .v36 (v1 :: v0),
  fun _ => some (.v37 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v37; let v1 ← xs[1]?.bind as_v19; return .v37 (v1 :: v0)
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
def symbols := (["..", ">=", "(", ")", "-", "[", "]"] : List String).map String.toList
def literals : List (String × Nat) := [("(", 7), (")", 9), ("-", 18), ("..", 61), (">=", 10), ("BytesConcat", 98), ("BytesEmpty", 90), ("BytesFromList", 92), ("BytesFromU256Be", 100), ("BytesFromU8", 91), ("BytesGet", 95), ("BytesGetOr", 96), ("BytesLen", 94), ("BytesSlice", 97), ("BytesToU256Be", 99), ("BytesZeros", 93), ("FloatAbs", 123), ("FloatAdd", 124), ("FloatCast", 135), ("FloatDiv", 127), ("FloatFromBits", 118), ("FloatIeeeEq", 130), ("FloatIeeeGe", 134), ("FloatIeeeGt", 133), ("FloatIeeeLe", 132), ("FloatIeeeLt", 131), ("FloatIsInfinite", 121), ("FloatIsNaN", 120), ("FloatMul", 126), ("FloatNeg", 122), ("FloatRem", 128), ("FloatSqrt", 129), ("FloatSub", 125), ("FloatToBits", 119), ("IntCast", 117), ("IntCheckedAdd", 106), ("IntCheckedDiv", 109), ("IntCheckedDivS", 147), ("IntCheckedMul", 108), ("IntCheckedRem", 110), ("IntCheckedRemS", 148), ("IntCheckedSub", 107), ("IntClz", 136), ("IntCtz", 137), ("IntDivS", 145), ("IntGeS", 144), ("IntGtS", 143), ("IntLeS", 142), ("IntLtS", 141), ("IntPopcnt", 138), ("IntRemS", 146), ("IntRotl", 139), ("IntRotr", 140), ("IntSaturatingAdd", 113), ("IntSaturatingMul", 115), ("IntSaturatingSub", 114), ("IntSext", 151), ("IntShrSMasked", 149), ("IntShrSSat", 150), ("IntToStr", 116), ("IntTruncDiv", 111), ("IntTruncRem", 112), ("IntWrappingAdd", 103), ("IntWrappingMul", 105), ("IntWrappingSub", 104), ("ListConcat", 80), ("ListDrop", 78), ("ListGet", 74), ("ListGetOr", 75), ("ListLen", 72), ("ListPush", 73), ("ListReverse", 79), ("ListSet", 76), ("ListTake", 77), ("MapContains", 66), ("MapEmpty", 62), ("MapEntries", 68), ("MapGet", 64), ("MapGetOr", 65), ("MapInsert", 63), ("MapRemove", 67), ("SetContains", 71), ("SetEmpty", 69), ("SetInsert", 70), ("StrByteAt", 88), ("StrConcat", 82), ("StrEndsWith", 84), ("StrLen", 81), ("StrSlice", 87), ("StrStartsWith", 83), ("StrStripPrefix", 85), ("StrStripSuffix", 86), ("StrUnescapeLit", 89), ("U256FromHex", 102), ("U256ToHex", 101), ("[", 4), ("]", 5), ("_", 19), ("assert", 44), ("at", 54), ("binary", 49), ("bind", 52), ("bits", 56), ("builtin", 38), ("call", 39), ("coerce", 28), ("cons", 35), ("const", 8), ("core1", 1), ("ctor", 40), ("enum", 6), ("eqvar", 53), ("err", 33), ("false", 24), ("field", 42), ("float", 22), ("fn", 15), ("fold", 36), ("if", 46), ("is", 50), ("let", 45), ("list", 34), ("lit", 59), ("match", 47), ("nat", 17), ("nil", 57), ("none", 31), ("num", 21), ("ok", 32), ("or", 55), ("pair", 29), ("quant", 37), ("record", 14), ("single", 58), ("some", 30), ("str", 25), ("struct", 2), ("take", 60), ("test", 16), ("true", 23), ("try", 43), ("tuple", 13), ("unary", 48), ("unconstrained", 20), ("unit", 12), ("var", 27), ("variant", 41), ("wild", 51)]
def litsSorted : List (String × ByteArray × Bool × Nat) := [("IntSaturatingAdd", "IntSaturatingAdd".toUTF8, true, 113), ("IntSaturatingMul", "IntSaturatingMul".toUTF8, true, 115), ("IntSaturatingSub", "IntSaturatingSub".toUTF8, true, 114), ("BytesFromU256Be", "BytesFromU256Be".toUTF8, true, 100), ("FloatIsInfinite", "FloatIsInfinite".toUTF8, true, 121), ("IntCheckedDivS", "IntCheckedDivS".toUTF8, true, 147), ("IntCheckedRemS", "IntCheckedRemS".toUTF8, true, 148), ("IntWrappingAdd", "IntWrappingAdd".toUTF8, true, 103), ("IntWrappingMul", "IntWrappingMul".toUTF8, true, 105), ("IntWrappingSub", "IntWrappingSub".toUTF8, true, 104), ("StrStripPrefix", "StrStripPrefix".toUTF8, true, 85), ("StrStripSuffix", "StrStripSuffix".toUTF8, true, 86), ("StrUnescapeLit", "StrUnescapeLit".toUTF8, true, 89), ("BytesFromList", "BytesFromList".toUTF8, true, 92), ("BytesToU256Be", "BytesToU256Be".toUTF8, true, 99), ("FloatFromBits", "FloatFromBits".toUTF8, true, 118), ("IntCheckedAdd", "IntCheckedAdd".toUTF8, true, 106), ("IntCheckedDiv", "IntCheckedDiv".toUTF8, true, 109), ("IntCheckedMul", "IntCheckedMul".toUTF8, true, 108), ("IntCheckedRem", "IntCheckedRem".toUTF8, true, 110), ("IntCheckedSub", "IntCheckedSub".toUTF8, true, 107), ("IntShrSMasked", "IntShrSMasked".toUTF8, true, 149), ("StrStartsWith", "StrStartsWith".toUTF8, true, 83), ("unconstrained", "unconstrained".toUTF8, true, 20), ("BytesConcat", "BytesConcat".toUTF8, true, 98), ("BytesFromU8", "BytesFromU8".toUTF8, true, 91), ("FloatIeeeEq", "FloatIeeeEq".toUTF8, true, 130), ("FloatIeeeGe", "FloatIeeeGe".toUTF8, true, 134), ("FloatIeeeGt", "FloatIeeeGt".toUTF8, true, 133), ("FloatIeeeLe", "FloatIeeeLe".toUTF8, true, 132), ("FloatIeeeLt", "FloatIeeeLt".toUTF8, true, 131), ("FloatToBits", "FloatToBits".toUTF8, true, 119), ("IntTruncDiv", "IntTruncDiv".toUTF8, true, 111), ("IntTruncRem", "IntTruncRem".toUTF8, true, 112), ("ListReverse", "ListReverse".toUTF8, true, 79), ("MapContains", "MapContains".toUTF8, true, 66), ("SetContains", "SetContains".toUTF8, true, 71), ("StrEndsWith", "StrEndsWith".toUTF8, true, 84), ("U256FromHex", "U256FromHex".toUTF8, true, 102), ("BytesEmpty", "BytesEmpty".toUTF8, true, 90), ("BytesGetOr", "BytesGetOr".toUTF8, true, 96), ("BytesSlice", "BytesSlice".toUTF8, true, 97), ("BytesZeros", "BytesZeros".toUTF8, true, 93), ("FloatIsNaN", "FloatIsNaN".toUTF8, true, 120), ("IntShrSSat", "IntShrSSat".toUTF8, true, 150), ("ListConcat", "ListConcat".toUTF8, true, 80), ("MapEntries", "MapEntries".toUTF8, true, 68), ("FloatCast", "FloatCast".toUTF8, true, 135), ("FloatSqrt", "FloatSqrt".toUTF8, true, 129), ("IntPopcnt", "IntPopcnt".toUTF8, true, 138), ("ListGetOr", "ListGetOr".toUTF8, true, 75), ("MapInsert", "MapInsert".toUTF8, true, 63), ("MapRemove", "MapRemove".toUTF8, true, 67), ("SetInsert", "SetInsert".toUTF8, true, 70), ("StrByteAt", "StrByteAt".toUTF8, true, 88), ("StrConcat", "StrConcat".toUTF8, true, 82), ("U256ToHex", "U256ToHex".toUTF8, true, 101), ("BytesGet", "BytesGet".toUTF8, true, 95), ("BytesLen", "BytesLen".toUTF8, true, 94), ("FloatAbs", "FloatAbs".toUTF8, true, 123), ("FloatAdd", "FloatAdd".toUTF8, true, 124), ("FloatDiv", "FloatDiv".toUTF8, true, 127), ("FloatMul", "FloatMul".toUTF8, true, 126), ("FloatNeg", "FloatNeg".toUTF8, true, 122), ("FloatRem", "FloatRem".toUTF8, true, 128), ("FloatSub", "FloatSub".toUTF8, true, 125), ("IntToStr", "IntToStr".toUTF8, true, 116), ("ListDrop", "ListDrop".toUTF8, true, 78), ("ListPush", "ListPush".toUTF8, true, 73), ("ListTake", "ListTake".toUTF8, true, 77), ("MapEmpty", "MapEmpty".toUTF8, true, 62), ("MapGetOr", "MapGetOr".toUTF8, true, 65), ("SetEmpty", "SetEmpty".toUTF8, true, 69), ("StrSlice", "StrSlice".toUTF8, true, 87), ("IntCast", "IntCast".toUTF8, true, 117), ("IntDivS", "IntDivS".toUTF8, true, 145), ("IntRemS", "IntRemS".toUTF8, true, 146), ("IntRotl", "IntRotl".toUTF8, true, 139), ("IntRotr", "IntRotr".toUTF8, true, 140), ("IntSext", "IntSext".toUTF8, true, 151), ("ListGet", "ListGet".toUTF8, true, 74), ("ListLen", "ListLen".toUTF8, true, 72), ("ListSet", "ListSet".toUTF8, true, 76), ("builtin", "builtin".toUTF8, true, 38), ("variant", "variant".toUTF8, true, 41), ("IntClz", "IntClz".toUTF8, true, 136), ("IntCtz", "IntCtz".toUTF8, true, 137), ("IntGeS", "IntGeS".toUTF8, true, 144), ("IntGtS", "IntGtS".toUTF8, true, 143), ("IntLeS", "IntLeS".toUTF8, true, 142), ("IntLtS", "IntLtS".toUTF8, true, 141), ("MapGet", "MapGet".toUTF8, true, 64), ("StrLen", "StrLen".toUTF8, true, 81), ("assert", "assert".toUTF8, true, 44), ("binary", "binary".toUTF8, true, 49), ("coerce", "coerce".toUTF8, true, 28), ("record", "record".toUTF8, true, 14), ("single", "single".toUTF8, true, 58), ("struct", "struct".toUTF8, true, 2), ("const", "const".toUTF8, true, 8), ("core1", "core1".toUTF8, true, 1), ("eqvar", "eqvar".toUTF8, true, 53), ("false", "false".toUTF8, true, 24), ("field", "field".toUTF8, true, 42), ("float", "float".toUTF8, true, 22), ("match", "match".toUTF8, true, 47), ("quant", "quant".toUTF8, true, 37), ("tuple", "tuple".toUTF8, true, 13), ("unary", "unary".toUTF8, true, 48), ("bind", "bind".toUTF8, true, 52), ("bits", "bits".toUTF8, true, 56), ("call", "call".toUTF8, true, 39), ("cons", "cons".toUTF8, true, 35), ("ctor", "ctor".toUTF8, true, 40), ("enum", "enum".toUTF8, true, 6), ("fold", "fold".toUTF8, true, 36), ("list", "list".toUTF8, true, 34), ("none", "none".toUTF8, true, 31), ("pair", "pair".toUTF8, true, 29), ("some", "some".toUTF8, true, 30), ("take", "take".toUTF8, true, 60), ("test", "test".toUTF8, true, 16), ("true", "true".toUTF8, true, 23), ("unit", "unit".toUTF8, true, 12), ("wild", "wild".toUTF8, true, 51), ("err", "err".toUTF8, true, 33), ("let", "let".toUTF8, true, 45), ("lit", "lit".toUTF8, true, 59), ("nat", "nat".toUTF8, true, 17), ("nil", "nil".toUTF8, true, 57), ("num", "num".toUTF8, true, 21), ("str", "str".toUTF8, true, 25), ("try", "try".toUTF8, true, 43), ("var", "var".toUTF8, true, 27), ("..", "..".toUTF8, false, 61), (">=", ">=".toUTF8, false, 10), ("at", "at".toUTF8, true, 54), ("fn", "fn".toUTF8, true, 15), ("if", "if".toUTF8, true, 46), ("is", "is".toUTF8, true, 50), ("ok", "ok".toUTF8, true, 32), ("or", "or".toUTF8, true, 55), ("(", "(".toUTF8, false, 7), (")", ")".toUTF8, false, 9), ("-", "-".toUTF8, false, 18), ("[", "[".toUTF8, false, 4), ("]", "]".toUTF8, false, 5), ("_", "_".toUTF8, true, 19)]
def skipDfas : List (ByteArray → Nat → Option Nat) := [tokPrefix_0]
def hasBlockSlashStar : Bool := false
def tokens : List (Nat × (String → Option Value)) := [(26, fun t => if tokDfa_1 t then some (.v38 t) else none), (11, fun t => if tokDfa_2 t then (kayoParseIntTok t).map (fun n => .v39 n) else none), (3, fun t => if tokDfa_3 t then some (.v38 t) else none)]
def scanTokens : List (Nat × (ByteArray → Nat → Option Nat) × (String → Option Value)) := [(26, tokPrefix_1, fun t => some (.v38 t)), (11, tokPrefix_2, fun t => (kayoParseIntTok t).map (fun n => .v39 n)), (3, tokPrefix_3, fun t => some (.v38 t))]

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
  (parseLoop ((tokenFuelUnits ts + 2) * 1085) [0] [] ts).andThen as_v0
def parse (ts : List String) : Option CoreProgram := (parseChecked ts).toOption
def parseStrChecked (src : String) : KayoParseStatus CoreProgram :=
  let bs := src.toUTF8
  match skipTrivia bs 0 with
  | none => .rejected
  | some p0 => (parseStrLoop ((bs.size + 2) * 1085) [0] [] bs p0).andThen as_v0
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
      if (["BytesConcat", "BytesEmpty", "BytesFromList", "BytesFromU256Be", "BytesFromU8", "BytesGet", "BytesGetOr", "BytesLen", "BytesSlice", "BytesToU256Be", "BytesZeros", "FloatAbs", "FloatAdd", "FloatCast", "FloatDiv", "FloatFromBits", "FloatIeeeEq", "FloatIeeeGe", "FloatIeeeGt", "FloatIeeeLe", "FloatIeeeLt", "FloatIsInfinite", "FloatIsNaN", "FloatMul", "FloatNeg", "FloatRem", "FloatSqrt", "FloatSub", "FloatToBits", "IntCast", "IntCheckedAdd", "IntCheckedDiv", "IntCheckedDivS", "IntCheckedMul", "IntCheckedRem", "IntCheckedRemS", "IntCheckedSub", "IntClz", "IntCtz", "IntDivS", "IntGeS", "IntGtS", "IntLeS", "IntLtS", "IntPopcnt", "IntRemS", "IntRotl", "IntRotr", "IntSaturatingAdd", "IntSaturatingMul", "IntSaturatingSub", "IntSext", "IntShrSMasked", "IntShrSSat", "IntToStr", "IntTruncDiv", "IntTruncRem", "IntWrappingAdd", "IntWrappingMul", "IntWrappingSub", "ListConcat", "ListDrop", "ListGet", "ListGetOr", "ListLen", "ListPush", "ListReverse", "ListSet", "ListTake", "MapContains", "MapEmpty", "MapEntries", "MapGet", "MapGetOr", "MapInsert", "MapRemove", "SetContains", "SetEmpty", "SetInsert", "StrByteAt", "StrConcat", "StrEndsWith", "StrLen", "StrSlice", "StrStartsWith", "StrStripPrefix", "StrStripSuffix", "StrUnescapeLit", "U256FromHex", "U256ToHex", "_", "assert", "at", "binary", "bind", "bits", "builtin", "call", "coerce", "cons", "const", "core1", "ctor", "enum", "eqvar", "err", "false", "field", "float", "fn", "fold", "if", "is", "let", "list", "lit", "match", "nat", "nil", "none", "num", "ok", "or", "pair", "quant", "record", "single", "some", "str", "struct", "take", "test", "true", "try", "tuple", "unary", "unconstrained", "unit", "var", "variant", "wild"] : List String).contains t then "keyword"
      else if (["-", "..", ">="] : List String).contains t then "operator"
      else if (["(", ")", "[", "]"] : List String).contains t then "punctuation"
      else if CoreDumpLR.tokDfa_1 t then "ident"
      else if CoreDumpLR.tokDfa_2 t then "number"
      else if CoreDumpLR.tokDfa_3 t then "ident"
      else "unknown"
    (t, cls))


end KayoSpec.IrSpec
