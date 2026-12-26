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
def termCount : Nat := 153
def rowOffsets : ByteArray := "AAAACAAAJAAAKAAASAAATAAAUAAAaAAAgAAAhAAAiAAAjAAAnAAAsAAAwAAA0AAA4AAA5AAA8AAA/AAADBAAHBAAvBAAwBAAxBAAzBAA0BAA1BAA3BAA6BAA7BAA8BAA/BAAACAAFCAAICAAMCAAQCAARCAATCAAWCAAXCAAaCAAfCAAhCAAiCAAlCAAIDAAMDAAODAARDAATDAAWDAA+DAADEAAFEAAIEAAJEAAKEAALEAAMEAAPEAAQEAAREAASEAATEAAVEAAWEAAXEAAZEAAbEAAcEAAeEAAgEAAjEAAlEAAnEAAoEAADGAAEGAAFGAAGGAAHGAAIGAAKGAAMGAAOGAAQGAARGAASGAAUGAAVGAAZGAAfGAAgGAAjGAAmGAAnGAAtGAAuGAAwGAAxGAAZHAAbHAAcHAAgHAAhHAAiHAAjHAAoHAApHAAqHAAsHAAuHAAvHAAwHAAxHAA0HAA2HAA4HAA6HAA8HAA+HAAAIAACIAAEIAAGIAAIIAAKIAAMIAAOIAAQIAASIAAUIAAWIAAYIAAaIAAcIAAeIAAgIAAiIAAkIAAmIAAoIAAqIAAsIAAuIAAwIAAyIAA0IAA2IAA4IAA6IAA8IAA+IAAAJAACJAAEJAAGJAAIJAAKJAAMJAANJAAOJAAPJAAQJAARJAASJAATJAAUJAAVJAAWJAAXJAAYJAAZJAAaJAAbJAAcJAAdJAAeJAAfJAAgJAAhJAAiJAAjJAAkJAAlJAAmJAAnJAAoJAApJAAqJAArJAAsJAAtJAAuJAAvJAAwJAAxJAAyJAAzJAA0JAA1JAA2JAA3JAA4JAA5JAA6JAA7JAA8JAA9JAAAKAAEKAAFKAAGKAAIKAAKKAAOKAAkKAAoKAAqKAAtKAAvKAAwKAAyKAA6KAA7KAA/KAAALAADLAAGLAAJLAAMLAAPLAAQLAARLAASLAAULAAVLAAXLAAZLAAbLAAdLAAfLAAhLAAjLAAlLAAnLAApLAArLAAtLAAvLAAxLAAzLAA1LAA2LAA4LAA6LAA8LAA+LAAAMAACMAAEMAAGMAAIMAAKMAAMMAAOMAAQMAASMAAUMAAWMAAYMAAZMAAbMAAdMAAfMAAhMAAjMAAlMAAnMAApMAArMAAtMAAvMAAxMAAzMAA1MAA3MAA5MAA8MAAANAADNAAGNAAJNAAKNAALNAAMNAANNAAQNAARNAASNAATNAAUNAAWNAAYNAAZNAAbNAAdNAAfNAAgNAAhNAAiNAAkNAAmNAAoNAAqNAAuNAAvNAAxNAAzNAA1NAA5NAA6NAA8NAA9NAAAOAABOAAEOAAFOAAKOAANOAAOOAAROAATOAAVOAAXOAAZOAAeOAAhOAAkOAAoOAApOAAqOAAuOAAyOAAzOAA1OAA2OAA6OAA7OAA8OAA+OAA/OAAAPAAEPAAFPAAGPAAIPAAKPAAOPAASPAATPAAVPAAWPAAYPAAaPAAcPAAfPAAiPAAkPAApPAAsPAAuPAAvPAAxPAAzPAA0PAA5PAA9PAABQAACQAAGQAAHQAALQAAPQAATQAAUQAAXQAAbQAAfQAAjQAAkQAAlQAApQAAqQAAsQAAvQAAzQAA0QAA2QAA3QAA7QAA9QAA/QAABRAADRAAFRAAGRAAJRAAKRAAORAARRAAURAAYRAAcRAAgRAAjRAAnRAArRAAvRAAwRAAxRAA1RAA5RAA6RAA9RAA/RAADSAAFSAAJSAAMSAAPSAATSAAUSAAWSAAXSAAZSAAbSAAeSAAhSAA".toUTF8
def entries : ByteArray := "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".toUTF8
def prodMeta : ByteArray := "AAABAABAAFAACAAIAACAAIAADAABAADAAEAADAAGAAEAAEAAFAAEAAFAAFAAFAAFAAGAAEAAHAANAAIAAEAAJAADAAKAABAAKAAEAAKAAFAALAAEAAMAABAAMAACAANAABAAOAABAAOAABAAPAAEAAQAABAAQAABAAQAACAAQAADAAQAABAAQAABAAQAACAAQAACAAQAACAAQAACAAQAADAAQAADAAQAACAAQAABAAQAACAAQAACAAQAACAAQAADAAQAAGAAQAAFAAQAADAAQAADAAQAAHAAQAAEAAQAAEAAQAAEAAQAADAAQAADAAQAADAAQAAFAAQAAEAAQAADAAQAADAAQAAFAAQAADAARAAEAASAACAATAADAATAAEAATAAFAATAADAATAADAATAAEAATAAEAATAAEAATAAFAATAAFAATAAFAATAAEAATAADAATAAEAATAAEAATAAGAATAAGAATAAFAATAAEAATAADAATAAEAATAAFAAUAADAAUAADAAVAAEAAVAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAABAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAADAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAADAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAWAACAAXAAAAAXAACAAYAAAAAYAACAAZAAAAAZAACAAaAAAAAaAACAAbAAAAAbAACAAcAAAAAcAACAAdAAAAAdAACAAeAAAAAeAACAAfAAAAAfAACAAgAAAAAgAACAAhAAAAAhAACAAiAAAAAiAACAAjAAAAAjAACAAkAAAAAkAACAAlAAAAAlAACAAmAAAAAmAACAA".toUTF8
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
  fun _ => Option.some (.v13 (MaybeExpr.Absent )),
  fun xs => do let v0 ← xs[0]?.bind as_v14; return .v13 (MaybeExpr.Present v0),
  fun xs => do let v1 ← xs[1]?.bind as_v9; let v2 ← xs[2]?.bind as_v15; return .v14 (CoreExpr.Typed v1 v2),
  fun _ => Option.some (.v15 (Node.Unconstrained )),
  fun _ => Option.some (.v15 (Node.Unit )),
  fun xs => do let v1 ← xs[1]?.bind as_v11; return .v15 (Node.Num v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v39; return .v15 (Node.Float v1 v2),
  fun _ => Option.some (.v15 (Node.True )),
  fun _ => Option.some (.v15 (Node.False )),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v15 (Node.Text v1)
]
def reductions1 : Array (List Value → Option Value) := #[
  fun xs => do let v1 ← xs[1]?.bind as_v12; return .v15 (Node.Var v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v15 (Node.Const v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v15 (Node.ConstParam v1),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v14; return .v15 (Node.Coerce v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v14; let v2 ← xs[2]?.bind as_v14; return .v15 (Node.Pair v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v14; return .v15 (Node.Some v1),
  fun _ => Option.some (.v15 (Node.None )),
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
  fun _ => Option.some (.v18 (CorePat.Wild )),
  fun xs => do let v2 ← xs[2]?.bind as_v11; return .v18 (CorePat.Num v2)
]
def reductions2 : Array (List Value → Option Value) := #[
  fun xs => do let v2 ← xs[2]?.bind as_v38; let v3 ← xs[3]?.bind as_v39; return .v18 (CorePat.Float v2 v3),
  fun _ => Option.some (.v18 (CorePat.True )),
  fun _ => Option.some (.v18 (CorePat.False )),
  fun xs => do let v2 ← xs[2]?.bind as_v38; return .v18 (CorePat.Text v2),
  fun xs => do let v2 ← xs[2]?.bind as_v12; return .v18 (CorePat.Bind v2),
  fun xs => do let v2 ← xs[2]?.bind as_v12; return .v18 (CorePat.EqVar v2),
  fun xs => do let v2 ← xs[2]?.bind as_v12; let v3 ← xs[3]?.bind as_v18; return .v18 (CorePat.At v2 v3),
  fun xs => do let v2 ← xs[2]?.bind as_v18; let v3 ← xs[3]?.bind as_v18; return .v18 (CorePat.Or v2 v3),
  fun xs => do let v2 ← xs[2]?.bind as_v18; let v3 ← xs[3]?.bind as_v18; return .v18 (CorePat.Pair v2 v3),
  fun xs => do let v2 ← xs[2]?.bind as_v18; return .v18 (CorePat.Some v2),
  fun _ => Option.some (.v18 (CorePat.None )),
  fun xs => do let v2 ← xs[2]?.bind as_v18; return .v18 (CorePat.Ok v2),
  fun xs => do let v2 ← xs[2]?.bind as_v18; return .v18 (CorePat.Err v2),
  fun xs => do let v2 ← xs[2]?.bind as_v38; let v3 ← xs[3]?.bind as_v38; let v4 ← xs[4]?.bind as_v35; return .v18 (CorePat.Ctor v2 v3 v4.reverse),
  fun xs => do let v2 ← xs[2]?.bind as_v38; let v3 ← xs[3]?.bind as_v38; let v4 ← xs[4]?.bind as_v36; return .v18 (CorePat.Variant v2 v3 v4.reverse),
  fun xs => do let v2 ← xs[2]?.bind as_v38; let v3 ← xs[3]?.bind as_v36; return .v18 (CorePat.Record v2 v3.reverse),
  fun xs => do let v2 ← xs[2]?.bind as_v37; return .v18 (CorePat.Bits v2.reverse),
  fun _ => Option.some (.v18 (CorePat.Nil )),
  fun xs => do let v2 ← xs[2]?.bind as_v18; return .v18 (CorePat.Single v2),
  fun xs => do let v2 ← xs[2]?.bind as_v18; let v3 ← xs[3]?.bind as_v18; return .v18 (CorePat.Cons v2 v3),
  fun xs => do let v1 ← xs[1]?.bind as_v39; let v2 ← xs[2]?.bind as_v39; return .v19 (BitPart.Lit v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v12; let v2 ← xs[2]?.bind as_v39; return .v19 (BitPart.Take v1 v2),
  fun xs => do let v1 ← xs[1]?.bind as_v38; let v2 ← xs[2]?.bind as_v18; return .v20 (FieldPat.Field v1 v2),
  fun _ => Option.some (.v20 (FieldPat.Rest )),
  fun _ => Option.some (.v21 (BuiltinOp.MapEmpty )),
  fun _ => Option.some (.v21 (BuiltinOp.MapInsert )),
  fun _ => Option.some (.v21 (BuiltinOp.MapGet )),
  fun _ => Option.some (.v21 (BuiltinOp.MapGetOr )),
  fun _ => Option.some (.v21 (BuiltinOp.MapContains )),
  fun _ => Option.some (.v21 (BuiltinOp.MapRemove )),
  fun _ => Option.some (.v21 (BuiltinOp.MapEntries )),
  fun _ => Option.some (.v21 (BuiltinOp.SetEmpty ))
]
def reductions3 : Array (List Value → Option Value) := #[
  fun _ => Option.some (.v21 (BuiltinOp.SetInsert )),
  fun _ => Option.some (.v21 (BuiltinOp.SetContains )),
  fun _ => Option.some (.v21 (BuiltinOp.ListLen )),
  fun _ => Option.some (.v21 (BuiltinOp.ListPush )),
  fun _ => Option.some (.v21 (BuiltinOp.ListGet )),
  fun _ => Option.some (.v21 (BuiltinOp.ListGetOr )),
  fun _ => Option.some (.v21 (BuiltinOp.ListSet )),
  fun _ => Option.some (.v21 (BuiltinOp.ListTake )),
  fun _ => Option.some (.v21 (BuiltinOp.ListDrop )),
  fun _ => Option.some (.v21 (BuiltinOp.ListReverse )),
  fun _ => Option.some (.v21 (BuiltinOp.ListConcat )),
  fun _ => Option.some (.v21 (BuiltinOp.StrLen )),
  fun _ => Option.some (.v21 (BuiltinOp.StrConcat )),
  fun _ => Option.some (.v21 (BuiltinOp.StrStartsWith )),
  fun _ => Option.some (.v21 (BuiltinOp.StrEndsWith )),
  fun _ => Option.some (.v21 (BuiltinOp.StrStripPrefix )),
  fun _ => Option.some (.v21 (BuiltinOp.StrStripSuffix )),
  fun _ => Option.some (.v21 (BuiltinOp.StrSlice )),
  fun _ => Option.some (.v21 (BuiltinOp.StrByteAt )),
  fun _ => Option.some (.v21 (BuiltinOp.StrUnescapeLit )),
  fun _ => Option.some (.v21 (BuiltinOp.BytesEmpty )),
  fun _ => Option.some (.v21 (BuiltinOp.BytesFromU8 )),
  fun _ => Option.some (.v21 (BuiltinOp.BytesFromList )),
  fun _ => Option.some (.v21 (BuiltinOp.BytesZeros )),
  fun _ => Option.some (.v21 (BuiltinOp.BytesLen )),
  fun _ => Option.some (.v21 (BuiltinOp.BytesGet )),
  fun _ => Option.some (.v21 (BuiltinOp.BytesGetOr )),
  fun _ => Option.some (.v21 (BuiltinOp.BytesSlice )),
  fun _ => Option.some (.v21 (BuiltinOp.BytesConcat )),
  fun _ => Option.some (.v21 (BuiltinOp.BytesToU256Be )),
  fun _ => Option.some (.v21 (BuiltinOp.BytesFromU256Be )),
  fun _ => Option.some (.v21 (BuiltinOp.U256ToHex ))
]
def reductions4 : Array (List Value → Option Value) := #[
  fun _ => Option.some (.v21 (BuiltinOp.U256FromHex )),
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
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatIeeeGt v1)
]
def reductions5 : Array (List Value → Option Value) := #[
  fun xs => do let v1 ← xs[1]?.bind as_v38; return .v21 (BuiltinOp.FloatIeeeGe v1),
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
  fun _ => Option.some (.v22 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v22; let v1 ← xs[1]?.bind as_v1; return .v22 (v1 :: v0),
  fun _ => Option.some (.v23 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v23; let v1 ← xs[1]?.bind as_v5; return .v23 (v1 :: v0),
  fun _ => Option.some (.v24 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v24; let v1 ← xs[1]?.bind as_v6; return .v24 (v1 :: v0),
  fun _ => Option.some (.v25 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v25; let v1 ← xs[1]?.bind as_v8; return .v25 (v1 :: v0),
  fun _ => Option.some (.v26 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v26; let v1 ← xs[1]?.bind as_v2; return .v26 (v1 :: v0),
  fun _ => Option.some (.v27 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v27; let v1 ← xs[1]?.bind as_v3; return .v27 (v1 :: v0),
  fun _ => Option.some (.v28 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v28; let v1 ← xs[1]?.bind as_v4; return .v28 (v1 :: v0)
]
def reductions6 : Array (List Value → Option Value) := #[
  fun _ => Option.some (.v29 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v29; let v1 ← xs[1]?.bind as_v9; return .v29 (v1 :: v0),
  fun _ => Option.some (.v30 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v30; let v1 ← xs[1]?.bind as_v7; return .v30 (v1 :: v0),
  fun _ => Option.some (.v31 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v31; let v1 ← xs[1]?.bind as_v10; return .v31 (v1 :: v0),
  fun _ => Option.some (.v32 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v32; let v1 ← xs[1]?.bind as_v14; return .v32 (v1 :: v0),
  fun _ => Option.some (.v33 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v33; let v1 ← xs[1]?.bind as_v16; return .v33 (v1 :: v0),
  fun _ => Option.some (.v34 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v34; let v1 ← xs[1]?.bind as_v17; return .v34 (v1 :: v0),
  fun _ => Option.some (.v35 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v35; let v1 ← xs[1]?.bind as_v18; return .v35 (v1 :: v0),
  fun _ => Option.some (.v36 ([])),
  fun xs => do let v0 ← xs[0]?.bind as_v36; let v1 ← xs[1]?.bind as_v20; return .v36 (v1 :: v0),
  fun _ => Option.some (.v37 ([])),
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
  dfaMatcher 0 "AAAABAAAOAAAOAAAYAAAZAAAaAAAbAAAcAAAdAAAeAAAfAAAgAAAhAAAiAAAjAAAkAAAlAAAmAAA".toUTF8 "iICBAAAECBAAiICCAAjsFBAAcxFDAAd9HBAAC/NEAAgDOFAAhzOGAAt3OHAAu/OGAAwDPIAAxPPJAA0TPKAAAkABAAL8HBAAC/NLAAgDOMAAhzONAAt3OOAAu/ONAAwDPPAAxPPQAA0TPRAAA+LBAAg+LEAAA+LEAAA+JEAAQ+LGAAA+LGAAA+IGAAA+LBAAg+LLAAA+LLAAA+JLAAQ+LNAAA+LNAAA+INAA".toUTF8 "001000000000000000".toUTF8
def tokDfa_1 (tok : String) : Bool := tokMatcher_1.matchesSpec tok
def tokPrefix_1 (bs : ByteArray) (pos : Nat) : Option Nat := tokMatcher_1.prefix bs pos
def tokMatcher_2 : TokenMatcher :=
  dfaMatcher 0 "AAAABAAACAAA".toUTF8 "wkDBAAwkDBAA".toUTF8 "01".toUTF8
def tokDfa_2 (tok : String) : Bool := tokMatcher_2.matchesSpec tok
def tokPrefix_2 (bs : ByteArray) (pos : Nat) : Option Nat := tokMatcher_2.prefix bs pos
def tokMatcher_3 : TokenMatcher :=
  dfaMatcher 0 "AAAADAAAHAAA".toUTF8 "BpFBAAf9FBAAhpHBAAwkDBAABpFBAAf9FBAAhpHBAA".toUTF8 "01".toUTF8
def tokDfa_3 (tok : String) : Bool := tokMatcher_3.matchesSpec tok
def tokPrefix_3 (bs : ByteArray) (pos : Nat) : Option Nat := tokMatcher_3.prefix bs pos
def symbols := (["..", ">=", "(", ")", "-", "[", "]"] : List String).map String.toList
def literals : List (String × Nat) := [("(", 7), (")", 9), ("-", 18), ("..", 62), (">=", 10), ("BytesConcat", 99), ("BytesEmpty", 91), ("BytesFromList", 93), ("BytesFromU256Be", 101), ("BytesFromU8", 92), ("BytesGet", 96), ("BytesGetOr", 97), ("BytesLen", 95), ("BytesSlice", 98), ("BytesToU256Be", 100), ("BytesZeros", 94), ("FloatAbs", 124), ("FloatAdd", 125), ("FloatCast", 136), ("FloatDiv", 128), ("FloatFromBits", 119), ("FloatIeeeEq", 131), ("FloatIeeeGe", 135), ("FloatIeeeGt", 134), ("FloatIeeeLe", 133), ("FloatIeeeLt", 132), ("FloatIsInfinite", 122), ("FloatIsNaN", 121), ("FloatMul", 127), ("FloatNeg", 123), ("FloatRem", 129), ("FloatSqrt", 130), ("FloatSub", 126), ("FloatToBits", 120), ("IntCast", 118), ("IntCheckedAdd", 107), ("IntCheckedDiv", 110), ("IntCheckedDivS", 148), ("IntCheckedMul", 109), ("IntCheckedRem", 111), ("IntCheckedRemS", 149), ("IntCheckedSub", 108), ("IntClz", 137), ("IntCtz", 138), ("IntDivS", 146), ("IntGeS", 145), ("IntGtS", 144), ("IntLeS", 143), ("IntLtS", 142), ("IntPopcnt", 139), ("IntRemS", 147), ("IntRotl", 140), ("IntRotr", 141), ("IntSaturatingAdd", 114), ("IntSaturatingMul", 116), ("IntSaturatingSub", 115), ("IntSext", 152), ("IntShrSMasked", 150), ("IntShrSSat", 151), ("IntToStr", 117), ("IntTruncDiv", 112), ("IntTruncRem", 113), ("IntWrappingAdd", 104), ("IntWrappingMul", 106), ("IntWrappingSub", 105), ("ListConcat", 81), ("ListDrop", 79), ("ListGet", 75), ("ListGetOr", 76), ("ListLen", 73), ("ListPush", 74), ("ListReverse", 80), ("ListSet", 77), ("ListTake", 78), ("MapContains", 67), ("MapEmpty", 63), ("MapEntries", 69), ("MapGet", 65), ("MapGetOr", 66), ("MapInsert", 64), ("MapRemove", 68), ("SetContains", 72), ("SetEmpty", 70), ("SetInsert", 71), ("StrByteAt", 89), ("StrConcat", 83), ("StrEndsWith", 85), ("StrLen", 82), ("StrSlice", 88), ("StrStartsWith", 84), ("StrStripPrefix", 86), ("StrStripSuffix", 87), ("StrUnescapeLit", 90), ("U256FromHex", 103), ("U256ToHex", 102), ("[", 4), ("]", 5), ("_", 19), ("assert", 45), ("at", 55), ("binary", 50), ("bind", 53), ("bits", 57), ("builtin", 39), ("call", 40), ("coerce", 29), ("cons", 36), ("const", 8), ("const_param", 28), ("core1", 1), ("ctor", 41), ("enum", 6), ("eqvar", 54), ("err", 34), ("false", 24), ("field", 43), ("float", 22), ("fn", 15), ("fold", 37), ("if", 47), ("is", 51), ("let", 46), ("list", 35), ("lit", 60), ("match", 48), ("nat", 17), ("nil", 58), ("none", 32), ("num", 21), ("ok", 33), ("or", 56), ("pair", 30), ("quant", 38), ("record", 14), ("single", 59), ("some", 31), ("str", 25), ("struct", 2), ("take", 61), ("test", 16), ("true", 23), ("try", 44), ("tuple", 13), ("unary", 49), ("unconstrained", 20), ("unit", 12), ("var", 27), ("variant", 42), ("wild", 52)]
def litsSorted : List (String × ByteArray × Bool × Nat) := [("IntSaturatingAdd", "IntSaturatingAdd".toUTF8, true, 114), ("IntSaturatingMul", "IntSaturatingMul".toUTF8, true, 116), ("IntSaturatingSub", "IntSaturatingSub".toUTF8, true, 115), ("BytesFromU256Be", "BytesFromU256Be".toUTF8, true, 101), ("FloatIsInfinite", "FloatIsInfinite".toUTF8, true, 122), ("IntCheckedDivS", "IntCheckedDivS".toUTF8, true, 148), ("IntCheckedRemS", "IntCheckedRemS".toUTF8, true, 149), ("IntWrappingAdd", "IntWrappingAdd".toUTF8, true, 104), ("IntWrappingMul", "IntWrappingMul".toUTF8, true, 106), ("IntWrappingSub", "IntWrappingSub".toUTF8, true, 105), ("StrStripPrefix", "StrStripPrefix".toUTF8, true, 86), ("StrStripSuffix", "StrStripSuffix".toUTF8, true, 87), ("StrUnescapeLit", "StrUnescapeLit".toUTF8, true, 90), ("BytesFromList", "BytesFromList".toUTF8, true, 93), ("BytesToU256Be", "BytesToU256Be".toUTF8, true, 100), ("FloatFromBits", "FloatFromBits".toUTF8, true, 119), ("IntCheckedAdd", "IntCheckedAdd".toUTF8, true, 107), ("IntCheckedDiv", "IntCheckedDiv".toUTF8, true, 110), ("IntCheckedMul", "IntCheckedMul".toUTF8, true, 109), ("IntCheckedRem", "IntCheckedRem".toUTF8, true, 111), ("IntCheckedSub", "IntCheckedSub".toUTF8, true, 108), ("IntShrSMasked", "IntShrSMasked".toUTF8, true, 150), ("StrStartsWith", "StrStartsWith".toUTF8, true, 84), ("unconstrained", "unconstrained".toUTF8, true, 20), ("BytesConcat", "BytesConcat".toUTF8, true, 99), ("BytesFromU8", "BytesFromU8".toUTF8, true, 92), ("FloatIeeeEq", "FloatIeeeEq".toUTF8, true, 131), ("FloatIeeeGe", "FloatIeeeGe".toUTF8, true, 135), ("FloatIeeeGt", "FloatIeeeGt".toUTF8, true, 134), ("FloatIeeeLe", "FloatIeeeLe".toUTF8, true, 133), ("FloatIeeeLt", "FloatIeeeLt".toUTF8, true, 132), ("FloatToBits", "FloatToBits".toUTF8, true, 120), ("IntTruncDiv", "IntTruncDiv".toUTF8, true, 112), ("IntTruncRem", "IntTruncRem".toUTF8, true, 113), ("ListReverse", "ListReverse".toUTF8, true, 80), ("MapContains", "MapContains".toUTF8, true, 67), ("SetContains", "SetContains".toUTF8, true, 72), ("StrEndsWith", "StrEndsWith".toUTF8, true, 85), ("U256FromHex", "U256FromHex".toUTF8, true, 103), ("const_param", "const_param".toUTF8, true, 28), ("BytesEmpty", "BytesEmpty".toUTF8, true, 91), ("BytesGetOr", "BytesGetOr".toUTF8, true, 97), ("BytesSlice", "BytesSlice".toUTF8, true, 98), ("BytesZeros", "BytesZeros".toUTF8, true, 94), ("FloatIsNaN", "FloatIsNaN".toUTF8, true, 121), ("IntShrSSat", "IntShrSSat".toUTF8, true, 151), ("ListConcat", "ListConcat".toUTF8, true, 81), ("MapEntries", "MapEntries".toUTF8, true, 69), ("FloatCast", "FloatCast".toUTF8, true, 136), ("FloatSqrt", "FloatSqrt".toUTF8, true, 130), ("IntPopcnt", "IntPopcnt".toUTF8, true, 139), ("ListGetOr", "ListGetOr".toUTF8, true, 76), ("MapInsert", "MapInsert".toUTF8, true, 64), ("MapRemove", "MapRemove".toUTF8, true, 68), ("SetInsert", "SetInsert".toUTF8, true, 71), ("StrByteAt", "StrByteAt".toUTF8, true, 89), ("StrConcat", "StrConcat".toUTF8, true, 83), ("U256ToHex", "U256ToHex".toUTF8, true, 102), ("BytesGet", "BytesGet".toUTF8, true, 96), ("BytesLen", "BytesLen".toUTF8, true, 95), ("FloatAbs", "FloatAbs".toUTF8, true, 124), ("FloatAdd", "FloatAdd".toUTF8, true, 125), ("FloatDiv", "FloatDiv".toUTF8, true, 128), ("FloatMul", "FloatMul".toUTF8, true, 127), ("FloatNeg", "FloatNeg".toUTF8, true, 123), ("FloatRem", "FloatRem".toUTF8, true, 129), ("FloatSub", "FloatSub".toUTF8, true, 126), ("IntToStr", "IntToStr".toUTF8, true, 117), ("ListDrop", "ListDrop".toUTF8, true, 79), ("ListPush", "ListPush".toUTF8, true, 74), ("ListTake", "ListTake".toUTF8, true, 78), ("MapEmpty", "MapEmpty".toUTF8, true, 63), ("MapGetOr", "MapGetOr".toUTF8, true, 66), ("SetEmpty", "SetEmpty".toUTF8, true, 70), ("StrSlice", "StrSlice".toUTF8, true, 88), ("IntCast", "IntCast".toUTF8, true, 118), ("IntDivS", "IntDivS".toUTF8, true, 146), ("IntRemS", "IntRemS".toUTF8, true, 147), ("IntRotl", "IntRotl".toUTF8, true, 140), ("IntRotr", "IntRotr".toUTF8, true, 141), ("IntSext", "IntSext".toUTF8, true, 152), ("ListGet", "ListGet".toUTF8, true, 75), ("ListLen", "ListLen".toUTF8, true, 73), ("ListSet", "ListSet".toUTF8, true, 77), ("builtin", "builtin".toUTF8, true, 39), ("variant", "variant".toUTF8, true, 42), ("IntClz", "IntClz".toUTF8, true, 137), ("IntCtz", "IntCtz".toUTF8, true, 138), ("IntGeS", "IntGeS".toUTF8, true, 145), ("IntGtS", "IntGtS".toUTF8, true, 144), ("IntLeS", "IntLeS".toUTF8, true, 143), ("IntLtS", "IntLtS".toUTF8, true, 142), ("MapGet", "MapGet".toUTF8, true, 65), ("StrLen", "StrLen".toUTF8, true, 82), ("assert", "assert".toUTF8, true, 45), ("binary", "binary".toUTF8, true, 50), ("coerce", "coerce".toUTF8, true, 29), ("record", "record".toUTF8, true, 14), ("single", "single".toUTF8, true, 59), ("struct", "struct".toUTF8, true, 2), ("const", "const".toUTF8, true, 8), ("core1", "core1".toUTF8, true, 1), ("eqvar", "eqvar".toUTF8, true, 54), ("false", "false".toUTF8, true, 24), ("field", "field".toUTF8, true, 43), ("float", "float".toUTF8, true, 22), ("match", "match".toUTF8, true, 48), ("quant", "quant".toUTF8, true, 38), ("tuple", "tuple".toUTF8, true, 13), ("unary", "unary".toUTF8, true, 49), ("bind", "bind".toUTF8, true, 53), ("bits", "bits".toUTF8, true, 57), ("call", "call".toUTF8, true, 40), ("cons", "cons".toUTF8, true, 36), ("ctor", "ctor".toUTF8, true, 41), ("enum", "enum".toUTF8, true, 6), ("fold", "fold".toUTF8, true, 37), ("list", "list".toUTF8, true, 35), ("none", "none".toUTF8, true, 32), ("pair", "pair".toUTF8, true, 30), ("some", "some".toUTF8, true, 31), ("take", "take".toUTF8, true, 61), ("test", "test".toUTF8, true, 16), ("true", "true".toUTF8, true, 23), ("unit", "unit".toUTF8, true, 12), ("wild", "wild".toUTF8, true, 52), ("err", "err".toUTF8, true, 34), ("let", "let".toUTF8, true, 46), ("lit", "lit".toUTF8, true, 60), ("nat", "nat".toUTF8, true, 17), ("nil", "nil".toUTF8, true, 58), ("num", "num".toUTF8, true, 21), ("str", "str".toUTF8, true, 25), ("try", "try".toUTF8, true, 44), ("var", "var".toUTF8, true, 27), ("..", "..".toUTF8, false, 62), (">=", ">=".toUTF8, false, 10), ("at", "at".toUTF8, true, 55), ("fn", "fn".toUTF8, true, 15), ("if", "if".toUTF8, true, 47), ("is", "is".toUTF8, true, 51), ("ok", "ok".toUTF8, true, 33), ("or", "or".toUTF8, true, 56), ("(", "(".toUTF8, false, 7), (")", ")".toUTF8, false, 9), ("-", "-".toUTF8, false, 18), ("[", "[".toUTF8, false, 4), ("]", "]".toUTF8, false, 5), ("_", "_".toUTF8, true, 19)]
def skipDfas : List (ByteArray → Nat → Option Nat) := [tokPrefix_0]
def hasBlockSlashStar : Bool := false
def readTok_1 (t : String) : Option Value := some (.v38 t)
def readTok_2 (t : String) : Option Value := (kayoParseIntTok t).map (fun n => .v39 n)
def readTok_3 (t : String) : Option Value := some (.v38 t)
def tokens : List (Nat × (String → Option Value)) := [(26, fun t => if tokDfa_1 t then readTok_1 t else none), (11, fun t => if tokDfa_2 t then readTok_2 t else none), (3, fun t => if tokDfa_3 t then readTok_3 t else none)]
def scanTokens : List (Nat × (ByteArray → Nat → Option Nat) × (String → Option Value)) := [(26, tokPrefix_1, readTok_1), (11, tokPrefix_2, readTok_2), (3, tokPrefix_3, readTok_3)]
def lookaheadTokens : List (Nat × TokenMatcher × TokenPrefixDecoder × (String → Option Value)) := [(26, tokMatcher_1, .text, readTok_1), (11, tokMatcher_2, .int none none, readTok_2), (3, tokMatcher_3, .text, readTok_3)]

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
def parseChecked (ts : List String) : KayoParseStatus CoreProgram :=
  (parseLoop ((tokenFuelUnits ts + 2) * 1090) [0] [] ts).andThen as_v0
def parse (ts : List String) : Option CoreProgram := (parseChecked ts).toOption
def parseStrChecked (src : String) : KayoParseStatus CoreProgram :=
  let bs := src.toUTF8
  match skipTrivia bs 0 with
  | none => .rejected
  | some p0 => (parseStrLoop ((bs.size + 2) * 1090) [0] [] bs p0).andThen as_v0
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
      if (["BytesConcat", "BytesEmpty", "BytesFromList", "BytesFromU256Be", "BytesFromU8", "BytesGet", "BytesGetOr", "BytesLen", "BytesSlice", "BytesToU256Be", "BytesZeros", "FloatAbs", "FloatAdd", "FloatCast", "FloatDiv", "FloatFromBits", "FloatIeeeEq", "FloatIeeeGe", "FloatIeeeGt", "FloatIeeeLe", "FloatIeeeLt", "FloatIsInfinite", "FloatIsNaN", "FloatMul", "FloatNeg", "FloatRem", "FloatSqrt", "FloatSub", "FloatToBits", "IntCast", "IntCheckedAdd", "IntCheckedDiv", "IntCheckedDivS", "IntCheckedMul", "IntCheckedRem", "IntCheckedRemS", "IntCheckedSub", "IntClz", "IntCtz", "IntDivS", "IntGeS", "IntGtS", "IntLeS", "IntLtS", "IntPopcnt", "IntRemS", "IntRotl", "IntRotr", "IntSaturatingAdd", "IntSaturatingMul", "IntSaturatingSub", "IntSext", "IntShrSMasked", "IntShrSSat", "IntToStr", "IntTruncDiv", "IntTruncRem", "IntWrappingAdd", "IntWrappingMul", "IntWrappingSub", "ListConcat", "ListDrop", "ListGet", "ListGetOr", "ListLen", "ListPush", "ListReverse", "ListSet", "ListTake", "MapContains", "MapEmpty", "MapEntries", "MapGet", "MapGetOr", "MapInsert", "MapRemove", "SetContains", "SetEmpty", "SetInsert", "StrByteAt", "StrConcat", "StrEndsWith", "StrLen", "StrSlice", "StrStartsWith", "StrStripPrefix", "StrStripSuffix", "StrUnescapeLit", "U256FromHex", "U256ToHex", "_", "assert", "at", "binary", "bind", "bits", "builtin", "call", "coerce", "cons", "const", "const_param", "core1", "ctor", "enum", "eqvar", "err", "false", "field", "float", "fn", "fold", "if", "is", "let", "list", "lit", "match", "nat", "nil", "none", "num", "ok", "or", "pair", "quant", "record", "single", "some", "str", "struct", "take", "test", "true", "try", "tuple", "unary", "unconstrained", "unit", "var", "variant", "wild"] : List String).contains t then "keyword"
      else if (["-", "..", ">="] : List String).contains t then "operator"
      else if (["(", ")", "[", "]"] : List String).contains t then "punctuation"
      else if CoreDumpLR.tokDfa_1 t then "ident"
      else if CoreDumpLR.tokDfa_2 t then "number"
      else if CoreDumpLR.tokDfa_3 t then "ident"
      else "unknown"
    (t, cls))


end KayoSpec.IrSpec
