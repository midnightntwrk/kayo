import Spec.LowerToCore
import IrSpec.EvalCore

open KayoSpec (Outcome)
namespace KayoLangProofs.CoreIr

def varId : KayoSpec.VarId → KayoSpec.IrSpec.VarId
  | .Id a => .Id a

def signed : KayoSpec.Signed → KayoSpec.IrSpec.Signed
  | .Positive a => .Positive a
  | .Negative a => .Negative a

def natTerm : KayoSpec.NatTerm → KayoSpec.IrSpec.NatTerm
  | .Term a b => .Term a (signed b)

mutual
def ty : KayoSpec.CoreTy → KayoSpec.IrSpec.CoreTy
  | .Atom a => .Atom a
  | .App a b => .App a (tys b)
  | .Nat a b => .Nat (signed a) (b.map natTerm)

def tys : List KayoSpec.CoreTy → List KayoSpec.IrSpec.CoreTy
  | [] => []
  | x :: xs => ty x :: tys xs
end

def bitPart : KayoSpec.BitPart → KayoSpec.IrSpec.BitPart
  | .Lit a b => .Lit a b
  | .Take a b => .Take (varId a) b

def builtin : KayoSpec.BuiltinOp → KayoSpec.IrSpec.BuiltinOp
  | .MapEmpty => .MapEmpty
  | .MapInsert => .MapInsert
  | .MapGet => .MapGet
  | .MapGetOr => .MapGetOr
  | .MapContains => .MapContains
  | .MapRemove => .MapRemove
  | .MapEntries => .MapEntries
  | .SetEmpty => .SetEmpty
  | .SetInsert => .SetInsert
  | .SetContains => .SetContains
  | .ListLen => .ListLen
  | .ListPush => .ListPush
  | .ListGet => .ListGet
  | .ListGetOr => .ListGetOr
  | .ListSet => .ListSet
  | .ListTake => .ListTake
  | .ListDrop => .ListDrop
  | .ListReverse => .ListReverse
  | .ListConcat => .ListConcat
  | .StrLen => .StrLen
  | .StrConcat => .StrConcat
  | .StrStartsWith => .StrStartsWith
  | .StrEndsWith => .StrEndsWith
  | .StrStripPrefix => .StrStripPrefix
  | .StrStripSuffix => .StrStripSuffix
  | .StrSlice => .StrSlice
  | .StrByteAt => .StrByteAt
  | .StrUnescapeLit => .StrUnescapeLit
  | .BytesEmpty => .BytesEmpty
  | .BytesFromU8 => .BytesFromU8
  | .BytesFromList => .BytesFromList
  | .BytesZeros => .BytesZeros
  | .BytesLen => .BytesLen
  | .BytesGet => .BytesGet
  | .BytesGetOr => .BytesGetOr
  | .BytesSlice => .BytesSlice
  | .BytesConcat => .BytesConcat
  | .BytesToU256Be => .BytesToU256Be
  | .BytesFromU256Be => .BytesFromU256Be
  | .U256ToHex => .U256ToHex
  | .U256FromHex => .U256FromHex
  | .IntWrappingAdd a => .IntWrappingAdd a
  | .IntWrappingSub a => .IntWrappingSub a
  | .IntWrappingMul a => .IntWrappingMul a
  | .IntCheckedAdd a => .IntCheckedAdd a
  | .IntCheckedSub a => .IntCheckedSub a
  | .IntCheckedMul a => .IntCheckedMul a
  | .IntCheckedDiv a => .IntCheckedDiv a
  | .IntCheckedRem a => .IntCheckedRem a
  | .IntTruncDiv a => .IntTruncDiv a
  | .IntTruncRem a => .IntTruncRem a
  | .IntSaturatingAdd a => .IntSaturatingAdd a
  | .IntSaturatingSub a => .IntSaturatingSub a
  | .IntSaturatingMul a => .IntSaturatingMul a
  | .IntToStr a => .IntToStr a
  | .IntCast a b => .IntCast a b
  | .FloatFromBits a => .FloatFromBits a
  | .FloatToBits a => .FloatToBits a
  | .FloatIsNaN a => .FloatIsNaN a
  | .FloatIsInfinite a => .FloatIsInfinite a
  | .FloatNeg a => .FloatNeg a
  | .FloatAbs a => .FloatAbs a
  | .FloatAdd a => .FloatAdd a
  | .FloatSub a => .FloatSub a
  | .FloatMul a => .FloatMul a
  | .FloatDiv a => .FloatDiv a
  | .FloatRem a => .FloatRem a
  | .FloatSqrt a => .FloatSqrt a
  | .FloatIeeeEq a => .FloatIeeeEq a
  | .FloatIeeeLt a => .FloatIeeeLt a
  | .FloatIeeeLe a => .FloatIeeeLe a
  | .FloatIeeeGt a => .FloatIeeeGt a
  | .FloatIeeeGe a => .FloatIeeeGe a
  | .FloatCast a b => .FloatCast a b
  | .IntClz a => .IntClz a
  | .IntCtz a => .IntCtz a
  | .IntPopcnt a => .IntPopcnt a
  | .IntRotl a => .IntRotl a
  | .IntRotr a => .IntRotr a
  | .IntLtS a => .IntLtS a
  | .IntLeS a => .IntLeS a
  | .IntGtS a => .IntGtS a
  | .IntGeS a => .IntGeS a
  | .IntDivS a => .IntDivS a
  | .IntRemS a => .IntRemS a
  | .IntCheckedDivS a => .IntCheckedDivS a
  | .IntCheckedRemS a => .IntCheckedRemS a
  | .IntShrSMasked a => .IntShrSMasked a
  | .IntShrSSat a => .IntShrSSat a
  | .IntSext a => .IntSext a

mutual
def pat : KayoSpec.CorePat → KayoSpec.IrSpec.CorePat
  | .Wild => .Wild
  | .Num a => .Num (signed a)
  | .Float a b => .Float a b
  | .True => .True
  | .False => .False
  | .Text a => .Text a
  | .Bind a => .Bind (varId a)
  | .EqVar a => .EqVar (varId a)
  | .At a b => .At (varId a) (pat b)
  | .Or a b => .Or (pat a) (pat b)
  | .Pair a b => .Pair (pat a) (pat b)
  | .Some a => .Some (pat a)
  | .None => .None
  | .Ok a => .Ok (pat a)
  | .Err a => .Err (pat a)
  | .Ctor a b c => .Ctor a b (pats c)
  | .Variant a b c => .Variant a b (fieldPats c)
  | .Record a b => .Record a (fieldPats b)
  | .Bits a => .Bits (a.map bitPart)
  | .Nil => .Nil
  | .Single a => .Single (pat a)
  | .Cons a b => .Cons (pat a) (pat b)

def fieldPat : KayoSpec.FieldPat → KayoSpec.IrSpec.FieldPat
  | .Field a b => .Field a (pat b)
  | .Rest => .Rest

def pats : List KayoSpec.CorePat → List KayoSpec.IrSpec.CorePat
  | [] => []
  | x :: xs => pat x :: pats xs

def fieldPats : List KayoSpec.FieldPat → List KayoSpec.IrSpec.FieldPat
  | [] => []
  | x :: xs => fieldPat x :: fieldPats xs
end

mutual
def expr : KayoSpec.CoreExpr → KayoSpec.IrSpec.CoreExpr
  | .Typed a b => .Typed (ty a) (node b)

def maybeExpr : KayoSpec.MaybeExpr → KayoSpec.IrSpec.MaybeExpr
  | .Absent => .Absent
  | .Present a => .Present (expr a)

def fieldExpr : KayoSpec.FieldExpr → KayoSpec.IrSpec.FieldExpr
  | .Field a b => .Field a (expr b)

def arm : KayoSpec.Arm → KayoSpec.IrSpec.Arm
  | .Case a b => .Case (pat a) (expr b)

def node : KayoSpec.Node → KayoSpec.IrSpec.Node
  | .Unconstrained => .Unconstrained
  | .Unit => .Unit
  | .Num a => .Num (signed a)
  | .Float a b => .Float a b
  | .True => .True
  | .False => .False
  | .Text a => .Text a
  | .Var a => .Var (varId a)
  | .Const a => .Const a
  | .ConstParam a => .ConstParam a
  | .Coerce a b => .Coerce a (expr b)
  | .Pair a b => .Pair (expr a) (expr b)
  | .Some a => .Some (expr a)
  | .None => .None
  | .Ok a => .Ok (expr a)
  | .Err a => .Err (expr a)
  | .List a => .List (exprs a)
  | .Cons a b => .Cons (expr a) (expr b)
  | .Fold a b c d e => .Fold (expr a) (expr b) (varId c) (varId d) (expr e)
  | .Quant a b c d => .Quant a (varId b) (varId c) (expr d)
  | .Builtin a b => .Builtin (builtin a) (exprs b)
  | .Call a b => .Call a (exprs b)
  | .CallInst a b c d => .CallInst a (ty b) (tys c) (exprs d)
  | .Ctor a b c => .Ctor a b (exprs c)
  | .Variant a b c => .Variant a b (fieldExprs c)
  | .Record a b c => .Record a (maybeExpr b) (fieldExprs c)
  | .Field a b => .Field a (expr b)
  | .Try a b => .Try a (expr b)
  | .Assert a b => .Assert (expr a) (maybeExpr b)
  | .Let a b c d => .Let (pat a) (ty b) (expr c) (expr d)
  | .If a b c => .If (expr a) (expr b) (expr c)
  | .Match a b => .Match (expr a) (arms b)
  | .Unary a b => .Unary a (expr b)
  | .Binary a b c d => .Binary a b (expr c) (expr d)
  | .Is a b => .Is (expr a) (pat b)
  | .HookCall a b c => .HookCall a b (exprs c)

def exprs : List KayoSpec.CoreExpr → List KayoSpec.IrSpec.CoreExpr
  | [] => []
  | x :: xs => expr x :: exprs xs

def fieldExprs : List KayoSpec.FieldExpr → List KayoSpec.IrSpec.FieldExpr
  | [] => []
  | x :: xs => fieldExpr x :: fieldExprs xs

def arms : List KayoSpec.Arm → List KayoSpec.IrSpec.Arm
  | [] => []
  | x :: xs => arm x :: arms xs
end

def paramName : KayoSpec.ParamName → KayoSpec.IrSpec.ParamName
  | .Name a => .Name a
  | .ConstNat a => .ConstNat a
  | .ConstNatMin a b => .ConstNatMin a b

def param : KayoSpec.Param → KayoSpec.IrSpec.Param
  | .Arg a b => .Arg (varId a) (ty b)

def fieldTy : KayoSpec.FieldTy → KayoSpec.IrSpec.FieldTy
  | .Field a b => .Field a (ty b)

def variant : KayoSpec.Variant → KayoSpec.IrSpec.Variant
  | .Unit a => .Unit a
  | .Tuple a b => .Tuple a (tys b)
  | .Record a b => .Record a (b.map fieldTy)

def data : KayoSpec.DataDecl → KayoSpec.IrSpec.DataDecl
  | .Struct a b c => .Struct a (b.map paramName) (c.map fieldTy)
  | .Enum a b c => .Enum a (b.map paramName) (c.map variant)

def const : KayoSpec.CoreConst → KayoSpec.IrSpec.CoreConst
  | .Const a b c => .Const a (ty b) (expr c)

def fn : KayoSpec.CoreFn → KayoSpec.IrSpec.CoreFn
  | .Fn a b c d e f g h => .Fn a b (c.map paramName) (d.map param) (ty e) (maybeExpr f) (maybeExpr g) (expr h)

def test : KayoSpec.CoreTest → KayoSpec.IrSpec.CoreTest
  | .Test a b => .Test a (expr b)

def program : KayoSpec.CoreProgram → KayoSpec.IrSpec.CoreProgram
  | .Program a b c d => .Program (a.map data) (b.map const) (c.map fn) (d.map test)

def evalLowered (checked : KayoSpec.KChecked) : Outcome (Except String String) := do
  match ← KayoSpec.__kayo_fn_lower_program_typed checked with
  | .ok p => KayoSpec.IrSpec.__kayo_fn_eval_program (program p)
  | .error e => pure (.error e)

theorem lowering_refusal_propagates {checked : KayoSpec.KChecked} {e : String}
    (h : KayoSpec.__kayo_fn_lower_program_typed checked = .ok (.error e)) :
    evalLowered checked = .ok (.error e) := by
  rw [evalLowered, h]
  rfl

end KayoLangProofs.CoreIr
