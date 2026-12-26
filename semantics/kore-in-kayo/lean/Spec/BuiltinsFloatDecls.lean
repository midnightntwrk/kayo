module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.BuiltinsIntDecls
public import Spec.HookViewsDecls
public import Spec.MintWidthDecls
public import Spec.NormalizeDecls
public import Spec.OverloadDecls
public import Spec.SignatureDecls
public import Spec.TheoryDecls
public import Spec.ValidateDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive Q where
  | Q : Int → Int → Q
inductive Encl where
  | Encl : Q → Q → Bool → Encl
inductive FV where
  | Nan : FV
  | Inf : Bool → FV
  | Fin : Bool → Int → Int → FV
inductive FP where
  | FP : Int → Int → FV → FP
inductive Spread where
  | NoVal : Spread
  | One : Spread
  | TotalOne : Spread
  | Nan : Int → Int → Spread
  | Zero : Int → Int → Spread
  | AnyNan : Int → Int → Spread
inductive FD where
  | F : FP → FD
  | I : Int → FD
  | B : Bool → FD
  | T : (List Int) → FD
  | S : Spread → FD
inductive FloatOut where
  | Val : KorePattern → FloatOut
  | NoVal : FloatOut
  | Unknown : FloatOut
  | Halt : KoreEnd → FloatOut
inductive Iv where
  | Iv : Int → Int → Iv
inductive LitClass where
  | Below : LitClass
  | Near : Int → Int → LitClass
  | Midway : Int → Int → LitClass
  | Above : Bool → LitClass
  | Unread : LitClass
inductive Num where
  | NNan : Num
  | NNegInf : Num
  | NPosInf : Num
  | NFin : Q → Num
inductive Raw where
  | Dec : Int → Bool → Q → Raw
  | Scaled : Int → Bool → Int → Int → Raw
  | RNan : Raw
  | RInf : Bool → Raw

end KayoSpec
