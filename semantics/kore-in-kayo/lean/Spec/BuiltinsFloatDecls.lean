module
public import Spec.BuiltinsScalarDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure Q where
  n : Int
  d : Int
structure Encl where
  lo : Q
  hi : Q
  bnd : Bool
inductive FV where
  | Nan : FV
  | Inf : Bool → FV
  | Fin : Bool → Int → Int → FV
structure FP where
  p : Int
  e : Int
  v : FV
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
structure Iv where
  lo : Int
  hi : Int
inductive LitClass where
  | Below : LitClass
  | Near : Int → Int → LitClass
  | Midway : Int → Int → LitClass
  | Above : Bool → LitClass
  | Unread : LitClass
inductive Raw where
  | Dec : Int → Bool → Q → Raw
  | Scaled : Int → Bool → Int → Int → Raw
  | RNan : Raw
  | RInf : Bool → Raw

end KayoSpec
