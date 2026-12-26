module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.BuiltinsCollDecls
public import Spec.BuiltinsFloatDecls
public import Spec.BuiltinsIntDecls
public import Spec.BuiltinsScalarDecls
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
structure Basis where
  th : Theory
  source : KoreSort
  sorts : (KayoMap String (List KoreApp))
  injections : (List String)
  casts : (List (KoreSort × KoreSort))
  heads : (List String)
inductive Bound where
  | Num : Int → Bound
  | Alien : Bound
  | Odd : Bound
inductive Cut where
  | Pair : Int → Int → Cut
  | Foreign : Cut
inductive Seg where
  | Seg : Int → Int → KorePattern → Seg
inductive Dec where
  | Gone : Dec
  | Segs : (List Seg) → Dec
inductive RangeOut where
  | Val : KorePattern → RangeOut
  | NoVal : RangeOut
  | Stuck : RangeOut
  | Halt : KoreEnd → RangeOut
inductive Roles where
  | Roles : KoreSort → String → String → String → Roles

end KayoSpec
