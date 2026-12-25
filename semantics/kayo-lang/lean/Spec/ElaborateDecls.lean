module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.HelpersDecls
public import Spec.TyformsDecls
public import Spec.UsefulnessDecls
public import Spec.VerifyDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure BoundUse where
  callee : String
  params : (List KGenericParam)
  args : (List KType)
inductive Due where
  | Literal : KExpr → KType → Due
  | Fixed : KType → Due
  | Bits : Int → KType → Due
  | Measure : KType → Due
  | Covered : (List (KPat × Bool)) → Due
structure NatFloor where
  actual : KType
  min : Int
  bounds : (KayoMap String Int)
inductive VarKind where
  | Any : VarKind
  | Nat : VarKind
  | Integer : VarKind
  | Float : VarKind
  | Scalar : VarKind
structure Elab where
  next : Int
  kinds : (KayoMap String VarKind)
  solved : (KayoMap String KType)
  inits : (KayoMap String KType)
  pending : (List NatForm_m7tyforms)
  floors : (List NatFloor)
  tries : (List KType)
  bounds : (KayoMap String Int)
  uses : (List BoundUse)
  dues : (List Due)
  calls : (List (String × (List KType)))
  exact : (KayoSet String)
  machines : (KayoMap String (List String))
  «invariant» : Bool
  «open» : Bool
structure ElabCall where
  decl : String
  callee : String
  args : (List KType)
structure Elaboration where
  prog : KProgram
  entries : (KayoMap String (KayoMap String (KayoMap String KType)))

end KayoSpec
