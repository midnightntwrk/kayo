module
public import KayoPrelude
public import Spec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure DeclOrder where
  variants : (KayoMap String (KayoMap String Int))
  fields : (KayoMap String (List String))
inductive KWidth where
  | U8 : KWidth
  | U16 : KWidth
  | U32 : KWidth
  | U64 : KWidth
  | I64 : KWidth
  | U256 : KWidth
  | Int : KWidth
inductive KVal where
  | Unit : KVal
  | Bool : Bool → KVal
  | Int : KWidth → Int → KVal
  | U256Val : KayoU256 → KVal
  | F32Val : KayoF32 → KVal
  | F64Val : KayoF64 → KVal
  | Str : String → KVal
  | Bytes : KayoBytes → KVal
  | NoneVal : KVal
  | SomeVal : KVal → KVal
  | OkVal : KVal → KVal
  | ErrVal : KVal → KVal
  | Tuple : KVal → KVal → KVal
  | NTuple : (List KVal) → KVal
  | List : (List KVal) → KVal
  | Map : (KayoMap KVal KVal) → KVal
  | Set : (KayoMap KVal Bool) → KVal
  | Struct : String → (KayoMap String KVal) → KVal
  | Ctor : String → String → (List KVal) → KVal
  | CtorStruct : String → String → (KayoMap String KVal) → KVal
  | Step : String → (KayoMap String KVal) → KVal → KVal → KVal
  | Pool : String → Int → (KayoMap Int KVal) → KVal
  | Closure : (List KPat) → KExpr → (KayoMap String KVal) → KVal
structure KCrashParts where
  persist : (List (String × String))
  faults : (List (String × String))
  barrier : (List (String × String))
  reboot : (Option String)
inductive WidthHint where
  | Unknown : WidthHint
  | Binding : WidthHint
  | Fixed : KType → WidthHint
  | Required : KType → WidthHint

end KayoSpec
