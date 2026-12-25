module
public import Spec.LowerToCoreDecls
public import Spec.AstCanon
public import Spec.CheckCanon
public import Spec.ElaborateCanon
public import Spec.EvalBaseCanon
public import Spec.HelpersCanon
public import IrSpec.CoreAstCanon
public import RegexSpec.AstCanon
public import RegexSpec.RegexCanon
public import Spec.TyformsCanon
public import Spec.VerifyCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.IrSpec
open KayoSpec.RegexSpec
def __kayo_canon_LowerCtx (x : LowerCtx) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(LowerCtx{" ++ String.intercalate ", " [("consts: " ++ (KayoCanon.kCanon a3)), ("env: " ++ (KayoCanon.kCanon a4)), ("expected: " ++ (KayoCanon.kCanon a5)), ("next_id: " ++ (KayoCanon.kCanon a2)), ("types: " ++ (KayoCanon.kCanon a1)), ("vars: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon LowerCtx := ⟨__kayo_canon_LowerCtx⟩
instance : Repr LowerCtx where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_PatScope (x : PatScope) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(PatScope{" ++ String.intercalate ", " [("binders: " ++ (KayoCanon.kCanon a1)), ("outer: " ++ (KayoCanon.kCanon a0)), ("seed: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon PatScope := ⟨__kayo_canon_PatScope⟩
instance : Repr PatScope where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
