module
public import IrSpec.EvalCoreDecls
public import IrSpec.CoreAstCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
def __kayo_canon_CoreFlow (x : CoreFlow) : String :=
  match x with
  | .Value a0 => "ctor(CoreFlow::Value(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Escape a0 => "ctor(CoreFlow::Escape(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Fault a0 => "ctor(CoreFlow::Fault(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon CoreFlow := ⟨__kayo_canon_CoreFlow⟩
instance : Repr CoreFlow where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Env (x : Env) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(Env{" ++ String.intercalate ", " [("depth: " ++ (KayoCanon.kCanon a2)), ("locals: " ++ (KayoCanon.kCanon a0)), ("measure: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon Env := ⟨__kayo_canon_Env⟩
instance : Repr Env where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_EvalHookEntry (x : EvalHookEntry) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(EvalHookEntry{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a2)), ("hook_ns: " ++ (KayoCanon.kCanon a0)), ("op_name: " ++ (KayoCanon.kCanon a1)), ("result: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon EvalHookEntry := ⟨__kayo_canon_EvalHookEntry⟩
instance : Repr EvalHookEntry where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Exit (x : Exit) : String :=
  match x with
  | .Fault a0 => "ctor(Exit::Fault(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Return a0 => "ctor(Exit::Return(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Exit := ⟨__kayo_canon_Exit⟩
instance : Repr Exit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_World (x : World) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(World{" ++ String.intercalate ", " [("constants: " ++ (KayoCanon.kCanon a0)), ("decls: " ++ (KayoCanon.kCanon a3)), ("functions: " ++ (KayoCanon.kCanon a1)), ("hooks: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon World := ⟨__kayo_canon_World⟩
instance : Repr World where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.IrSpec
