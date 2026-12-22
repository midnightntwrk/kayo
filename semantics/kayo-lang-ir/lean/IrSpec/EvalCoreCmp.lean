module
public import IrSpec.EvalCoreDecls
public import IrSpec.CoreAstCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
def __kayo_tag_CoreFlow : CoreFlow → Nat
  | .Value _ => 0
  | .Escape _ => 1
  | .Fault _ => 2
def __kayo_cmp_CoreFlow (x y : CoreFlow) : Ordering :=
  match x with
  | .Value a0 => match y with | .Value b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_CoreFlow y)
  | .Escape a0 => match y with | .Escape b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_CoreFlow y)
  | .Fault a0 => match y with | .Fault b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_CoreFlow y)
instance : KayoCmp CoreFlow := ⟨__kayo_cmp_CoreFlow⟩
instance : BEq CoreFlow := ⟨fun x y => __kayo_cmp_CoreFlow x y == .eq⟩
instance : KayoKeyOrd CoreFlow := ⟨fun x y => __kayo_cmp_CoreFlow x y == .lt⟩
def __kayo_cmp_Env (x y : Env) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp Env := ⟨__kayo_cmp_Env⟩
instance : BEq Env := ⟨fun x y => __kayo_cmp_Env x y == .eq⟩
instance : KayoKeyOrd Env := ⟨fun x y => __kayo_cmp_Env x y == .lt⟩
def __kayo_cmp_EvalHookEntry (x y : EvalHookEntry) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp EvalHookEntry := ⟨__kayo_cmp_EvalHookEntry⟩
instance : BEq EvalHookEntry := ⟨fun x y => __kayo_cmp_EvalHookEntry x y == .eq⟩
instance : KayoKeyOrd EvalHookEntry := ⟨fun x y => __kayo_cmp_EvalHookEntry x y == .lt⟩
def __kayo_tag_Exit : Exit → Nat
  | .Fault _ => 0
  | .Return _ => 1
def __kayo_cmp_Exit (x y : Exit) : Ordering :=
  match x with
  | .Fault a0 => match y with | .Fault b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Exit y)
  | .Return a0 => match y with | .Return b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Exit y)
instance : KayoCmp Exit := ⟨__kayo_cmp_Exit⟩
instance : BEq Exit := ⟨fun x y => __kayo_cmp_Exit x y == .eq⟩
instance : KayoKeyOrd Exit := ⟨fun x y => __kayo_cmp_Exit x y == .lt⟩
def __kayo_cmp_World (x y : World) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp World := ⟨__kayo_cmp_World⟩
instance : BEq World := ⟨fun x y => __kayo_cmp_World x y == .eq⟩
instance : KayoKeyOrd World := ⟨fun x y => __kayo_cmp_World x y == .lt⟩

end KayoSpec.IrSpec
