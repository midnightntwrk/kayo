module
public import Spec.CheckDecls
public import Spec.AstCmp
public import Spec.ElaborateCmp
public import Spec.EvalBaseCmp
public import Spec.HelpersCmp
public import RegexSpec.AstCmp
public import RegexSpec.RegexCmp
public import Spec.TyformsCmp
public import Spec.UsefulnessCmp
public import Spec.VerifyCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
def __kayo_cmp_Place (x y : Place) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp Place := ⟨__kayo_cmp_Place⟩
instance : BEq Place := ⟨fun x y => __kayo_cmp_Place x y == .eq⟩
instance : KayoKeyOrd Place := ⟨fun x y => __kayo_cmp_Place x y == .lt⟩
def __kayo_cmp_CheckEnv (x y : CheckEnv) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (match (KayoCmp.kCmp a15 b15) with | .eq => (match (KayoCmp.kCmp a16 b16) with | .eq => (match (KayoCmp.kCmp a17 b17) with | .eq => (match (KayoCmp.kCmp a18 b18) with | .eq => (match (KayoCmp.kCmp a19 b19) with | .eq => (match (KayoCmp.kCmp a20 b20) with | .eq => (match (KayoCmp.kCmp a21 b21) with | .eq => (match (KayoCmp.kCmp a22 b22) with | .eq => (KayoCmp.kCmp a23 b23) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CheckEnv := ⟨__kayo_cmp_CheckEnv⟩
instance : BEq CheckEnv := ⟨fun x y => __kayo_cmp_CheckEnv x y == .eq⟩
instance : KayoKeyOrd CheckEnv := ⟨fun x y => __kayo_cmp_CheckEnv x y == .lt⟩
def __kayo_cmp_KChecked (x y : KChecked) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KChecked := ⟨__kayo_cmp_KChecked⟩
instance : BEq KChecked := ⟨fun x y => __kayo_cmp_KChecked x y == .eq⟩
instance : KayoKeyOrd KChecked := ⟨fun x y => __kayo_cmp_KChecked x y == .lt⟩
def __kayo_cmp_ModuleCalls (x y : ModuleCalls) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp ModuleCalls := ⟨__kayo_cmp_ModuleCalls⟩
instance : BEq ModuleCalls := ⟨fun x y => __kayo_cmp_ModuleCalls x y == .eq⟩
instance : KayoKeyOrd ModuleCalls := ⟨fun x y => __kayo_cmp_ModuleCalls x y == .lt⟩
def __kayo_cmp_NamedConst (x y : NamedConst) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp NamedConst := ⟨__kayo_cmp_NamedConst⟩
instance : BEq NamedConst := ⟨fun x y => __kayo_cmp_NamedConst x y == .eq⟩
instance : KayoKeyOrd NamedConst := ⟨fun x y => __kayo_cmp_NamedConst x y == .lt⟩
def __kayo_cmp_NatForm_m5check (x y : NatForm_m5check) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp NatForm_m5check := ⟨__kayo_cmp_NatForm_m5check⟩
instance : BEq NatForm_m5check := ⟨fun x y => __kayo_cmp_NatForm_m5check x y == .eq⟩
instance : KayoKeyOrd NatForm_m5check := ⟨fun x y => __kayo_cmp_NatForm_m5check x y == .lt⟩
def __kayo_cmp_NatScope (x y : NatScope) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp NatScope := ⟨__kayo_cmp_NatScope⟩
instance : BEq NatScope := ⟨fun x y => __kayo_cmp_NatScope x y == .eq⟩
instance : KayoKeyOrd NatScope := ⟨fun x y => __kayo_cmp_NatScope x y == .lt⟩
def __kayo_cmp_V2Decls (x y : V2Decls) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (KayoCmp.kCmp a8 b8) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp V2Decls := ⟨__kayo_cmp_V2Decls⟩
instance : BEq V2Decls := ⟨fun x y => __kayo_cmp_V2Decls x y == .eq⟩
instance : KayoKeyOrd V2Decls := ⟨fun x y => __kayo_cmp_V2Decls x y == .lt⟩

end KayoSpec
