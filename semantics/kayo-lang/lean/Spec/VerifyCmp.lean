module
public import Spec.VerifyDecls
public import Spec.AstCmp
public import Spec.HelpersCmp
public import Spec.TyformsCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_AbiSig (x y : AbiSig) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp AbiSig := ⟨__kayo_cmp_AbiSig⟩
instance : BEq AbiSig := ⟨fun x y => __kayo_cmp_AbiSig x y == .eq⟩
instance : KayoKeyOrd AbiSig := ⟨fun x y => __kayo_cmp_AbiSig x y == .lt⟩
def __kayo_cmp_BuiltinSig (x y : BuiltinSig) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp BuiltinSig := ⟨__kayo_cmp_BuiltinSig⟩
instance : BEq BuiltinSig := ⟨fun x y => __kayo_cmp_BuiltinSig x y == .eq⟩
instance : KayoKeyOrd BuiltinSig := ⟨fun x y => __kayo_cmp_BuiltinSig x y == .lt⟩
def __kayo_cmp_FnSig (x y : FnSig) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp FnSig := ⟨__kayo_cmp_FnSig⟩
instance : BEq FnSig := ⟨fun x y => __kayo_cmp_FnSig x y == .eq⟩
instance : KayoKeyOrd FnSig := ⟨fun x y => __kayo_cmp_FnSig x y == .lt⟩
def __kayo_cmp_HostSig (x y : HostSig) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp HostSig := ⟨__kayo_cmp_HostSig⟩
instance : BEq HostSig := ⟨fun x y => __kayo_cmp_HostSig x y == .eq⟩
instance : KayoKeyOrd HostSig := ⟨fun x y => __kayo_cmp_HostSig x y == .lt⟩
def __kayo_cmp_RuleSig (x y : RuleSig) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp RuleSig := ⟨__kayo_cmp_RuleSig⟩
instance : BEq RuleSig := ⟨fun x y => __kayo_cmp_RuleSig x y == .eq⟩
instance : KayoKeyOrd RuleSig := ⟨fun x y => __kayo_cmp_RuleSig x y == .lt⟩
def __kayo_cmp_VerifyEnv (x y : VerifyEnv) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (match (KayoCmp.kCmp a15 b15) with | .eq => (match (KayoCmp.kCmp a16 b16) with | .eq => (match (KayoCmp.kCmp a17 b17) with | .eq => (match (KayoCmp.kCmp a18 b18) with | .eq => (match (KayoCmp.kCmp a19 b19) with | .eq => (match (KayoCmp.kCmp a20 b20) with | .eq => (match (KayoCmp.kCmp a21 b21) with | .eq => (match (KayoCmp.kCmp a22 b22) with | .eq => (match (KayoCmp.kCmp a23 b23) with | .eq => (KayoCmp.kCmp a24 b24) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp VerifyEnv := ⟨__kayo_cmp_VerifyEnv⟩
instance : BEq VerifyEnv := ⟨fun x y => __kayo_cmp_VerifyEnv x y == .eq⟩
instance : KayoKeyOrd VerifyEnv := ⟨fun x y => __kayo_cmp_VerifyEnv x y == .lt⟩
def __kayo_cmp_FnParts (x y : FnParts) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (KayoCmp.kCmp a8 b8) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp FnParts := ⟨__kayo_cmp_FnParts⟩
instance : BEq FnParts := ⟨fun x y => __kayo_cmp_FnParts x y == .eq⟩
instance : KayoKeyOrd FnParts := ⟨fun x y => __kayo_cmp_FnParts x y == .lt⟩
def __kayo_cmp_GrammarSigs (x y : GrammarSigs) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp GrammarSigs := ⟨__kayo_cmp_GrammarSigs⟩
instance : BEq GrammarSigs := ⟨fun x y => __kayo_cmp_GrammarSigs x y == .eq⟩
instance : KayoKeyOrd GrammarSigs := ⟨fun x y => __kayo_cmp_GrammarSigs x y == .lt⟩
def __kayo_tag_Payload : Payload → Nat
  | .Tuple _ => 0
  | .Record _ => 1
def __kayo_cmp_Payload (x y : Payload) : Ordering :=
  match x with
  | .Tuple a0 => match y with | .Tuple b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Payload y)
  | .Record a0 => match y with | .Record b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Payload y)
instance : KayoCmp Payload := ⟨__kayo_cmp_Payload⟩
instance : BEq Payload := ⟨fun x y => __kayo_cmp_Payload x y == .eq⟩
instance : KayoKeyOrd Payload := ⟨fun x y => __kayo_cmp_Payload x y == .lt⟩

end KayoSpec
