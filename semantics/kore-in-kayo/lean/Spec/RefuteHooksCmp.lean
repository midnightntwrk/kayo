module
public import Spec.RefuteHooksDecls
public import Spec.AstCmp
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsFloatCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsJsonCmp
public import Spec.BuiltinsRangemapCmp
public import Spec.BuiltinsScalarCmp
public import Spec.BuiltinsWorldCmp
public import Spec.EvalCmp
public import Spec.HookViewsCmp
public import Spec.HooksCmp
public import Spec.LooseCmp
public import Spec.MatchingCmp
public import Spec.MintWidthCmp
public import Spec.NormalizeCmp
public import Spec.OverloadCmp
public import Spec.SignatureCmp
public import Spec.TheoryCmp
public import Spec.UnwrittenCmp
public import Spec.ValidateCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_HkDecl (x y : HkDecl) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp HkDecl := ⟨__kayo_cmp_HkDecl⟩
instance : BEq HkDecl := ⟨fun x y => __kayo_cmp_HkDecl x y == .eq⟩
instance : KayoKeyOrd HkDecl := ⟨fun x y => __kayo_cmp_HkDecl x y == .lt⟩
def __kayo_cmp_HkFp (x y : HkFp) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (match (KayoCmp.kCmp a15 b15) with | .eq => (match (KayoCmp.kCmp a16 b16) with | .eq => (KayoCmp.kCmp a17 b17) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp HkFp := ⟨__kayo_cmp_HkFp⟩
instance : BEq HkFp := ⟨fun x y => __kayo_cmp_HkFp x y == .eq⟩
instance : KayoKeyOrd HkFp := ⟨fun x y => __kayo_cmp_HkFp x y == .lt⟩
def __kayo_tag_HkHv : HkHv → Nat
  | .Val _ => 0
  | .NoVal => 1
  | .Unknown => 2
def __kayo_cmp_HkHv (x y : HkHv) : Ordering :=
  match x with
  | .Val a0 => match y with | .Val b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_HkHv y)
  | .NoVal => match y with | .NoVal => Ordering.eq | _ => compare 1 (__kayo_tag_HkHv y)
  | .Unknown => match y with | .Unknown => Ordering.eq | _ => compare 2 (__kayo_tag_HkHv y)
instance : KayoCmp HkHv := ⟨__kayo_cmp_HkHv⟩
instance : BEq HkHv := ⟨fun x y => __kayo_cmp_HkHv x y == .eq⟩
instance : KayoKeyOrd HkHv := ⟨fun x y => __kayo_cmp_HkHv x y == .lt⟩
def __kayo_cmp_HkMarks (x y : HkMarks) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp HkMarks := ⟨__kayo_cmp_HkMarks⟩
instance : BEq HkMarks := ⟨fun x y => __kayo_cmp_HkMarks x y == .eq⟩
instance : KayoKeyOrd HkMarks := ⟨fun x y => __kayo_cmp_HkMarks x y == .lt⟩
def __kayo_cmp_HkPaint (x y : HkPaint) : Ordering :=
  match x with
  | .HkPaint a0 a1 a2 => match y with | .HkPaint b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp HkPaint := ⟨__kayo_cmp_HkPaint⟩
instance : BEq HkPaint := ⟨fun x y => __kayo_cmp_HkPaint x y == .eq⟩
instance : KayoKeyOrd HkPaint := ⟨fun x y => __kayo_cmp_HkPaint x y == .lt⟩

end KayoSpec
