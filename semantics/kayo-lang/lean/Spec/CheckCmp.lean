module
public import Spec.CheckDecls
public import Spec.AstCmp
public import Spec.ElaborateCmp
public import Spec.EvalBaseCmp
public import Spec.HelpersCmp
public import RegexSpec.AstCmp
public import RegexSpec.RegexCmp
public import Spec.TyformsCmp
public import Spec.VerifyCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
def __kayo_cmp_CheckedRule (x y : CheckedRule) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CheckedRule := ⟨__kayo_cmp_CheckedRule⟩
instance : BEq CheckedRule := ⟨fun x y => __kayo_cmp_CheckedRule x y == .eq⟩
instance : KayoKeyOrd CheckedRule := ⟨fun x y => __kayo_cmp_CheckedRule x y == .lt⟩
def __kayo_cmp_CheckedMachine (x y : CheckedMachine) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CheckedMachine := ⟨__kayo_cmp_CheckedMachine⟩
instance : BEq CheckedMachine := ⟨fun x y => __kayo_cmp_CheckedMachine x y == .eq⟩
instance : KayoKeyOrd CheckedMachine := ⟨fun x y => __kayo_cmp_CheckedMachine x y == .lt⟩
def __kayo_cmp_CheckEnv (x y : CheckEnv) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (match (KayoCmp.kCmp a15 b15) with | .eq => (match (KayoCmp.kCmp a16 b16) with | .eq => (match (KayoCmp.kCmp a17 b17) with | .eq => (match (KayoCmp.kCmp a18 b18) with | .eq => (match (KayoCmp.kCmp a19 b19) with | .eq => (match (KayoCmp.kCmp a20 b20) with | .eq => (match (KayoCmp.kCmp a21 b21) with | .eq => (match (KayoCmp.kCmp a22 b22) with | .eq => (match (KayoCmp.kCmp a23 b23) with | .eq => (match (KayoCmp.kCmp a24 b24) with | .eq => (match (KayoCmp.kCmp a25 b25) with | .eq => (match (KayoCmp.kCmp a26 b26) with | .eq => (match (KayoCmp.kCmp a27 b27) with | .eq => (match (KayoCmp.kCmp a28 b28) with | .eq => (match (KayoCmp.kCmp a29 b29) with | .eq => (match (KayoCmp.kCmp a30 b30) with | .eq => (match (KayoCmp.kCmp a31 b31) with | .eq => (match (KayoCmp.kCmp a32 b32) with | .eq => (match (KayoCmp.kCmp a33 b33) with | .eq => (match (KayoCmp.kCmp a34 b34) with | .eq => (match (KayoCmp.kCmp a35 b35) with | .eq => (match (KayoCmp.kCmp a36 b36) with | .eq => (match (KayoCmp.kCmp a37 b37) with | .eq => (KayoCmp.kCmp a38 b38) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CheckEnv := ⟨__kayo_cmp_CheckEnv⟩
instance : BEq CheckEnv := ⟨fun x y => __kayo_cmp_CheckEnv x y == .eq⟩
instance : KayoKeyOrd CheckEnv := ⟨fun x y => __kayo_cmp_CheckEnv x y == .lt⟩
def __kayo_cmp_GrammarCheckCtx (x y : GrammarCheckCtx) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp GrammarCheckCtx := ⟨__kayo_cmp_GrammarCheckCtx⟩
instance : BEq GrammarCheckCtx := ⟨fun x y => __kayo_cmp_GrammarCheckCtx x y == .eq⟩
instance : KayoKeyOrd GrammarCheckCtx := ⟨fun x y => __kayo_cmp_GrammarCheckCtx x y == .lt⟩
def __kayo_cmp_KChecked (x y : KChecked) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KChecked := ⟨__kayo_cmp_KChecked⟩
instance : BEq KChecked := ⟨fun x y => __kayo_cmp_KChecked x y == .eq⟩
instance : KayoKeyOrd KChecked := ⟨fun x y => __kayo_cmp_KChecked x y == .lt⟩
def __kayo_tag_MPat : MPat → Nat
  | .Wild => 0
  | .Ctor _ _ => 1
  | .Rec _ _ => 2
mutual
def __kayo_cmp_MPat (x y : MPat) : Ordering :=
  match x with
  | .Wild => match y with | .Wild => Ordering.eq | _ => compare 0 (__kayo_tag_MPat y)
  | .Ctor a0 a1 => match y with | .Ctor b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_MPat_nested0 a1 b1) | o => o) | _ => compare 1 (__kayo_tag_MPat y)
  | .Rec a0 a1 => match y with | .Rec b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_MPat_nested1 a1 b1) | o => o) | _ => compare 2 (__kayo_tag_MPat y)
termination_by structural x
def __kayo_cmp_MPat_nested0 (x y : (List MPat)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_MPat a b) with | .eq => __kayo_cmp_MPat_nested0 xs ys | o => o
termination_by structural x
def __kayo_cmp_MPat_nested1 (x y : (List (String × MPat))) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_MPat_nested2 a b) with | .eq => __kayo_cmp_MPat_nested1 xs ys | o => o
termination_by structural x
def __kayo_cmp_MPat_nested2 (x y : (String × MPat)) : Ordering :=
  match x, y with
  | (a,c), (b,d) => match (KayoCmp.kCmp a b) with | .eq => (__kayo_cmp_MPat c d) | o => o
termination_by structural x
end
instance : KayoCmp MPat := ⟨__kayo_cmp_MPat⟩
instance : BEq MPat := ⟨fun x y => __kayo_cmp_MPat x y == .eq⟩
instance : KayoKeyOrd MPat := ⟨fun x y => __kayo_cmp_MPat x y == .lt⟩
def __kayo_cmp_ModuleCalls (x y : ModuleCalls) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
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
def __kayo_tag_SubValShape : SubValShape → Nat
  | .Plain => 0
  | .Absent => 1
  | .Run => 2
  | .Sub _ _ => 3
  | .OptSub _ _ => 4
  | .Tuple _ => 5
  | .OptTuple _ => 6
  | .MapOf _ => 7
  | .PoolOf _ => 8
mutual
def __kayo_cmp_SubValShape (x y : SubValShape) : Ordering :=
  match x with
  | .Plain => match y with | .Plain => Ordering.eq | _ => compare 0 (__kayo_tag_SubValShape y)
  | .Absent => match y with | .Absent => Ordering.eq | _ => compare 1 (__kayo_tag_SubValShape y)
  | .Run => match y with | .Run => Ordering.eq | _ => compare 2 (__kayo_tag_SubValShape y)
  | .Sub a0 a1 => match y with | .Sub b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_SubValShape y)
  | .OptSub a0 a1 => match y with | .OptSub b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 4 (__kayo_tag_SubValShape y)
  | .Tuple a0 => match y with | .Tuple b0 => (__kayo_cmp_SubValShape_nested0 a0 b0) | _ => compare 5 (__kayo_tag_SubValShape y)
  | .OptTuple a0 => match y with | .OptTuple b0 => (__kayo_cmp_SubValShape_nested0 a0 b0) | _ => compare 6 (__kayo_tag_SubValShape y)
  | .MapOf a0 => match y with | .MapOf b0 => (KayoCmp.kCmp a0 b0) | _ => compare 7 (__kayo_tag_SubValShape y)
  | .PoolOf a0 => match y with | .PoolOf b0 => (KayoCmp.kCmp a0 b0) | _ => compare 8 (__kayo_tag_SubValShape y)
termination_by structural x
def __kayo_cmp_SubValShape_nested0 (x y : (List SubValShape)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_SubValShape a b) with | .eq => __kayo_cmp_SubValShape_nested0 xs ys | o => o
termination_by structural x
end
instance : KayoCmp SubValShape := ⟨__kayo_cmp_SubValShape⟩
instance : BEq SubValShape := ⟨fun x y => __kayo_cmp_SubValShape x y == .eq⟩
instance : KayoKeyOrd SubValShape := ⟨fun x y => __kayo_cmp_SubValShape x y == .lt⟩
def __kayo_cmp_V2Decls (x y : V2Decls) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (KayoCmp.kCmp a7 b7) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp V2Decls := ⟨__kayo_cmp_V2Decls⟩
instance : BEq V2Decls := ⟨fun x y => __kayo_cmp_V2Decls x y == .eq⟩
instance : KayoKeyOrd V2Decls := ⟨fun x y => __kayo_cmp_V2Decls x y == .lt⟩

end KayoSpec
