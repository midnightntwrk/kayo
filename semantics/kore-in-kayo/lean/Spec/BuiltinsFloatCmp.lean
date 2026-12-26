module
public import Spec.BuiltinsFloatDecls
public import Spec.TheoryCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_Q (x y : Q) : Ordering :=
  match x with
  | .Q a0 a1 => match y with | .Q b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Q := ⟨__kayo_cmp_Q⟩
def __kayo_cmp_Q.beq (x y : Q) : Bool :=
  match x, y with
  | .Q a0 a1, .Q b0 b1 => a0 == b0 && a1 == b1
theorem __kayo_cmp_Q.beq_eq (x y : Q) : __kayo_cmp_Q.beq x y = (__kayo_cmp_Q x y == .eq) := by
  cases x with | Q a0 a1 =>
  cases y with | Q b0 b1 =>
  simp only [__kayo_cmp_Q.beq, __kayo_cmp_Q, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> rfl
instance : BEq Q := ⟨__kayo_cmp_Q.beq⟩
instance : KayoKeyOrd Q := ⟨fun x y => __kayo_cmp_Q x y == .lt⟩
def __kayo_cmp_Encl (x y : Encl) : Ordering :=
  match x with
  | .Encl a0 a1 a2 => match y with | .Encl b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp Encl := ⟨__kayo_cmp_Encl⟩
instance : BEq Encl := ⟨fun x y => __kayo_cmp_Encl x y == .eq⟩
instance : KayoKeyOrd Encl := ⟨fun x y => __kayo_cmp_Encl x y == .lt⟩
def __kayo_tag_FV : FV → Nat
  | .Nan => 0
  | .Inf _ => 1
  | .Fin _ _ _ => 2
def __kayo_cmp_FV (x y : FV) : Ordering :=
  match x with
  | .Nan => match y with | .Nan => Ordering.eq | _ => compare 0 (__kayo_tag_FV y)
  | .Inf a0 => match y with | .Inf b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_FV y)
  | .Fin a0 a1 a2 => match y with | .Fin b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_FV y)
instance : KayoCmp FV := ⟨__kayo_cmp_FV⟩
instance : BEq FV := ⟨fun x y => __kayo_cmp_FV x y == .eq⟩
instance : KayoKeyOrd FV := ⟨fun x y => __kayo_cmp_FV x y == .lt⟩
def __kayo_cmp_FP (x y : FP) : Ordering :=
  match x with
  | .FP a0 a1 a2 => match y with | .FP b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp FP := ⟨__kayo_cmp_FP⟩
instance : BEq FP := ⟨fun x y => __kayo_cmp_FP x y == .eq⟩
instance : KayoKeyOrd FP := ⟨fun x y => __kayo_cmp_FP x y == .lt⟩
def __kayo_tag_Spread : Spread → Nat
  | .NoVal => 0
  | .One => 1
  | .TotalOne => 2
  | .Nan _ _ => 3
  | .Zero _ _ => 4
  | .AnyNan _ _ => 5
def __kayo_cmp_Spread (x y : Spread) : Ordering :=
  match x with
  | .NoVal => match y with | .NoVal => Ordering.eq | _ => compare 0 (__kayo_tag_Spread y)
  | .One => match y with | .One => Ordering.eq | _ => compare 1 (__kayo_tag_Spread y)
  | .TotalOne => match y with | .TotalOne => Ordering.eq | _ => compare 2 (__kayo_tag_Spread y)
  | .Nan a0 a1 => match y with | .Nan b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_Spread y)
  | .Zero a0 a1 => match y with | .Zero b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 4 (__kayo_tag_Spread y)
  | .AnyNan a0 a1 => match y with | .AnyNan b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 5 (__kayo_tag_Spread y)
instance : KayoCmp Spread := ⟨__kayo_cmp_Spread⟩
instance : BEq Spread := ⟨fun x y => __kayo_cmp_Spread x y == .eq⟩
instance : KayoKeyOrd Spread := ⟨fun x y => __kayo_cmp_Spread x y == .lt⟩
def __kayo_tag_FD : FD → Nat
  | .F _ => 0
  | .I _ => 1
  | .B _ => 2
  | .T _ => 3
  | .S _ => 4
def __kayo_cmp_FD (x y : FD) : Ordering :=
  match x with
  | .F a0 => match y with | .F b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_FD y)
  | .I a0 => match y with | .I b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_FD y)
  | .B a0 => match y with | .B b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_FD y)
  | .T a0 => match y with | .T b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_FD y)
  | .S a0 => match y with | .S b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_FD y)
instance : KayoCmp FD := ⟨__kayo_cmp_FD⟩
instance : BEq FD := ⟨fun x y => __kayo_cmp_FD x y == .eq⟩
instance : KayoKeyOrd FD := ⟨fun x y => __kayo_cmp_FD x y == .lt⟩
def __kayo_tag_FloatOut : FloatOut → Nat
  | .Val _ => 0
  | .NoVal => 1
  | .Unknown => 2
  | .Halt _ => 3
def __kayo_cmp_FloatOut (x y : FloatOut) : Ordering :=
  match x with
  | .Val a0 => match y with | .Val b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_FloatOut y)
  | .NoVal => match y with | .NoVal => Ordering.eq | _ => compare 1 (__kayo_tag_FloatOut y)
  | .Unknown => match y with | .Unknown => Ordering.eq | _ => compare 2 (__kayo_tag_FloatOut y)
  | .Halt a0 => match y with | .Halt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_FloatOut y)
instance : KayoCmp FloatOut := ⟨__kayo_cmp_FloatOut⟩
instance : BEq FloatOut := ⟨fun x y => __kayo_cmp_FloatOut x y == .eq⟩
instance : KayoKeyOrd FloatOut := ⟨fun x y => __kayo_cmp_FloatOut x y == .lt⟩
def __kayo_cmp_Iv (x y : Iv) : Ordering :=
  match x with
  | .Iv a0 a1 => match y with | .Iv b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Iv := ⟨__kayo_cmp_Iv⟩
def __kayo_cmp_Iv.beq (x y : Iv) : Bool :=
  match x, y with
  | .Iv a0 a1, .Iv b0 b1 => a0 == b0 && a1 == b1
theorem __kayo_cmp_Iv.beq_eq (x y : Iv) : __kayo_cmp_Iv.beq x y = (__kayo_cmp_Iv x y == .eq) := by
  cases x with | Iv a0 a1 =>
  cases y with | Iv b0 b1 =>
  simp only [__kayo_cmp_Iv.beq, __kayo_cmp_Iv, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> rfl
instance : BEq Iv := ⟨__kayo_cmp_Iv.beq⟩
instance : KayoKeyOrd Iv := ⟨fun x y => __kayo_cmp_Iv x y == .lt⟩
def __kayo_tag_LitClass : LitClass → Nat
  | .Below => 0
  | .Near _ _ => 1
  | .Midway _ _ => 2
  | .Above _ => 3
  | .Unread => 4
def __kayo_cmp_LitClass (x y : LitClass) : Ordering :=
  match x with
  | .Below => match y with | .Below => Ordering.eq | _ => compare 0 (__kayo_tag_LitClass y)
  | .Near a0 a1 => match y with | .Near b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_LitClass y)
  | .Midway a0 a1 => match y with | .Midway b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_LitClass y)
  | .Above a0 => match y with | .Above b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_LitClass y)
  | .Unread => match y with | .Unread => Ordering.eq | _ => compare 4 (__kayo_tag_LitClass y)
instance : KayoCmp LitClass := ⟨__kayo_cmp_LitClass⟩
instance : BEq LitClass := ⟨fun x y => __kayo_cmp_LitClass x y == .eq⟩
instance : KayoKeyOrd LitClass := ⟨fun x y => __kayo_cmp_LitClass x y == .lt⟩
def __kayo_tag_Num : Num → Nat
  | .NNan => 0
  | .NNegInf => 1
  | .NPosInf => 2
  | .NFin _ => 3
def __kayo_cmp_Num (x y : Num) : Ordering :=
  match x with
  | .NNan => match y with | .NNan => Ordering.eq | _ => compare 0 (__kayo_tag_Num y)
  | .NNegInf => match y with | .NNegInf => Ordering.eq | _ => compare 1 (__kayo_tag_Num y)
  | .NPosInf => match y with | .NPosInf => Ordering.eq | _ => compare 2 (__kayo_tag_Num y)
  | .NFin a0 => match y with | .NFin b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_Num y)
instance : KayoCmp Num := ⟨__kayo_cmp_Num⟩
instance : BEq Num := ⟨fun x y => __kayo_cmp_Num x y == .eq⟩
instance : KayoKeyOrd Num := ⟨fun x y => __kayo_cmp_Num x y == .lt⟩
def __kayo_tag_Raw : Raw → Nat
  | .Dec _ _ _ => 0
  | .Scaled _ _ _ _ => 1
  | .RNan => 2
  | .RInf _ => 3
def __kayo_cmp_Raw (x y : Raw) : Ordering :=
  match x with
  | .Dec a0 a1 a2 => match y with | .Dec b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_Raw y)
  | .Scaled a0 a1 a2 a3 => match y with | .Scaled b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_Raw y)
  | .RNan => match y with | .RNan => Ordering.eq | _ => compare 2 (__kayo_tag_Raw y)
  | .RInf a0 => match y with | .RInf b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_Raw y)
instance : KayoCmp Raw := ⟨__kayo_cmp_Raw⟩
instance : BEq Raw := ⟨fun x y => __kayo_cmp_Raw x y == .eq⟩
instance : KayoKeyOrd Raw := ⟨fun x y => __kayo_cmp_Raw x y == .lt⟩

end KayoSpec
