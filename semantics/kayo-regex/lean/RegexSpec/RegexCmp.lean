module
public import RegexSpec.RegexDecls
public import RegexSpec.AstCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.RegexSpec
def __kayo_tag_ReBraceQuant : ReBraceQuant → Nat
  | .NotQuant => 0
  | .Valid _ _ _ => 1
  | .Invalid => 2
def __kayo_cmp_ReBraceQuant (x y : ReBraceQuant) : Ordering :=
  match x with
  | .NotQuant => match y with | .NotQuant => Ordering.eq | _ => compare 0 (__kayo_tag_ReBraceQuant y)
  | .Valid a0 a1 a2 => match y with | .Valid b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_ReBraceQuant y)
  | .Invalid => match y with | .Invalid => Ordering.eq | _ => compare 2 (__kayo_tag_ReBraceQuant y)
instance : KayoCmp ReBraceQuant := ⟨__kayo_cmp_ReBraceQuant⟩
instance : BEq ReBraceQuant := ⟨fun x y => __kayo_cmp_ReBraceQuant x y == .eq⟩
instance : KayoKeyOrd ReBraceQuant := ⟨fun x y => __kayo_cmp_ReBraceQuant x y == .lt⟩
def __kayo_tag_ReGroupHeader : ReGroupHeader → Nat
  | .Scoped _ _ _ => 0
  | .Inline _ _ _ => 1
def __kayo_cmp_ReGroupHeader (x y : ReGroupHeader) : Ordering :=
  match x with
  | .Scoped a0 a1 a2 => match y with | .Scoped b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_ReGroupHeader y)
  | .Inline a0 a1 a2 => match y with | .Inline b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_ReGroupHeader y)
instance : KayoCmp ReGroupHeader := ⟨__kayo_cmp_ReGroupHeader⟩
instance : BEq ReGroupHeader := ⟨fun x y => __kayo_cmp_ReGroupHeader x y == .eq⟩
instance : KayoKeyOrd ReGroupHeader := ⟨fun x y => __kayo_cmp_ReGroupHeader x y == .lt⟩
def __kayo_cmp_ReParseFrame (x y : ReParseFrame) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp ReParseFrame := ⟨__kayo_cmp_ReParseFrame⟩
instance : BEq ReParseFrame := ⟨fun x y => __kayo_cmp_ReParseFrame x y == .eq⟩
instance : KayoKeyOrd ReParseFrame := ⟨fun x y => __kayo_cmp_ReParseFrame x y == .lt⟩
def __kayo_cmp_ReParseState (x y : ReParseState) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (KayoCmp.kCmp a11 b11) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp ReParseState := ⟨__kayo_cmp_ReParseState⟩
instance : BEq ReParseState := ⟨fun x y => __kayo_cmp_ReParseState x y == .eq⟩
instance : KayoKeyOrd ReParseState := ⟨fun x y => __kayo_cmp_ReParseState x y == .lt⟩
def __kayo_tag_ReParseStep : ReParseStep → Nat
  | .More _ => 0
  | .Done _ => 1
def __kayo_cmp_ReParseStep (x y : ReParseStep) : Ordering :=
  match x with
  | .More a0 => match y with | .More b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_ReParseStep y)
  | .Done a0 => match y with | .Done b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_ReParseStep y)
instance : KayoCmp ReParseStep := ⟨__kayo_cmp_ReParseStep⟩
instance : BEq ReParseStep := ⟨fun x y => __kayo_cmp_ReParseStep x y == .eq⟩
instance : KayoKeyOrd ReParseStep := ⟨fun x y => __kayo_cmp_ReParseStep x y == .lt⟩
def __kayo_cmp_RePrefixState (x y : RePrefixState) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp RePrefixState := ⟨__kayo_cmp_RePrefixState⟩
instance : BEq RePrefixState := ⟨fun x y => __kayo_cmp_RePrefixState x y == .eq⟩
instance : KayoKeyOrd RePrefixState := ⟨fun x y => __kayo_cmp_RePrefixState x y == .lt⟩
def __kayo_tag_RePrefixRes : RePrefixRes → Nat
  | .More _ => 0
  | .Done _ => 1
def __kayo_cmp_RePrefixRes (x y : RePrefixRes) : Ordering :=
  match x with
  | .More a0 => match y with | .More b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_RePrefixRes y)
  | .Done a0 => match y with | .Done b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_RePrefixRes y)
instance : KayoCmp RePrefixRes := ⟨__kayo_cmp_RePrefixRes⟩
instance : BEq RePrefixRes := ⟨fun x y => __kayo_cmp_RePrefixRes x y == .eq⟩
instance : KayoKeyOrd RePrefixRes := ⟨fun x y => __kayo_cmp_RePrefixRes x y == .lt⟩
def __kayo_cmp_ReStepState (x y : ReStepState) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp ReStepState := ⟨__kayo_cmp_ReStepState⟩
instance : BEq ReStepState := ⟨fun x y => __kayo_cmp_ReStepState x y == .eq⟩
instance : KayoKeyOrd ReStepState := ⟨fun x y => __kayo_cmp_ReStepState x y == .lt⟩
def __kayo_tag_ReStepRes : ReStepRes → Nat
  | .More _ => 0
  | .Done _ => 1
def __kayo_cmp_ReStepRes (x y : ReStepRes) : Ordering :=
  match x with
  | .More a0 => match y with | .More b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_ReStepRes y)
  | .Done a0 => match y with | .Done b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_ReStepRes y)
instance : KayoCmp ReStepRes := ⟨__kayo_cmp_ReStepRes⟩
instance : BEq ReStepRes := ⟨fun x y => __kayo_cmp_ReStepRes x y == .eq⟩
instance : KayoKeyOrd ReStepRes := ⟨fun x y => __kayo_cmp_ReStepRes x y == .lt⟩

end KayoSpec.RegexSpec
