module
public import Spec.EvalDecls
public import Spec.HooksCmp
public import Spec.LooseCmp
public import Spec.UnwrittenCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_Cover : Cover → Nat
  | .None => 0
  | .Sure => 1
  | .Needs _ => 2
def __kayo_cmp_Cover (x y : Cover) : Ordering :=
  match x with
  | .None => match y with | .None => Ordering.eq | _ => compare 0 (__kayo_tag_Cover y)
  | .Sure => match y with | .Sure => Ordering.eq | _ => compare 1 (__kayo_tag_Cover y)
  | .Needs a0 => match y with | .Needs b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_Cover y)
instance : KayoCmp Cover := ⟨__kayo_cmp_Cover⟩
instance : BEq Cover := ⟨fun x y => __kayo_cmp_Cover x y == .eq⟩
instance : KayoKeyOrd Cover := ⟨fun x y => __kayo_cmp_Cover x y == .lt⟩
def __kayo_tag_Ev : Ev → Nat
  | .Val _ => 0
  | .Stop _ => 1
def __kayo_cmp_Ev (x y : Ev) : Ordering :=
  match x with
  | .Val a0 => match y with | .Val b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Ev y)
  | .Stop a0 => match y with | .Stop b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Ev y)
instance : KayoCmp Ev := ⟨__kayo_cmp_Ev⟩
instance : BEq Ev := ⟨fun x y => __kayo_cmp_Ev x y == .eq⟩
instance : KayoKeyOrd Ev := ⟨fun x y => __kayo_cmp_Ev x y == .lt⟩
def __kayo_tag_Evs : Evs → Nat
  | .Vals _ => 0
  | .Halt _ => 1
def __kayo_cmp_Evs (x y : Evs) : Ordering :=
  match x with
  | .Vals a0 => match y with | .Vals b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Evs y)
  | .Halt a0 => match y with | .Halt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Evs y)
instance : KayoCmp Evs := ⟨__kayo_cmp_Evs⟩
instance : BEq Evs := ⟨fun x y => __kayo_cmp_Evs x y == .eq⟩
instance : KayoKeyOrd Evs := ⟨fun x y => __kayo_cmp_Evs x y == .lt⟩
def __kayo_cmp_Reached (x y : Reached) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Reached := ⟨__kayo_cmp_Reached⟩
instance : BEq Reached := ⟨fun x y => __kayo_cmp_Reached x y == .eq⟩
instance : KayoKeyOrd Reached := ⟨fun x y => __kayo_cmp_Reached x y == .lt⟩
def __kayo_tag_Explored : Explored → Nat
  | .Done _ => 0
  | .Halt _ => 1
def __kayo_cmp_Explored (x y : Explored) : Ordering :=
  match x with
  | .Done a0 => match y with | .Done b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Explored y)
  | .Halt a0 => match y with | .Halt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Explored y)
instance : KayoCmp Explored := ⟨__kayo_cmp_Explored⟩
instance : BEq Explored := ⟨fun x y => __kayo_cmp_Explored x y == .eq⟩
instance : KayoKeyOrd Explored := ⟨fun x y => __kayo_cmp_Explored x y == .lt⟩
def __kayo_tag_Fire : Fire → Nat
  | .Skip => 0
  | .Hit _ _ => 1
  | .Dead _ => 2
  | .Many _ => 3
  | .Halt _ => 4
def __kayo_cmp_Fire (x y : Fire) : Ordering :=
  match x with
  | .Skip => match y with | .Skip => Ordering.eq | _ => compare 0 (__kayo_tag_Fire y)
  | .Hit a0 a1 => match y with | .Hit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_Fire y)
  | .Dead a0 => match y with | .Dead b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_Fire y)
  | .Many a0 => match y with | .Many b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_Fire y)
  | .Halt a0 => match y with | .Halt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_Fire y)
instance : KayoCmp Fire := ⟨__kayo_cmp_Fire⟩
instance : BEq Fire := ⟨fun x y => __kayo_cmp_Fire x y == .eq⟩
instance : KayoKeyOrd Fire := ⟨fun x y => __kayo_cmp_Fire x y == .lt⟩
def __kayo_tag_Pick : Pick → Nat
  | .Scanning => 0
  | .Spanned _ => 1
  | .Found _ _ => 2
  | .Halted _ => 3
def __kayo_cmp_Pick (x y : Pick) : Ordering :=
  match x with
  | .Scanning => match y with | .Scanning => Ordering.eq | _ => compare 0 (__kayo_tag_Pick y)
  | .Spanned a0 => match y with | .Spanned b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Pick y)
  | .Found a0 a1 => match y with | .Found b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_Pick y)
  | .Halted a0 => match y with | .Halted b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_Pick y)
instance : KayoCmp Pick := ⟨__kayo_cmp_Pick⟩
instance : BEq Pick := ⟨fun x y => __kayo_cmp_Pick x y == .eq⟩
instance : KayoKeyOrd Pick := ⟨fun x y => __kayo_cmp_Pick x y == .lt⟩
def __kayo_tag_StepOut : StepOut → Nat
  | .Succ _ => 0
  | .Final => 1
  | .Halt _ => 2
def __kayo_cmp_StepOut (x y : StepOut) : Ordering :=
  match x with
  | .Succ a0 => match y with | .Succ b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_StepOut y)
  | .Final => match y with | .Final => Ordering.eq | _ => compare 1 (__kayo_tag_StepOut y)
  | .Halt a0 => match y with | .Halt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_StepOut y)
instance : KayoCmp StepOut := ⟨__kayo_cmp_StepOut⟩
instance : BEq StepOut := ⟨fun x y => __kayo_cmp_StepOut x y == .eq⟩
instance : KayoKeyOrd StepOut := ⟨fun x y => __kayo_cmp_StepOut x y == .lt⟩
def __kayo_tag_Truth : Truth → Nat
  | .Holds => 0
  | .Fails => 1
  | .Undecided _ => 2
def __kayo_cmp_Truth (x y : Truth) : Ordering :=
  match x with
  | .Holds => match y with | .Holds => Ordering.eq | _ => compare 0 (__kayo_tag_Truth y)
  | .Fails => match y with | .Fails => Ordering.eq | _ => compare 1 (__kayo_tag_Truth y)
  | .Undecided a0 => match y with | .Undecided b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_Truth y)
instance : KayoCmp Truth := ⟨__kayo_cmp_Truth⟩
instance : BEq Truth := ⟨fun x y => __kayo_cmp_Truth x y == .eq⟩
instance : KayoKeyOrd Truth := ⟨fun x y => __kayo_cmp_Truth x y == .lt⟩

end KayoSpec
