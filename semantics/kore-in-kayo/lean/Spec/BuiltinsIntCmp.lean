module
public import Spec.BuiltinsIntDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_HVal : HVal → Nat
  | .I _ => 0
  | .B _ => 1
  | .S _ => 2
  | .Y _ => 3
  | .E _ => 4
def __kayo_cmp_HVal (x y : HVal) : Ordering :=
  match x with
  | .I a0 => match y with | .I b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_HVal y)
  | .B a0 => match y with | .B b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_HVal y)
  | .S a0 => match y with | .S b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_HVal y)
  | .Y a0 => match y with | .Y b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_HVal y)
  | .E a0 => match y with | .E b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_HVal y)
instance : KayoCmp HVal := ⟨__kayo_cmp_HVal⟩
instance : BEq HVal := ⟨fun x y => __kayo_cmp_HVal x y == .eq⟩
instance : KayoKeyOrd HVal := ⟨fun x y => __kayo_cmp_HVal x y == .lt⟩
def __kayo_tag_Answer : Answer → Nat
  | .Val _ => 0
  | .NoValue => 1
  | .Past => 2
  | .Ticket _ => 3
  | .Choice _ _ => 4
mutual
def __kayo_cmp_Answer (x y : Answer) : Ordering :=
  match x with
  | .Val a0 => match y with | .Val b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Answer y)
  | .NoValue => match y with | .NoValue => Ordering.eq | _ => compare 1 (__kayo_tag_Answer y)
  | .Past => match y with | .Past => Ordering.eq | _ => compare 2 (__kayo_tag_Answer y)
  | .Ticket a0 => match y with | .Ticket b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_Answer y)
  | .Choice a0 a1 => match y with | .Choice b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_Answer_nested0 a1 b1) | o => o) | _ => compare 4 (__kayo_tag_Answer y)
termination_by structural x
def __kayo_cmp_Answer_nested0 (x y : (List (String × Answer))) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_Answer_nested1 a b) with | .eq => __kayo_cmp_Answer_nested0 xs ys | o => o
termination_by structural x
def __kayo_cmp_Answer_nested1 (x y : (String × Answer)) : Ordering :=
  match x, y with
  | (a,c), (b,d) => match (KayoCmp.kCmp a b) with | .eq => (__kayo_cmp_Answer c d) | o => o
termination_by structural x
end
instance : KayoCmp Answer := ⟨__kayo_cmp_Answer⟩
instance : BEq Answer := ⟨fun x y => __kayo_cmp_Answer x y == .eq⟩
instance : KayoKeyOrd Answer := ⟨fun x y => __kayo_cmp_Answer x y == .lt⟩
def __kayo_tag_IntAnswer : IntAnswer → Nat
  | .Value _ => 0
  | .NoValue => 1
  | .Past => 2
def __kayo_cmp_IntAnswer (x y : IntAnswer) : Ordering :=
  match x with
  | .Value a0 => match y with | .Value b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_IntAnswer y)
  | .NoValue => match y with | .NoValue => Ordering.eq | _ => compare 1 (__kayo_tag_IntAnswer y)
  | .Past => match y with | .Past => Ordering.eq | _ => compare 2 (__kayo_tag_IntAnswer y)
instance : KayoCmp IntAnswer := ⟨__kayo_cmp_IntAnswer⟩
instance : BEq IntAnswer := ⟨fun x y => __kayo_cmp_IntAnswer x y == .eq⟩
instance : KayoKeyOrd IntAnswer := ⟨fun x y => __kayo_cmp_IntAnswer x y == .lt⟩

end KayoSpec
