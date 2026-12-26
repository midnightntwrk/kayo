module
public import EarleySpec.EarleyDecls
public import EarleySpec.AstCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
def __kayo_cmp_EarleyItem (x y : EarleyItem) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp EarleyItem := ⟨__kayo_cmp_EarleyItem⟩
instance : BEq EarleyItem := ⟨fun x y => __kayo_cmp_EarleyItem x y == .eq⟩
instance : KayoKeyOrd EarleyItem := ⟨fun x y => __kayo_cmp_EarleyItem x y == .lt⟩
def __kayo_cmp_ColState (x y : ColState) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp ColState := ⟨__kayo_cmp_ColState⟩
instance : BEq ColState := ⟨fun x y => __kayo_cmp_ColState x y == .eq⟩
instance : KayoKeyOrd ColState := ⟨fun x y => __kayo_cmp_ColState x y == .lt⟩
def __kayo_tag_NodeKind : NodeKind → Nat
  | .TokK _ _ => 0
  | .SymK _ _ _ => 1
  | .InterK _ _ _ _ => 2
def __kayo_cmp_NodeKind (x y : NodeKind) : Ordering :=
  match x with
  | .TokK a0 a1 => match y with | .TokK b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_NodeKind y)
  | .SymK a0 a1 a2 => match y with | .SymK b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_NodeKind y)
  | .InterK a0 a1 a2 a3 => match y with | .InterK b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 2 (__kayo_tag_NodeKind y)
instance : KayoCmp NodeKind := ⟨__kayo_cmp_NodeKind⟩
instance : BEq NodeKind := ⟨fun x y => __kayo_cmp_NodeKind x y == .eq⟩
instance : KayoKeyOrd NodeKind := ⟨fun x y => __kayo_cmp_NodeKind x y == .lt⟩
def __kayo_cmp_SppfState (x y : SppfState) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp SppfState := ⟨__kayo_cmp_SppfState⟩
instance : BEq SppfState := ⟨fun x y => __kayo_cmp_SppfState x y == .eq⟩
instance : KayoKeyOrd SppfState := ⟨fun x y => __kayo_cmp_SppfState x y == .lt⟩
def __kayo_cmp_ColWork (x y : ColWork) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp ColWork := ⟨__kayo_cmp_ColWork⟩
instance : BEq ColWork := ⟨fun x y => __kayo_cmp_ColWork x y == .eq⟩
instance : KayoKeyOrd ColWork := ⟨fun x y => __kayo_cmp_ColWork x y == .lt⟩
def __kayo_cmp_GrammarIndex (x y : GrammarIndex) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp GrammarIndex := ⟨__kayo_cmp_GrammarIndex⟩
instance : BEq GrammarIndex := ⟨fun x y => __kayo_cmp_GrammarIndex x y == .eq⟩
instance : KayoKeyOrd GrammarIndex := ⟨fun x y => __kayo_cmp_GrammarIndex x y == .lt⟩

end KayoSpec.EarleySpec
