module
public import Spec.TheoryDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive ENode where
  | App : String → (List KoreSort) → (List Int) → ENode
  | Dv : KoreSort → String → ENode
  | Var : String → KoreSort → ENode
  | Bottom : KoreSort → ENode
  | Top : KoreSort → ENode
  | Opaque : KorePattern → ENode
structure EgEntry where
  node : ENode
  pat : KorePattern
  one : Bool
  uncovered : Bool
structure ClassInfo where
  nodes : (List EgEntry)
  parents : (List (ENode × Int))
  rep : KorePattern
  nonempty : Bool
  one_value : Bool
  empty : Bool
  size : Int
structure EGraph where
  next_id : Int
  merges : Int
  parent : (KayoMap Int Int)
  classes : (KayoMap Int ClassInfo)
  hashcons : (KayoMap ENode Int)
  pat_ids : (KayoMap KorePattern Int)
  neq : (List (Int × Int))
  work_eq : (List (Int × Int))
  work_rebuild : (List (ENode × Int))
  woken : (List Int)
  woken_set : (KayoSet Int)
  unsat : Bool
inductive EgMode where
  | CcOnly : EgMode
  | Facts : EgMode
  | Ground : EgMode
structure SemPolicy where
  mode : EgMode
  th : Theory
  rigid_ctors : (KayoSet String)
  free_ctors : (KayoSet String)
  injective_heads : (KayoSet String)
  functional_heads : (KayoSet String)
  total_heads : (KayoSet String)
  apart_pairs : (KayoSet String)
  strict_inj : Bool
  t399_on : Bool
  t401_on : Bool
  t405_on : Bool
  unique_cast : Bool
  dv_nonhooked_real : Bool
  cast_scope : (KayoSet String)
  family : (KayoSet String)
  covered : (KayoSet String)
  outsider_stable : (KayoSet String)
  kin_map : (KayoMap String (List String))
  members_apart : Bool
  subsort_down : (KayoMap KoreSort (List KoreSort))
  inj_needs_one : Bool
inductive InternFrame where
  | Visit : KorePattern → InternFrame
  | BuildApp : String → (List KoreSort) → Int → KorePattern → InternFrame

end KayoSpec
