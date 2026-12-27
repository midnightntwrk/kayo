module
public import Spec.EgraphDecls
public import Spec.TheoryCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_ENode (x : ENode) : String :=
  match x with
  | .App a0 a1 a2 => "ctor(ENode::App(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .Dv a0 a1 => "ctor(ENode::Dv(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Var a0 a1 => "ctor(ENode::Var(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Bottom a0 => "ctor(ENode::Bottom(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Top a0 => "ctor(ENode::Top(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Opaque a0 => "ctor(ENode::Opaque(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon ENode := ⟨__kayo_canon_ENode⟩
instance : Repr ENode where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_EgEntry (x : EgEntry) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(EgEntry{node: " ++ (KayoCanon.kCanon a0) ++ ", one: " ++ (KayoCanon.kCanon a2) ++ ", pat: " ++ (KayoCanon.kCanon a1) ++ ", uncovered: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon EgEntry := ⟨__kayo_canon_EgEntry⟩
instance : Repr EgEntry where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ClassInfo (x : ClassInfo) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(ClassInfo{empty: " ++ (KayoCanon.kCanon a5) ++ ", nodes: " ++ (KayoCanon.kCanon a0) ++ ", nonempty: " ++ (KayoCanon.kCanon a3) ++ ", one_value: " ++ (KayoCanon.kCanon a4) ++ ", parents: " ++ (KayoCanon.kCanon a1) ++ ", rep: " ++ (KayoCanon.kCanon a2) ++ ", size: " ++ (KayoCanon.kCanon a6) ++ "})"
instance : KayoCanon ClassInfo := ⟨__kayo_canon_ClassInfo⟩
instance : Repr ClassInfo where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_EGraph (x : EGraph) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => "struct(EGraph{classes: " ++ (KayoCanon.kCanon a3) ++ ", hashcons: " ++ (KayoCanon.kCanon a4) ++ ", merges: " ++ (KayoCanon.kCanon a1) ++ ", neq: " ++ (KayoCanon.kCanon a6) ++ ", next_id: " ++ (KayoCanon.kCanon a0) ++ ", parent: " ++ (KayoCanon.kCanon a2) ++ ", pat_ids: " ++ (KayoCanon.kCanon a5) ++ ", unsat: " ++ (KayoCanon.kCanon a11) ++ ", woken: " ++ (KayoCanon.kCanon a9) ++ ", woken_set: " ++ (KayoCanon.kCanon a10) ++ ", work_eq: " ++ (KayoCanon.kCanon a7) ++ ", work_rebuild: " ++ (KayoCanon.kCanon a8) ++ "})"
instance : KayoCanon EGraph := ⟨__kayo_canon_EGraph⟩
instance : Repr EGraph where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_EgMode (x : EgMode) : String :=
  match x with
  | .CcOnly => "ctor(EgMode::CcOnly)"
  | .Facts => "ctor(EgMode::Facts)"
  | .Ground => "ctor(EgMode::Ground)"
instance : KayoCanon EgMode := ⟨__kayo_canon_EgMode⟩
instance : Repr EgMode where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_SemPolicy (x : SemPolicy) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => "struct(SemPolicy{apart_pairs: " ++ (KayoCanon.kCanon a7) ++ ", cast_scope: " ++ (KayoCanon.kCanon a14) ++ ", covered: " ++ (KayoCanon.kCanon a16) ++ ", dv_nonhooked_real: " ++ (KayoCanon.kCanon a13) ++ ", family: " ++ (KayoCanon.kCanon a15) ++ ", free_ctors: " ++ (KayoCanon.kCanon a3) ++ ", functional_heads: " ++ (KayoCanon.kCanon a5) ++ ", inj_needs_one: " ++ (KayoCanon.kCanon a21) ++ ", injective_heads: " ++ (KayoCanon.kCanon a4) ++ ", kin_map: " ++ (KayoCanon.kCanon a18) ++ ", members_apart: " ++ (KayoCanon.kCanon a19) ++ ", mode: " ++ (KayoCanon.kCanon a0) ++ ", outsider_stable: " ++ (KayoCanon.kCanon a17) ++ ", rigid_ctors: " ++ (KayoCanon.kCanon a2) ++ ", strict_inj: " ++ (KayoCanon.kCanon a8) ++ ", subsort_down: " ++ (KayoCanon.kCanon a20) ++ ", t399_on: " ++ (KayoCanon.kCanon a9) ++ ", t401_on: " ++ (KayoCanon.kCanon a10) ++ ", t405_on: " ++ (KayoCanon.kCanon a11) ++ ", th: " ++ (KayoCanon.kCanon a1) ++ ", total_heads: " ++ (KayoCanon.kCanon a6) ++ ", unique_cast: " ++ (KayoCanon.kCanon a12) ++ "})"
instance : KayoCanon SemPolicy := ⟨__kayo_canon_SemPolicy⟩
instance : Repr SemPolicy where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_InternFrame (x : InternFrame) : String :=
  match x with
  | .Visit a0 => "ctor(InternFrame::Visit(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .BuildApp a0 a1 a2 a3 => "ctor(InternFrame::BuildApp(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
instance : KayoCanon InternFrame := ⟨__kayo_canon_InternFrame⟩
instance : Repr InternFrame where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
