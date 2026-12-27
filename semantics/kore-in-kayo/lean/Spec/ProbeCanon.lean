module
public import Spec.ProbeDecls
public import Spec.ConditionalCanon
public import Spec.FamiliesCanon
public import Spec.RefuteGroundCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Diff (x : Diff) : String :=
  match x with
  | .Same => "ctor(Diff::Same)"
  | .NamingOnly => "ctor(Diff::NamingOnly)"
  | .Parts => "ctor(Diff::Parts)"
  | .Unsure a0 => "ctor(Diff::Unsure(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon Diff := ⟨__kayo_canon_Diff⟩
instance : Repr Diff where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_PatKind (x : PatKind) : String :=
  match x with
  | .HasHook => "ctor(PatKind::HasHook)"
  | .WritesInf => "ctor(PatKind::WritesInf)"
  | .CeilOrLoose => "ctor(PatKind::CeilOrLoose)"
  | .BoolDv => "ctor(PatKind::BoolDv)"
  | .AnyLoose => "ctor(PatKind::AnyLoose)"
  | .LooseNonNameless => "ctor(PatKind::LooseNonNameless)"
  | .CeilLoose => "ctor(PatKind::CeilLoose)"
  | .TokenDv => "ctor(PatKind::TokenDv)"
  | .MayLackVal => "ctor(PatKind::MayLackVal)"
  | .CastsToIo => "ctor(PatKind::CastsToIo)"
instance : KayoCanon PatKind := ⟨__kayo_canon_PatKind⟩
instance : Repr PatKind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Ready (x : Ready) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(Ready{ss: " ++ (KayoCanon.kCanon a1) ++ ", start: " ++ (KayoCanon.kCanon a2) ++ ", th: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon Ready := ⟨__kayo_canon_Ready⟩
instance : Repr Ready where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Prepared (x : Prepared) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(Prepared{base: " ++ (KayoCanon.kCanon a0) ++ ", def_end: " ++ (KayoCanon.kCanon a5) ++ ", def_ready: " ++ (KayoCanon.kCanon a4) ++ ", def_resolved: " ++ (KayoCanon.kCanon a3) ++ ", given: " ++ (KayoCanon.kCanon a2) ++ ", rs: " ++ (KayoCanon.kCanon a1) ++ ", rule_lhs_fn: " ++ (KayoCanon.kCanon a6) ++ "})"
instance : KayoCanon Prepared := ⟨__kayo_canon_Prepared⟩
instance : Repr Prepared where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Probe (x : Probe) : String :=
  match x with
  | .Settled a0 => "ctor(Probe::Settled(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Refused => "ctor(Probe::Refused)"
  | .Unknown a0 => "ctor(Probe::Unknown(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon Probe := ⟨__kayo_canon_Probe⟩
instance : Repr Probe where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_SweepState (x : SweepState) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(SweepState{hook_wits: " ++ (KayoCanon.kCanon a4) ++ ", naming: " ++ (KayoCanon.kCanon a1) ++ ", parts: " ++ (KayoCanon.kCanon a0) ++ ", unsure: " ++ (KayoCanon.kCanon a2) ++ ", witnesses: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon SweepState := ⟨__kayo_canon_SweepState⟩
instance : Repr SweepState where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Traits (x : Traits) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 => "struct(Traits{anywhere: " ++ (KayoCanon.kCanon a12) ++ ", array_on: " ++ (KayoCanon.kCanon a25) ++ ", bare_total: " ++ (KayoCanon.kCanon a5) ++ ", cell_coll: " ++ (KayoCanon.kCanon a34) ++ ", ctor_ovl_fn: " ++ (KayoCanon.kCanon a35) ++ ", ctor_with_args: " ++ (KayoCanon.kCanon a2) ++ ", ctors: " ++ (KayoCanon.kCanon a1) ++ ", dvs: " ++ (KayoCanon.kCanon a22) ++ ", eqless_fn: " ++ (KayoCanon.kCanon a21) ++ ", fn_injective: " ++ (KayoCanon.kCanon a9) ++ ", fn_with_args: " ++ (KayoCanon.kCanon a10) ++ ", free_set: " ++ (KayoCanon.kCanon a15) ++ ", has_bool: " ++ (KayoCanon.kCanon a18) ++ ", has_requires: " ++ (KayoCanon.kCanon a19) ++ ", has_zero: " ++ (KayoCanon.kCanon a23) ++ ", inj: " ++ (KayoCanon.kCanon a11) ++ ", injective: " ++ (KayoCanon.kCanon a6) ++ ", io_sort: " ++ (KayoCanon.kCanon a26) ++ ", json_j2s: " ++ (KayoCanon.kCanon a33) ++ ", kseq: " ++ (KayoCanon.kCanon a28) ++ ", loose_hook: " ++ (KayoCanon.kCanon a41) ++ ", non_fn_inj: " ++ (KayoCanon.kCanon a8) ++ ", nonexec_owise: " ++ (KayoCanon.kCanon a27) ++ ", odd_prio: " ++ (KayoCanon.kCanon a17) ++ ", off_enum: " ++ (KayoCanon.kCanon a29) ++ ", off_ffi: " ++ (KayoCanon.kCanon a31) ++ ", off_ite: " ++ (KayoCanon.kCanon a30) ++ ", only_fn_unvalued: " ++ (KayoCanon.kCanon a36) ++ ", other_coll_dom: " ++ (KayoCanon.kCanon a32) ++ ", ovl: " ++ (KayoCanon.kCanon a13) ++ ", ovl_fn_member: " ++ (KayoCanon.kCanon a14) ++ ", steps: " ++ (KayoCanon.kCanon a0) ++ ", token_sort: " ++ (KayoCanon.kCanon a24) ++ ", two_marks: " ++ (KayoCanon.kCanon a16) ++ ", uncounted_ctor: " ++ (KayoCanon.kCanon a4) ++ ", unhooked_fn: " ++ (KayoCanon.kCanon a20) ++ ", unhooked_fns: " ++ (KayoCanon.kCanon a40) ++ ", unvalued_fn: " ++ (KayoCanon.kCanon a3) ++ ", unwritten_inj: " ++ (KayoCanon.kCanon a7) ++ ", valued: " ++ (KayoCanon.kCanon a38) ++ ", written_inj: " ++ (KayoCanon.kCanon a39) ++ ", zeros_select: " ++ (KayoCanon.kCanon a37) ++ "})"
instance : KayoCanon Traits := ⟨__kayo_canon_Traits⟩
instance : Repr Traits where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
