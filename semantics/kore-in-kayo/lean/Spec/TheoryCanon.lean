module
public import Spec.TheoryDecls
public import Spec.OverloadCanon
public import Spec.ValidateCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_AliasDef (x : AliasDef) : String :=
  match x with
  | .Alias a0 a1 a2 => "ctor(AliasDef::Alias(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon AliasDef := ⟨__kayo_canon_AliasDef⟩
instance : Repr AliasDef where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Coll (x : Coll) : String :=
  match x with
  | .Coll a0 a1 a2 a3 => "ctor(Coll::Coll(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
instance : KayoCanon Coll := ⟨__kayo_canon_Coll⟩
instance : Repr Coll where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_BaseTheory (x : BaseTheory) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => "struct(BaseTheory{aliases0: " ++ (KayoCanon.kCanon a8) ++ ", cast0: " ++ (KayoCanon.kCanon a26) ++ ", closed_al0: " ++ (KayoCanon.kCanon a9) ++ ", coll_syms0: " ++ (KayoCanon.kCanon a17) ++ ", colls0: " ++ (KayoCanon.kCanon a16) ++ ", float_on0: " ++ (KayoCanon.kCanon a21) ++ ", has_mint: " ++ (KayoCanon.kCanon a6) ++ ", hooks0: " ++ (KayoCanon.kCanon a14) ++ ", jw0: " ++ (KayoCanon.kCanon a18) ++ ", jw_on0: " ++ (KayoCanon.kCanon a22) ++ ", low_units0: " ++ (KayoCanon.kCanon a12) ++ ", make_on0: " ++ (KayoCanon.kCanon a24) ++ ", marks_part0: " ++ (KayoCanon.kCanon a27) ++ ", nmods: " ++ (KayoCanon.kCanon a0) ++ ", partial_on0: " ++ (KayoCanon.kCanon a25) ++ ", pre_unmet0: " ++ (KayoCanon.kCanon a10) ++ ", range_decls0: " ++ (KayoCanon.kCanon a19) ++ ", range_on0: " ++ (KayoCanon.kCanon a23) ++ ", raw_start: " ++ (KayoCanon.kCanon a4) ++ ", respelt0: " ++ (KayoCanon.kCanon a7) ++ ", root: " ++ (KayoCanon.kCanon a1) ++ ", sig: " ++ (KayoCanon.kCanon a3) ++ ", sort_hooks0: " ++ (KayoCanon.kCanon a15) ++ ", start: " ++ (KayoCanon.kCanon a5) ++ ", subsorts0: " ++ (KayoCanon.kCanon a20) ++ ", unit_read0: " ++ (KayoCanon.kCanon a13) ++ ", units0: " ++ (KayoCanon.kCanon a11) ++ ", written: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon BaseTheory := ⟨__kayo_canon_BaseTheory⟩
instance : Repr BaseTheory where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Prio (x : Prio) : String :=
  match x with
  | .Known a0 => "ctor(Prio::Known(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Unknown a0 => "ctor(Prio::Unknown(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon Prio := ⟨__kayo_canon_Prio⟩
instance : Repr Prio where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Eqn (x : Eqn) : String :=
  match x with
  | .Eqn a0 a1 a2 a3 a4 => "ctor(Eqn::Eqn(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ "))"
instance : KayoCanon Eqn := ⟨__kayo_canon_Eqn⟩
instance : Repr Eqn where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Rule (x : Rule) : String :=
  match x with
  | .Rule a0 a1 a2 a3 a4 a5 => "ctor(Rule::Rule(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ ", " ++ (KayoCanon.kCanon a5) ++ "))"
instance : KayoCanon Rule := ⟨__kayo_canon_Rule⟩
instance : Repr Rule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Theory (x : Theory) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 => "struct(Theory{anywhere: " ++ (KayoCanon.kCanon a53) ++ ", apart: " ++ (KayoCanon.kCanon a6) ++ ", aside: " ++ (KayoCanon.kCanon a34) ++ ", assumed: " ++ (KayoCanon.kCanon a54) ++ ", cast: " ++ (KayoCanon.kCanon a49) ++ ", cast_scope: " ++ (KayoCanon.kCanon a10) ++ ", claimed: " ++ (KayoCanon.kCanon a31) ++ ", coll_syms: " ++ (KayoCanon.kCanon a5) ++ ", colls: " ++ (KayoCanon.kCanon a4) ++ ", comm_heads: " ++ (KayoCanon.kCanon a13) ++ ", ctor_equated: " ++ (KayoCanon.kCanon a47) ++ ", ctors: " ++ (KayoCanon.kCanon a24) ++ ", eqns: " ++ (KayoCanon.kCanon a28) ++ ", equated: " ++ (KayoCanon.kCanon a44) ++ ", equated_ctors: " ++ (KayoCanon.kCanon a46) ++ ", equated_on: " ++ (KayoCanon.kCanon a45) ++ ", explicit: " ++ (KayoCanon.kCanon a30) ++ ", facts: " ++ (KayoCanon.kCanon a32) ++ ", float_on: " ++ (KayoCanon.kCanon a38) ++ ", fn_marks: " ++ (KayoCanon.kCanon a9) ++ ", funcs: " ++ (KayoCanon.kCanon a1) ++ ", hooks: " ++ (KayoCanon.kCanon a2) ++ ", idems: " ++ (KayoCanon.kCanon a23) ++ ", inj_marks: " ++ (KayoCanon.kCanon a8) ++ ", injective: " ++ (KayoCanon.kCanon a7) ++ ", jw: " ++ (KayoCanon.kCanon a36) ++ ", jw_on: " ++ (KayoCanon.kCanon a40) ++ ", law_bound: " ++ (KayoCanon.kCanon a22) ++ ", law_heads: " ++ (KayoCanon.kCanon a11) ++ ", loose: " ++ (KayoCanon.kCanon a56) ++ ", low_units: " ++ (KayoCanon.kCanon a18) ++ ", make_on: " ++ (KayoCanon.kCanon a42) ++ ", manifold: " ++ (KayoCanon.kCanon a12) ++ ", open_literals: " ++ (KayoCanon.kCanon a39) ++ ", ovl: " ++ (KayoCanon.kCanon a50) ++ ", partial_on: " ++ (KayoCanon.kCanon a43) ++ ", plain_terms: " ++ (KayoCanon.kCanon a48) ++ ", range_decls: " ++ (KayoCanon.kCanon a37) ++ ", range_on: " ++ (KayoCanon.kCanon a41) ++ ", readings: " ++ (KayoCanon.kCanon a29) ++ ", residuals: " ++ (KayoCanon.kCanon a55) ++ ", rules: " ++ (KayoCanon.kCanon a27) ++ ", sentences: " ++ (KayoCanon.kCanon a33) ++ ", shape_clash: " ++ (KayoCanon.kCanon a16) ++ ", sort_hooks: " ++ (KayoCanon.kCanon a3) ++ ", stop: " ++ (KayoCanon.kCanon a51) ++ ", subsorts: " ++ (KayoCanon.kCanon a26) ++ ", syms: " ++ (KayoCanon.kCanon a0) ++ ", total: " ++ (KayoCanon.kCanon a25) ++ ", uncounted: " ++ (KayoCanon.kCanon a15) ++ ", uncounted_terms: " ++ (KayoCanon.kCanon a14) ++ ", unit_ctors: " ++ (KayoCanon.kCanon a21) ++ ", unit_read: " ++ (KayoCanon.kCanon a20) ++ ", unit_void: " ++ (KayoCanon.kCanon a19) ++ ", units: " ++ (KayoCanon.kCanon a17) ++ ", weighed: " ++ (KayoCanon.kCanon a52) ++ ", words: " ++ (KayoCanon.kCanon a35) ++ "})"
instance : KayoCanon Theory := ⟨__kayo_canon_Theory⟩
instance : Repr Theory where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Built (x : Built) : String :=
  match x with
  | .Ready a0 a1 => "ctor(Built::Ready(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Stop a0 => "ctor(Built::Stop(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon Built := ⟨__kayo_canon_Built⟩
instance : Repr Built where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Collected (x : Collected) : String :=
  match x with
  | .Collected a0 a1 a2 a3 a4 a5 => "ctor(Collected::Collected(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ ", " ++ (KayoCanon.kCanon a5) ++ "))"
instance : KayoCanon Collected := ⟨__kayo_canon_Collected⟩
instance : Repr Collected where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Reader (x : Reader) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => "struct(Reader{bare_consts: " ++ (KayoCanon.kCanon a10) ++ ", ctors: " ++ (KayoCanon.kCanon a2) ++ ", funcs: " ++ (KayoCanon.kCanon a1) ++ ", hooks: " ++ (KayoCanon.kCanon a3) ++ ", imp_eqns: " ++ (KayoCanon.kCanon a11) ++ ", injections: " ++ (KayoCanon.kCanon a4) ++ ", live: " ++ (KayoCanon.kCanon a7) ++ ", resolved: " ++ (KayoCanon.kCanon a5) ++ ", sig: " ++ (KayoCanon.kCanon a0) ++ ", singletons: " ++ (KayoCanon.kCanon a12) ++ ", start: " ++ (KayoCanon.kCanon a6) ++ ", steps: " ++ (KayoCanon.kCanon a8) ++ ", valued: " ++ (KayoCanon.kCanon a9) ++ "})"
instance : KayoCanon Reader := ⟨__kayo_canon_Reader⟩
instance : Repr Reader where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Shape (x : Shape) : String :=
  match x with
  | .RuleShape a0 => "ctor(Shape::RuleShape(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .EqnShape a0 a1 => "ctor(Shape::EqnShape(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Known a0 => "ctor(Shape::Known(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Contradiction => "ctor(Shape::Contradiction)"
  | .Unread a0 => "ctor(Shape::Unread(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon Shape := ⟨__kayo_canon_Shape⟩
instance : Repr Shape where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
