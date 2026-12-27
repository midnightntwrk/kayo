module
public import Spec.HookViewsDecls
public import Spec.PrettyCanon
public import Spec.SignatureCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_JwView (x : JwView) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => "struct(JwView{byid: " ++ (KayoCanon.kCanon a5) ++ ", bykw: " ++ (KayoCanon.kCanon a6) ++ ", casts: " ++ (KayoCanon.kCanon a15) ++ ", ctor_at: " ++ (KayoCanon.kCanon a10) ++ ", ctor_poly: " ++ (KayoCanon.kCanon a13) ++ ", ctor_sorts: " ++ (KayoCanon.kCanon a12) ++ ", ext_byid: " ++ (KayoCanon.kCanon a7) ++ ", ext_kw: " ++ (KayoCanon.kCanon a8) ++ ", has_domain: " ++ (KayoCanon.kCanon a14) ++ ", injects: " ++ (KayoCanon.kCanon a11) ++ ", json: " ++ (KayoCanon.kCanon a0) ++ ", loose_fn: " ++ (KayoCanon.kCanon a9) ++ ", one_inj: " ++ (KayoCanon.kCanon a16) ++ ", plain_sorts: " ++ (KayoCanon.kCanon a3) ++ ", sc_binder: " ++ (KayoCanon.kCanon a18) ++ ", sc_fn: " ++ (KayoCanon.kCanon a19) ++ ", sc_ok: " ++ (KayoCanon.kCanon a17) ++ ", sc_term: " ++ (KayoCanon.kCanon a20) ++ ", subst: " ++ (KayoCanon.kCanon a2) ++ ", valueless: " ++ (KayoCanon.kCanon a4) ++ ", world: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon JwView := ⟨__kayo_canon_JwView⟩
instance : Repr JwView where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Decl_m10hook_views (x : Decl_m10hook_views) : String :=
  match x with
  | .Decl a0 a1 a2 a3 a4 a5 => "ctor(Decl_m10hook_views::Decl(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ ", " ++ (KayoCanon.kCanon a5) ++ "))"
instance : KayoCanon Decl_m10hook_views := ⟨__kayo_canon_Decl_m10hook_views⟩
instance : Repr Decl_m10hook_views where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
