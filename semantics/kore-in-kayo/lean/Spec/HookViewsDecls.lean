module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.SignatureDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure JwView where
  json : Bool
  world : Bool
  subst : Bool
  plain_sorts : (KayoSet String)
  valueless : (KayoSet String)
  byid : (KayoMap String String)
  bykw : (KayoMap String String)
  ext_byid : Bool
  ext_kw : Bool
  loose_fn : (KayoSet String)
  ctor_at : (KayoMap String KoreSort)
  injects : Bool
  ctor_sorts : (KayoSet String)
  ctor_poly : Bool
  has_domain : Bool
  casts : (KayoSet String)
  one_inj : Bool
  sc_ok : (KayoSet String)
  sc_binder : (KayoSet String)
  sc_fn : (KayoSet String)
  sc_term : (KayoSet String)
inductive Decl_m10hook_views where
  | Decl : String → (List String) → (List KoreSort) → KoreSort → (List KoreApp) → Bool → Decl_m10hook_views

end KayoSpec
