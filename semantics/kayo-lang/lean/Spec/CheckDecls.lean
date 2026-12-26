module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.ElaborateDecls
public import Spec.EvalBaseDecls
public import Spec.HelpersDecls
public import RegexSpec.AstDecls
public import RegexSpec.RegexDecls
public import Spec.TyformsDecls
public import Spec.UsefulnessDecls
public import Spec.VerifyDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
structure Place where
  in_world1 : Bool
  in_rule : Bool
  has_emits : Bool
  hooks : (KayoSet String)
structure CheckEnv where
  pending : (KayoMap String Bool)
  place : Place
  private_items : (KayoMap String Bool)
  type_params : (KayoMap String (List String))
  active_type_params : (KayoSet String)
  nat_bounds : (KayoMap String Int)
  typing : VerifyEnv
  generics : (KayoMap String (List KGenericParam))
  fn_generics : (KayoMap String (List KGenericParam))
  struct_fields : (KayoMap String (List KFieldDecl))
  enums : (KayoMap String (List String))
  variants : (KayoMap String (List KVariantDecl))
  bound_vars : (KayoSet String)
  tapes_groups : (KayoMap String (List KTapeDecl))
  seen_tapes_groups : (KayoSet String)
  tokens_groups : (KayoSet String)
  seen_tokens_groups : (KayoSet String)
  tokens_group_names : (KayoMap String (List String))
  tokens_group_decls : (KayoMap String (List KTokenDecl))
  hooks : (KayoSet String)
  queries : (KayoSet String)
  declared_machines : (KayoSet String)
  machine_items : (KayoMap String (List KMachineItem))
  machine_decls : (KayoMap String KMachineDecl)
structure KChecked where
  prog : KProgram
  env : CheckEnv
structure ModuleCalls where
  env : CheckEnv
  items : (KayoMap String KTopItem)
  calls : (List ElabCall)
  imports : (KayoMap String String)
structure NamedConst where
  value : (Option Int)
  «private» : Bool
  foreign : Bool
structure NatForm_m5check where
  constant : Int
  terms : (List (String × Int))
structure NatScope where
  consts : (KayoMap String NamedConst)
  types : (KayoMap String (List KGenericParam))
  machine_states : (KayoMap String (List String))
  fns : (KayoMap String (List KGenericParam))
  private_ref : (Option String)
  leaky : (KayoSet String)
structure V2Decls where
  abis : (KayoMap String ((List KGenericParam) × (List KAbiItem)))
  effects : (KayoMap String ((List KGenericParam) × (List KAbiItem)))
  machines : (KayoMap String KMachineDecl)
  kinds : (KayoSet String)
  variants : (KayoMap String (List String))
  relations : (KayoMap String (List KType))
  rel_flags : (List (String × Bool))
  fns : (KayoMap String ((List KType) × KType))
  groups : (KayoMap String (List KTapeDecl))

end KayoSpec
