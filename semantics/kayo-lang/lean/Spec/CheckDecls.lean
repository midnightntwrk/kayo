module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.ElaborateDecls
public import Spec.EvalBaseDecls
public import Spec.HelpersDecls
public import RegexSpec.AstDecls
public import RegexSpec.RegexDecls
public import Spec.TyformsDecls
public import Spec.VerifyDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
structure CheckedRule where
  has_params : Bool
  from_state : (Option String)
  to_states : (List String)
  is_guarded : Bool
  ret_ty : (Option KType)
  param_tys : (List KType)
structure CheckedMachine where
  tps : (KayoMap String (Bool × KType))
  sts : (List String)
  terminals : (KayoSet String)
  rules : (KayoMap String CheckedRule)
  rule_decls : (List KRuleDecl)
  has_emits : Bool
  hooks : (KayoSet String)
structure CheckEnv where
  pending : (KayoMap String Bool)
  recovering : Bool
  any_nat : Bool
  private_items : (KayoMap String Bool)
  type_params : (KayoMap String (List String))
  active_type_params : (KayoSet String)
  nat_bounds : (KayoMap String Int)
  typing : VerifyEnv
  generics : (KayoMap String (List KGenericParam))
  fn_generics : (KayoMap String (List KGenericParam))
  resource_floor : (Option String)
  struct_kinds : (KayoMap String String)
  struct_fields : (KayoMap String (List KFieldDecl))
  enums : (KayoMap String (List String))
  variants : (KayoMap String (List KVariantDecl))
  local_types : (KayoMap String KType)
  bound_vars : (KayoSet String)
  tapes_groups : (KayoMap String (List KTapeDecl))
  seen_tapes_groups : (KayoSet String)
  tokens_groups : (KayoSet String)
  seen_tokens_groups : (KayoSet String)
  tokens_group_names : (KayoMap String (List String))
  tokens_group_decls : (KayoMap String (List KTokenDecl))
  hooks : (KayoSet String)
  effect_ops : (KayoMap String (List (String × ((List KType) × KType))))
  queries : (KayoSet String)
  fns_ret : (KayoMap String KType)
  fn_args : (KayoMap String (List KType))
  generic_fns : (KayoMap String ((List String) × (List KType)))
  declared_machines : (KayoSet String)
  machine_items : (KayoMap String (List KMachineItem))
  machine_decls : (KayoMap String KMachineDecl)
  machine_emits : (KayoMap String String)
  machines : (KayoMap String CheckedMachine)
  fn_calls : (KayoMap String (List String))
  enclosing_fn : String
  infers_nats : Bool
  open_depth : Int
  expected_ty : KType
structure GrammarCheckCtx where
  tok_types : (KayoMap String KType)
  nt_types : (KayoMap String KType)
  nt_params : (KayoMap String (List KType))
structure KChecked where
  prog : KProgram
  env : CheckEnv
inductive MPat where
  | Wild : MPat
  | Ctor : String → (List MPat) → MPat
  | Rec : String → (List (String × MPat)) → MPat
structure ModuleCalls where
  env : CheckEnv
  fns : (KayoMap String KFnDecl)
  machines : (KayoMap String CheckedMachine)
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
inductive SubValShape where
  | Plain : SubValShape
  | Absent : SubValShape
  | Run : SubValShape
  | Sub : String → (List String) → SubValShape
  | OptSub : String → (List String) → SubValShape
  | Tuple : (List SubValShape) → SubValShape
  | OptTuple : (List SubValShape) → SubValShape
  | MapOf : String → SubValShape
  | PoolOf : String → SubValShape
structure V2Decls where
  abis : (KayoMap String ((List KGenericParam) × (List KAbiItem)))
  machines : (KayoMap String KMachineDecl)
  kinds : (KayoSet String)
  variants : (KayoMap String (List String))
  relations : (KayoMap String (List KType))
  rel_flags : (List (String × Bool))
  fns : (KayoMap String ((List KType) × KType))
  groups : (KayoMap String (List KTapeDecl))

end KayoSpec
