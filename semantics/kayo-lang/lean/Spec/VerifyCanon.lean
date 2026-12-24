module
public import Spec.VerifyDecls
public import Spec.AstCanon
public import Spec.HelpersCanon
public import Spec.TyformsCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_AbiSig (x : AbiSig) : String :=
  match x with
  | .mk a0 a1 => "struct(AbiSig{" ++ String.intercalate ", " [("generics: " ++ (KayoCanon.kCanon a0)), ("items: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon AbiSig := ⟨__kayo_canon_AbiSig⟩
instance : Repr AbiSig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_BuiltinSig (x : BuiltinSig) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(BuiltinSig{" ++ String.intercalate ", " [("params: " ++ (KayoCanon.kCanon a1)), ("ret: " ++ (KayoCanon.kCanon a2)), ("vars: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon BuiltinSig := ⟨__kayo_canon_BuiltinSig⟩
instance : Repr BuiltinSig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FnSig (x : FnSig) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(FnSig{" ++ String.intercalate ", " [("generics: " ++ (KayoCanon.kCanon a0)), ("is_fn: " ++ (KayoCanon.kCanon a3)), ("params: " ++ (KayoCanon.kCanon a1)), ("ret: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon FnSig := ⟨__kayo_canon_FnSig⟩
instance : Repr FnSig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_HostSig (x : HostSig) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(HostSig{" ++ String.intercalate ", " [("abi: " ++ (KayoCanon.kCanon a0)), ("effects: " ++ (KayoCanon.kCanon a1)), ("live: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon HostSig := ⟨__kayo_canon_HostSig⟩
instance : Repr HostSig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RuleSig (x : RuleSig) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(RuleSig{" ++ String.intercalate ", " [("from: " ++ (KayoCanon.kCanon a4)), ("guarded: " ++ (KayoCanon.kCanon a2)), ("out: " ++ (KayoCanon.kCanon a1)), ("params: " ++ (KayoCanon.kCanon a0)), ("takes_input: " ++ (KayoCanon.kCanon a3)), ("to: " ++ (KayoCanon.kCanon a5))] ++ "})"
instance : KayoCanon RuleSig := ⟨__kayo_canon_RuleSig⟩
instance : Repr RuleSig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_VerifyEnv (x : VerifyEnv) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => "struct(VerifyEnv{" ++ String.intercalate ", " [("abis: " ++ (KayoCanon.kCanon a11)), ("bounds: " ++ (KayoCanon.kCanon a1)), ("callback_ret: " ++ (KayoCanon.kCanon a18)), ("effect_scope: " ++ (KayoCanon.kCanon a16)), ("events: " ++ (KayoCanon.kCanon a13)), ("fn_ret: " ++ (KayoCanon.kCanon a17)), ("fns: " ++ (KayoCanon.kCanon a5)), ("generics: " ++ (KayoCanon.kCanon a2)), ("hosts: " ++ (KayoCanon.kCanon a10)), ("in_rule: " ++ (KayoCanon.kCanon a19)), ("machine: " ++ (KayoCanon.kCanon a20)), ("machine_states: " ++ (KayoCanon.kCanon a9)), ("machines: " ++ (KayoCanon.kCanon a7)), ("ops: " ++ (KayoCanon.kCanon a6)), ("param_abis: " ++ (KayoCanon.kCanon a12)), ("rules: " ++ (KayoCanon.kCanon a8)), ("structs: " ++ (KayoCanon.kCanon a3)), ("tapes_groups: " ++ (KayoCanon.kCanon a14)), ("tokens_groups: " ++ (KayoCanon.kCanon a15)), ("variants: " ++ (KayoCanon.kCanon a4)), ("vars: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon VerifyEnv := ⟨__kayo_canon_VerifyEnv⟩
instance : Repr VerifyEnv where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FnParts (x : FnParts) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 => "struct(FnParts{" ++ String.intercalate ", " [("attrs: " ++ (KayoCanon.kCanon a2)), ("body: " ++ (KayoCanon.kCanon a8)), ("generics: " ++ (KayoCanon.kCanon a4)), ("guard: " ++ (KayoCanon.kCanon a7)), ("name: " ++ (KayoCanon.kCanon a3)), ("params: " ++ (KayoCanon.kCanon a5)), ("partiality: " ++ (KayoCanon.kCanon a0)), ("ret: " ++ (KayoCanon.kCanon a6)), ("transparency: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon FnParts := ⟨__kayo_canon_FnParts⟩
instance : Repr FnParts where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_GrammarSigs (x : GrammarSigs) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(GrammarSigs{" ++ String.intercalate ", " [("nts: " ++ (KayoCanon.kCanon a1)), ("params: " ++ (KayoCanon.kCanon a2)), ("toks: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon GrammarSigs := ⟨__kayo_canon_GrammarSigs⟩
instance : Repr GrammarSigs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Payload (x : Payload) : String :=
  match x with
  | .Tuple a0 => "ctor(Payload::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Record a0 => "ctor(Payload::Record(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Payload := ⟨__kayo_canon_Payload⟩
instance : Repr Payload where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
