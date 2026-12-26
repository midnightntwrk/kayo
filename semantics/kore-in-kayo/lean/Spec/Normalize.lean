module
public import Spec.Types
public import Spec.Ast
public import Spec.Pretty
public import Spec.Signature

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] section
inductive kayo_empty_chainIn where
  | call_empty_chain (p : KorePattern)
inductive kayo_empty_chainOut where
  | ret_empty_chain : Bool → kayo_empty_chainOut
abbrev __kayo_req_empty_chain {ε : Type} (p : KorePattern) : KayoBody kayo_empty_chainIn kayo_empty_chainOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_empty_chain p)) fun
    | .ret_empty_chain v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_empty_chain (p : KorePattern) : KayoBody kayo_empty_chainIn kayo_empty_chainOut Empty Bool :=
  (match p with | (KorePattern.LeftAssoc (KoreApp.App _ _ [])) => (pure true) | (KorePattern.RightAssoc (KoreApp.App _ _ [])) => (pure true) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc c => (if acc then pure true else ((__kayo_req_empty_chain c)))) __k_fi_1))
def kayo_empty_chain_body : kayo_empty_chainIn → KayoBody kayo_empty_chainIn kayo_empty_chainOut Empty kayo_empty_chainOut
  | .call_empty_chain p => do let v ← __kayo_body_empty_chain p; pure (.ret_empty_chain v)
def kayo_empty_chain_step (r : kayo_empty_chainIn → Outcome kayo_empty_chainOut) (s : kayo_empty_chainIn) := (kayo_empty_chain_body s).run r
theorem kayo_empty_chain_fuel_mono : FuelMono (runFuel kayo_empty_chain_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_empty_chain_body)
def __kayo_fn_empty_chain_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_empty_chain_step fuel (.call_empty_chain p) with
  | .ret_empty_chain v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_empty_chain := @__kayo_fn_empty_chain_fuel
def __kayo_fn_empty_chain (p : KorePattern) : Outcome Bool := __kayo_fn_empty_chain_fuel defaultFuel p
end
@[expose] def __kayo_fn_app_empty_chain (a : KoreApp) : Outcome Bool :=
  ((KayoBody.lift (__kayo_fn_empty_chain (KorePattern.App a))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_sentence_empty_chain (s : KoreSentence) : Outcome Bool :=
  ((match s with | (KoreSentence.AliasDecl _ _ _ l p _) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_app_empty_chain l)); if __k_sc_0 then pure true else (KayoBody.lift (__kayo_fn_empty_chain p))) | (KoreSentence.Axiom _ p _) => (KayoBody.lift (__kayo_fn_empty_chain p)) | (KoreSentence.Claim _ p _) => (KayoBody.lift (__kayo_fn_empty_chain p)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_definition_empty_chain (mods : (List KoreModule)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc m => (if acc then pure true else (match m with | (KoreModule.Module _ ss _) => (do let __k_fl_2 ← (pure ss); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun a s => (if a then pure true else (KayoBody.lift (__kayo_fn_sentence_empty_chain s)))) __k_fi_3)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_chain_rightIn where
  | call_chain_right (f : String) (ss : (List KoreSort)) (ps : (List KorePattern))
inductive kayo_chain_rightOut where
  | ret_chain_right : KorePattern → kayo_chain_rightOut
abbrev __kayo_req_chain_right {ε : Type} (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) : KayoBody kayo_chain_rightIn kayo_chain_rightOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_chain_right f ss ps)) fun
    | .ret_chain_right v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_chain_right (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) : KayoBody kayo_chain_rightIn kayo_chain_rightOut Empty KorePattern :=
  (match ps with | [] => (pure (KorePattern.App (KoreApp.App f ss ([] : List KorePattern)))) | [p] => (pure p) | (p :: rest) => (do let __k_ca_2 ← (do let __k_ca_1 ← (do let __k_el_0 ← ((__kayo_req_chain_right f ss rest)); pure [p, __k_el_0]); pure (KoreApp.App f ss __k_ca_1)); pure (KorePattern.App __k_ca_2)))
def kayo_chain_right_body : kayo_chain_rightIn → KayoBody kayo_chain_rightIn kayo_chain_rightOut Empty kayo_chain_rightOut
  | .call_chain_right f ss ps => do let v ← __kayo_body_chain_right f ss ps; pure (.ret_chain_right v)
def kayo_chain_right_step (r : kayo_chain_rightIn → Outcome kayo_chain_rightOut) (s : kayo_chain_rightIn) := (kayo_chain_right_body s).run r
theorem kayo_chain_right_fuel_mono : FuelMono (runFuel kayo_chain_right_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_chain_right_body)
def __kayo_fn_chain_right_fuel (fuel : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) : Outcome KorePattern := do
  match ← runFuel kayo_chain_right_step fuel (.call_chain_right f ss ps) with
  | .ret_chain_right v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_chain_right := @__kayo_fn_chain_right_fuel
def __kayo_fn_chain_right (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) : Outcome KorePattern := __kayo_fn_chain_right_fuel defaultFuel f ss ps
end
@[expose] def __kayo_fn_assoc (leftward : Bool) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) : Outcome KorePattern :=
  ((match ps with | [] => (pure (KorePattern.App (KoreApp.App f ss ([] : List KorePattern)))) | (x :: xs) => (if leftward then (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure x); __k_fl_0.foldlM (fun acc y => (pure (KorePattern.App (KoreApp.App f ss [acc, y])))) __k_fi_1) else (KayoBody.lift (__kayo_fn_chain_right f ss ps)))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_chain_junctionIn where
  | call_chain_junction (conj : Bool) (s : KoreSort) (ps : (List KorePattern))
inductive kayo_chain_junctionOut where
  | ret_chain_junction : KorePattern → kayo_chain_junctionOut
abbrev __kayo_req_chain_junction {ε : Type} (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) : KayoBody kayo_chain_junctionIn kayo_chain_junctionOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_chain_junction conj s ps)) fun
    | .ret_chain_junction v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_chain_junction (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) : KayoBody kayo_chain_junctionIn kayo_chain_junctionOut Empty KorePattern :=
  (match ps with | [] => (if conj then (pure (KorePattern.Top s)) else (pure (KorePattern.Bottom s))) | [p] => (pure p) | (p :: rest) => (if conj then (do let __k_ca_1 ← (do let __k_el_0 ← ((__kayo_req_chain_junction conj s rest)); pure [p, __k_el_0]); pure (KorePattern.And s __k_ca_1)) else (do let __k_ca_3 ← (do let __k_el_2 ← ((__kayo_req_chain_junction conj s rest)); pure [p, __k_el_2]); pure (KorePattern.Or s __k_ca_3))))
def kayo_chain_junction_body : kayo_chain_junctionIn → KayoBody kayo_chain_junctionIn kayo_chain_junctionOut Empty kayo_chain_junctionOut
  | .call_chain_junction conj s ps => do let v ← __kayo_body_chain_junction conj s ps; pure (.ret_chain_junction v)
def kayo_chain_junction_step (r : kayo_chain_junctionIn → Outcome kayo_chain_junctionOut) (s : kayo_chain_junctionIn) := (kayo_chain_junction_body s).run r
theorem kayo_chain_junction_fuel_mono : FuelMono (runFuel kayo_chain_junction_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_chain_junction_body)
def __kayo_fn_chain_junction_fuel (fuel : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) : Outcome KorePattern := do
  match ← runFuel kayo_chain_junction_step fuel (.call_chain_junction conj s ps) with
  | .ret_chain_junction v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_chain_junction := @__kayo_fn_chain_junction_fuel
def __kayo_fn_chain_junction (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) : Outcome KorePattern := __kayo_fn_chain_junction_fuel defaultFuel conj s ps
end
@[expose] def __kayo_fn_junction (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) : Outcome KorePattern :=
  ((do let __k_lv_0 ← (if conj then (pure (KorePattern.Top s)) else (pure (KorePattern.Bottom s))); (let unit := __k_lv_0; (match ps with | [] => (pure unit) | [p] => (if conj then (pure (KorePattern.And s [p, unit])) else (pure (KorePattern.Or s [p, unit]))) | _ => (KayoBody.lift (__kayo_fn_chain_junction conj s ps))))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_norm_appIn where
  | call_norm_app (a : KoreApp)
  | call_norm_pat (p : KorePattern)
inductive kayo_norm_appOut where
  | ret_norm_app : KoreApp → kayo_norm_appOut
  | ret_norm_pat : KorePattern → kayo_norm_appOut
abbrev __kayo_req_norm_app {ε : Type} (a : KoreApp) : KayoBody kayo_norm_appIn kayo_norm_appOut ε KoreApp :=
  KayoBody.bind (KayoBody.request (.call_norm_app a)) fun
    | .ret_norm_app v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_norm_pat {ε : Type} (p : KorePattern) : KayoBody kayo_norm_appIn kayo_norm_appOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_norm_pat p)) fun
    | .ret_norm_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_norm_app (a : KoreApp) : KayoBody kayo_norm_appIn kayo_norm_appOut Empty KoreApp :=
  (match a with | (KoreApp.App f ss ps) => (do let __k_ca_4 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_norm_pat p)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (KoreApp.App f ss __k_ca_4)))
def __kayo_body_norm_pat (p : KorePattern) : KayoBody kayo_norm_appIn kayo_norm_appOut Empty KorePattern :=
  (match p with | (KorePattern.ElemVar _) => (pure p) | (KorePattern.SetVar _) => (pure p) | (KorePattern.App a) => (do let __k_ca_0 ← ((__kayo_req_norm_app a)); pure (KorePattern.App __k_ca_0)) | (KorePattern.StrLit s) => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_print_lit s)); pure (KorePattern.StrLit __k_ca_1)) | (KorePattern.Top _) => (pure p) | (KorePattern.Bottom _) => (pure p) | (KorePattern.Not s x) => (do let __k_ca_2 ← ((__kayo_req_norm_pat x)); pure (KorePattern.Not s __k_ca_2)) | (KorePattern.And s xs) => (do let __k_arg_7 ← (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure ([] : List KorePattern)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_6 ← ((__kayo_req_norm_pat x)); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_4); KayoBody.lift (__kayo_fn_junction true s __k_arg_7)) | (KorePattern.Or s xs) => (do let __k_arg_12 ← (do let __k_fl_8 ← (pure xs); let __k_fi_9 ← (pure ([] : List KorePattern)); __k_fl_8.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_11 ← ((__kayo_req_norm_pat x)); pure (__fold_acc_2 ++ [__k_e_11])))) __k_fi_9); KayoBody.lift (__kayo_fn_junction false s __k_arg_12)) | (KorePattern.Implies s x y) => (do let __k_ca_13 ← ((__kayo_req_norm_pat x)); let __k_ca_14 ← ((__kayo_req_norm_pat y)); pure (KorePattern.Implies s __k_ca_13 __k_ca_14)) | (KorePattern.Iff s x y) => (do let __k_ca_15 ← ((__kayo_req_norm_pat x)); let __k_ca_16 ← ((__kayo_req_norm_pat y)); pure (KorePattern.Iff s __k_ca_15 __k_ca_16)) | (KorePattern.Exists s v x) => (do let __k_ca_17 ← ((__kayo_req_norm_pat x)); pure (KorePattern.Exists s v __k_ca_17)) | (KorePattern.Forall s v x) => (do let __k_ca_18 ← ((__kayo_req_norm_pat x)); pure (KorePattern.Forall s v __k_ca_18)) | (KorePattern.Mu v x) => (do let __k_ca_19 ← ((__kayo_req_norm_pat x)); pure (KorePattern.Mu v __k_ca_19)) | (KorePattern.Nu v x) => (do let __k_ca_20 ← ((__kayo_req_norm_pat x)); pure (KorePattern.Nu v __k_ca_20)) | (KorePattern.Ceil a r x) => (do let __k_ca_21 ← ((__kayo_req_norm_pat x)); pure (KorePattern.Ceil a r __k_ca_21)) | (KorePattern.Floor a r x) => (do let __k_ca_22 ← ((__kayo_req_norm_pat x)); pure (KorePattern.Floor a r __k_ca_22)) | (KorePattern.Equals a r x y) => (do let __k_ca_23 ← ((__kayo_req_norm_pat x)); let __k_ca_24 ← ((__kayo_req_norm_pat y)); pure (KorePattern.Equals a r __k_ca_23 __k_ca_24)) | (KorePattern.In a r x y) => (do let __k_ca_25 ← ((__kayo_req_norm_pat x)); let __k_ca_26 ← ((__kayo_req_norm_pat y)); pure (KorePattern.In a r __k_ca_25 __k_ca_26)) | (KorePattern.Next s x) => (do let __k_ca_27 ← ((__kayo_req_norm_pat x)); pure (KorePattern.Next s __k_ca_27)) | (KorePattern.Rewrites s x y) => (do let __k_ca_28 ← ((__kayo_req_norm_pat x)); let __k_ca_29 ← ((__kayo_req_norm_pat y)); pure (KorePattern.Rewrites s __k_ca_28 __k_ca_29)) | (KorePattern.Dv s v) => (do let __k_ca_30 ← (KayoBody.lift (__kayo_fn_print_lit v)); pure (KorePattern.Dv s __k_ca_30)) | (KorePattern.LeftAssoc (KoreApp.App f ss ps)) => (do let __k_arg_35 ← (do let __k_fl_31 ← (pure ps); let __k_fi_32 ← (pure ([] : List KorePattern)); __k_fl_31.foldlM (fun __fold_acc_4 __fold_el_5 => (let x := __fold_el_5; (do let __k_e_34 ← ((__kayo_req_norm_pat x)); pure (__fold_acc_4 ++ [__k_e_34])))) __k_fi_32); KayoBody.lift (__kayo_fn_assoc true f ss __k_arg_35)) | (KorePattern.RightAssoc (KoreApp.App f ss ps)) => (do let __k_arg_40 ← (do let __k_fl_36 ← (pure ps); let __k_fi_37 ← (pure ([] : List KorePattern)); __k_fl_36.foldlM (fun __fold_acc_6 __fold_el_7 => (let x := __fold_el_7; (do let __k_e_39 ← ((__kayo_req_norm_pat x)); pure (__fold_acc_6 ++ [__k_e_39])))) __k_fi_37); KayoBody.lift (__kayo_fn_assoc false f ss __k_arg_40)))
def kayo_norm_app_body : kayo_norm_appIn → KayoBody kayo_norm_appIn kayo_norm_appOut Empty kayo_norm_appOut
  | .call_norm_app a => do let v ← __kayo_body_norm_app a; pure (.ret_norm_app v)
  | .call_norm_pat p => do let v ← __kayo_body_norm_pat p; pure (.ret_norm_pat v)
def kayo_norm_app_step (r : kayo_norm_appIn → Outcome kayo_norm_appOut) (s : kayo_norm_appIn) := (kayo_norm_app_body s).run r
theorem kayo_norm_app_fuel_mono : FuelMono (runFuel kayo_norm_app_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_norm_app_body)
theorem kayo_norm_app_step_eq (__r : kayo_norm_appIn → Outcome kayo_norm_appOut) (a : KoreApp) :
    kayo_norm_app_step __r (.call_norm_app a) =
      KayoProg.run (do let v ← __kayo_body_norm_app a; pure (.ret_norm_app v)) __r := rfl
abbrev kayo_norm_patIn := kayo_norm_appIn
abbrev kayo_norm_patOut := kayo_norm_appOut
abbrev kayo_norm_pat_step := kayo_norm_app_step
theorem kayo_norm_pat_fuel_mono : FuelMono (runFuel kayo_norm_pat_step) := kayo_norm_app_fuel_mono
theorem kayo_norm_pat_step_eq (__r : kayo_norm_appIn → Outcome kayo_norm_appOut) (p : KorePattern) :
    kayo_norm_pat_step __r (.call_norm_pat p) =
      KayoProg.run (do let v ← __kayo_body_norm_pat p; pure (.ret_norm_pat v)) __r := rfl
def __kayo_fn_norm_app_fuel (fuel : Nat) (a : KoreApp) : Outcome KoreApp := do
  match ← runFuel kayo_norm_app_step fuel (.call_norm_app a) with
  | .ret_norm_app v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_norm_app := @__kayo_fn_norm_app_fuel
def __kayo_fn_norm_app (a : KoreApp) : Outcome KoreApp := __kayo_fn_norm_app_fuel defaultFuel a
def __kayo_fn_norm_pat_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_norm_app_step fuel (.call_norm_pat p) with
  | .ret_norm_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_norm_pat := @__kayo_fn_norm_pat_fuel
def __kayo_fn_norm_pat (p : KorePattern) : Outcome KorePattern := __kayo_fn_norm_pat_fuel defaultFuel p
end
@[expose] def __kayo_fn_norm_attrs (attrs : (List KoreApp)) : Outcome (List KoreApp) :=
  ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure ([] : List KoreApp)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_e_3 ← (KayoBody.lift (__kayo_fn_norm_app a)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) : KayoBody Unit Unit Empty (List KoreApp)).run (fun _ => .timeout)
@[expose] def __kayo_fn_norm_sentence (s : KoreSentence) : Outcome KoreSentence :=
  ((match s with | (KoreSentence.Import n attrs) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_norm_attrs attrs)); pure (KoreSentence.Import n __k_ca_0)) | (KoreSentence.SortDecl n vs attrs) => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_norm_attrs attrs)); pure (KoreSentence.SortDecl n vs __k_ca_1)) | (KoreSentence.HookedSortDecl n vs attrs) => (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_norm_attrs attrs)); pure (KoreSentence.HookedSortDecl n vs __k_ca_2)) | (KoreSentence.SymbolDecl h args r attrs) => (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_norm_attrs attrs)); pure (KoreSentence.SymbolDecl h args r __k_ca_3)) | (KoreSentence.HookedSymbolDecl h args r attrs) => (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_norm_attrs attrs)); pure (KoreSentence.HookedSymbolDecl h args r __k_ca_4)) | (KoreSentence.AliasDecl h args r l p attrs) => (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_norm_app l)); let __k_ca_6 ← (KayoBody.lift (__kayo_fn_norm_pat p)); let __k_ca_7 ← (KayoBody.lift (__kayo_fn_norm_attrs attrs)); pure (KoreSentence.AliasDecl h args r __k_ca_5 __k_ca_6 __k_ca_7)) | (KoreSentence.Axiom vs p attrs) => (do let __k_ca_8 ← (KayoBody.lift (__kayo_fn_norm_pat p)); let __k_ca_9 ← (KayoBody.lift (__kayo_fn_norm_attrs attrs)); pure (KoreSentence.Axiom vs __k_ca_8 __k_ca_9)) | (KoreSentence.Claim vs p attrs) => (do let __k_ca_10 ← (KayoBody.lift (__kayo_fn_norm_pat p)); let __k_ca_11 ← (KayoBody.lift (__kayo_fn_norm_attrs attrs)); pure (KoreSentence.Claim vs __k_ca_10 __k_ca_11))) : KayoBody Unit Unit Empty KoreSentence).run (fun _ => .timeout)
@[expose] section
inductive kayo_norm_sentencesIn where
  | call_norm_sentences (ss : (List KoreSentence)) (__prev : Option Int)
inductive kayo_norm_sentencesOut where
  | ret_norm_sentences : (List KoreSentence) → kayo_norm_sentencesOut
abbrev __kayo_req_norm_sentences {ε : Type} (ss : (List KoreSentence)) (__prev : Option Int) : KayoBody kayo_norm_sentencesIn kayo_norm_sentencesOut ε (List KoreSentence) :=
  KayoBody.bind (KayoBody.request (.call_norm_sentences ss __prev)) fun
    | .ret_norm_sentences v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_norm_sentences (ss : (List KoreSentence)) (__prev : Option Int) : KayoBody kayo_norm_sentencesIn kayo_norm_sentencesOut Empty (List KoreSentence) :=
  (do let __raw ← (pure (UInt64.ofNat (ss).length)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (let n := (UInt64.ofNat (ss).length); (if (decide (n <= (8 : UInt64))) then (do let __k_fl_1 ← (pure ss); let __k_fi_2 ← (pure ([] : List KoreSentence)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_e_4 ← (KayoBody.lift (__kayo_fn_norm_sentence s)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_2) else (do let __k_a_7 ← (do let __k_arg_6 ← (do let __k_n_5 ← (KayoLift.kLift (KayoInt.kDiv n (2 : UInt64))); pure (kayoListTake ss __k_n_5)); (__kayo_req_norm_sentences __k_arg_6 (Option.some __dec))); let __k_b_10 ← (do let __k_arg_9 ← (do let __k_n_8 ← (KayoLift.kLift (KayoInt.kDiv n (2 : UInt64))); pure (kayoListDrop ss __k_n_8)); (__kayo_req_norm_sentences __k_arg_9 (Option.some __dec))); pure (__k_a_7 ++ __k_b_10))))))
def kayo_norm_sentences_body : kayo_norm_sentencesIn → KayoBody kayo_norm_sentencesIn kayo_norm_sentencesOut Empty kayo_norm_sentencesOut
  | .call_norm_sentences ss __prev => do let v ← __kayo_body_norm_sentences ss __prev; pure (.ret_norm_sentences v)
def kayo_norm_sentences_step (r : kayo_norm_sentencesIn → Outcome kayo_norm_sentencesOut) (s : kayo_norm_sentencesIn) := (kayo_norm_sentences_body s).run r
theorem kayo_norm_sentences_fuel_mono : FuelMono (runFuel kayo_norm_sentences_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_norm_sentences_body)
def __kayo_worker_norm_sentences (fuel : Nat) (ss : (List KoreSentence)) (__prev : Option Int) : Outcome (List KoreSentence) := do
  match ← runFuel kayo_norm_sentences_step fuel (.call_norm_sentences ss __prev) with
  | .ret_norm_sentences v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_fn_norm_sentences_fuel (fuel : Nat) (ss : (List KoreSentence)) : Outcome (List KoreSentence) := __kayo_worker_norm_sentences fuel ss Option.none
def __kayo_fn_norm_sentences (ss : (List KoreSentence)) : Outcome (List KoreSentence) := __kayo_fn_norm_sentences_fuel defaultFuel ss
end
@[expose] def __kayo_fn_norm_modules (mods : (List KoreModule)) : Outcome (List KoreModule) :=
  ((do let __k_fl_0 ← (pure mods); let __k_fi_1 ← (pure ([] : List KoreModule)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let m := __fold_el_1; (do let __k_e_5 ← (match m with | (KoreModule.Module n ss attrs) => (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_norm_sentences ss)); let __k_ca_4 ← (KayoBody.lift (__kayo_fn_norm_attrs attrs)); pure (KoreModule.Module n __k_ca_3 __k_ca_4))); pure (__fold_acc_0 ++ [__k_e_5])))) __k_fi_1) : KayoBody Unit Unit Empty (List KoreModule)).run (fun _ => .timeout)

theorem chain_junction_raw_succ (__k : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) :
    runFuel kayo_chain_junction_step (__k + 1) (.call_chain_junction conj s ps) =
      tagOutcome kayo_chain_junctionOut.ret_chain_junction (KayoProg.run (__kayo_body_chain_junction conj s ps) (runFuel kayo_chain_junction_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_chain_junction conj s ps) (runFuel kayo_chain_junction_step __k) kayo_chain_junctionOut.ret_chain_junction

theorem chain_junction_succ (__k : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) :
    __kayo_fn_chain_junction_fuel (__k + 1) conj s ps = KayoProg.run (__kayo_body_chain_junction conj s ps) (runFuel kayo_chain_junction_step __k) := by
  unfold __kayo_fn_chain_junction_fuel
  rw [chain_junction_raw_succ]
  cases KayoProg.run (__kayo_body_chain_junction conj s ps) (runFuel kayo_chain_junction_step __k) <;> rfl

theorem chain_junction_dispatch (__k : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) :
    runFuel kayo_chain_junction_step __k (.call_chain_junction conj s ps) = tagOutcome kayo_chain_junctionOut.ret_chain_junction (__kayo_fn_chain_junction_fuel __k conj s ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [chain_junction_raw_succ, chain_junction_succ]

theorem chain_junction_request_eval {ε : Type} (__k : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_chain_junction (ε := ε) conj s ps) (runFuel kayo_chain_junction_step __k) =
      match __kayo_fn_chain_junction_fuel __k conj s ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_chain_junction KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, chain_junction_dispatch]
  cases __kayo_fn_chain_junction_fuel __k conj s ps <;> rfl

theorem chain_junction_request_run (__k : Nat) (conj : Bool) (s : KoreSort) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_chain_junction (ε := Empty) conj s ps) (runFuel kayo_chain_junction_step __k) = __kayo_fn_chain_junction_fuel __k conj s ps := by
  unfold KayoProg.run
  rw [chain_junction_request_eval]
  cases __kayo_fn_chain_junction_fuel __k conj s ps <;> rfl

theorem chain_right_raw_succ (__k : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    runFuel kayo_chain_right_step (__k + 1) (.call_chain_right f ss ps) =
      tagOutcome kayo_chain_rightOut.ret_chain_right (KayoProg.run (__kayo_body_chain_right f ss ps) (runFuel kayo_chain_right_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_chain_right f ss ps) (runFuel kayo_chain_right_step __k) kayo_chain_rightOut.ret_chain_right

theorem chain_right_succ (__k : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    __kayo_fn_chain_right_fuel (__k + 1) f ss ps = KayoProg.run (__kayo_body_chain_right f ss ps) (runFuel kayo_chain_right_step __k) := by
  unfold __kayo_fn_chain_right_fuel
  rw [chain_right_raw_succ]
  cases KayoProg.run (__kayo_body_chain_right f ss ps) (runFuel kayo_chain_right_step __k) <;> rfl

theorem chain_right_dispatch (__k : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    runFuel kayo_chain_right_step __k (.call_chain_right f ss ps) = tagOutcome kayo_chain_rightOut.ret_chain_right (__kayo_fn_chain_right_fuel __k f ss ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [chain_right_raw_succ, chain_right_succ]

theorem chain_right_request_eval {ε : Type} (__k : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_chain_right (ε := ε) f ss ps) (runFuel kayo_chain_right_step __k) =
      match __kayo_fn_chain_right_fuel __k f ss ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_chain_right KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, chain_right_dispatch]
  cases __kayo_fn_chain_right_fuel __k f ss ps <;> rfl

theorem chain_right_request_run (__k : Nat) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_chain_right (ε := Empty) f ss ps) (runFuel kayo_chain_right_step __k) = __kayo_fn_chain_right_fuel __k f ss ps := by
  unfold KayoProg.run
  rw [chain_right_request_eval]
  cases __kayo_fn_chain_right_fuel __k f ss ps <;> rfl

theorem norm_app_raw_succ (__k : Nat) (a : KoreApp) :
    runFuel kayo_norm_app_step (__k + 1) (.call_norm_app a) =
      tagOutcome kayo_norm_appOut.ret_norm_app (KayoProg.run (__kayo_body_norm_app a) (runFuel kayo_norm_app_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_norm_app a) (runFuel kayo_norm_app_step __k) kayo_norm_appOut.ret_norm_app

theorem norm_app_succ (__k : Nat) (a : KoreApp) :
    __kayo_fn_norm_app_fuel (__k + 1) a = KayoProg.run (__kayo_body_norm_app a) (runFuel kayo_norm_app_step __k) := by
  unfold __kayo_fn_norm_app_fuel
  rw [norm_app_raw_succ]
  cases KayoProg.run (__kayo_body_norm_app a) (runFuel kayo_norm_app_step __k) <;> rfl

theorem norm_app_dispatch (__k : Nat) (a : KoreApp) :
    runFuel kayo_norm_app_step __k (.call_norm_app a) = tagOutcome kayo_norm_appOut.ret_norm_app (__kayo_fn_norm_app_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [norm_app_raw_succ, norm_app_succ]

theorem norm_app_request_eval {ε : Type} (__k : Nat) (a : KoreApp) :
    KayoProg.eval (__kayo_req_norm_app (ε := ε) a) (runFuel kayo_norm_app_step __k) =
      match __kayo_fn_norm_app_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_norm_app KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, norm_app_dispatch]
  cases __kayo_fn_norm_app_fuel __k a <;> rfl

theorem norm_app_request_run (__k : Nat) (a : KoreApp) :
    KayoProg.run (__kayo_req_norm_app (ε := Empty) a) (runFuel kayo_norm_app_step __k) = __kayo_fn_norm_app_fuel __k a := by
  unfold KayoProg.run
  rw [norm_app_request_eval]
  cases __kayo_fn_norm_app_fuel __k a <;> rfl

theorem norm_pat_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_norm_app_step (__k + 1) (.call_norm_pat p) =
      tagOutcome kayo_norm_appOut.ret_norm_pat (KayoProg.run (__kayo_body_norm_pat p) (runFuel kayo_norm_app_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_norm_pat p) (runFuel kayo_norm_app_step __k) kayo_norm_appOut.ret_norm_pat

theorem norm_pat_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_norm_pat_fuel (__k + 1) p = KayoProg.run (__kayo_body_norm_pat p) (runFuel kayo_norm_app_step __k) := by
  unfold __kayo_fn_norm_pat_fuel
  rw [norm_pat_raw_succ]
  cases KayoProg.run (__kayo_body_norm_pat p) (runFuel kayo_norm_app_step __k) <;> rfl

theorem norm_pat_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_norm_app_step __k (.call_norm_pat p) = tagOutcome kayo_norm_appOut.ret_norm_pat (__kayo_fn_norm_pat_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [norm_pat_raw_succ, norm_pat_succ]

theorem norm_pat_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_norm_pat (ε := ε) p) (runFuel kayo_norm_app_step __k) =
      match __kayo_fn_norm_pat_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_norm_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, norm_pat_dispatch]
  cases __kayo_fn_norm_pat_fuel __k p <;> rfl

theorem norm_pat_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_norm_pat (ε := Empty) p) (runFuel kayo_norm_app_step __k) = __kayo_fn_norm_pat_fuel __k p := by
  unfold KayoProg.run
  rw [norm_pat_request_eval]
  cases __kayo_fn_norm_pat_fuel __k p <;> rfl

theorem norm_sentences_raw_succ (__k : Nat) (ss : (List KoreSentence)) (__prev : Option Int) :
    runFuel kayo_norm_sentences_step (__k + 1) (.call_norm_sentences ss __prev) =
      tagOutcome kayo_norm_sentencesOut.ret_norm_sentences (KayoProg.run (__kayo_body_norm_sentences ss __prev) (runFuel kayo_norm_sentences_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_norm_sentences ss __prev) (runFuel kayo_norm_sentences_step __k) kayo_norm_sentencesOut.ret_norm_sentences

theorem norm_sentences_succ (__k : Nat) (ss : (List KoreSentence)) (__prev : Option Int) :
    __kayo_worker_norm_sentences (__k + 1) ss __prev = KayoProg.run (__kayo_body_norm_sentences ss __prev) (runFuel kayo_norm_sentences_step __k) := by
  unfold __kayo_worker_norm_sentences
  rw [norm_sentences_raw_succ]
  cases KayoProg.run (__kayo_body_norm_sentences ss __prev) (runFuel kayo_norm_sentences_step __k) <;> rfl

theorem norm_sentences_dispatch (__k : Nat) (ss : (List KoreSentence)) (__prev : Option Int) :
    runFuel kayo_norm_sentences_step __k (.call_norm_sentences ss __prev) = tagOutcome kayo_norm_sentencesOut.ret_norm_sentences (__kayo_worker_norm_sentences __k ss __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [norm_sentences_raw_succ, norm_sentences_succ]

theorem norm_sentences_request_eval {ε : Type} (__k : Nat) (ss : (List KoreSentence)) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_norm_sentences (ε := ε) ss __prev) (runFuel kayo_norm_sentences_step __k) =
      match __kayo_worker_norm_sentences __k ss __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_norm_sentences KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, norm_sentences_dispatch]
  cases __kayo_worker_norm_sentences __k ss __prev <;> rfl

theorem norm_sentences_request_run (__k : Nat) (ss : (List KoreSentence)) (__prev : Option Int) :
    KayoProg.run (__kayo_req_norm_sentences (ε := Empty) ss __prev) (runFuel kayo_norm_sentences_step __k) = __kayo_worker_norm_sentences __k ss __prev := by
  unfold KayoProg.run
  rw [norm_sentences_request_eval]
  cases __kayo_worker_norm_sentences __k ss __prev <;> rfl

end KayoSpec
