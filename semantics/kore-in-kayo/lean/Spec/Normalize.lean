module
public import Spec.NormalizeCmp
public import Spec.NormalizeCanon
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
@[expose] section
inductive kayo_empty_chain_goIn where
  | call_empty_chain_go (todo : (List KorePattern))
inductive kayo_empty_chain_goOut where
  | ret_empty_chain_go : Bool → kayo_empty_chain_goOut
abbrev __kayo_req_empty_chain_go {ε : Type} (todo : (List KorePattern)) : KayoBody kayo_empty_chain_goIn kayo_empty_chain_goOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_empty_chain_go todo)) fun
    | .ret_empty_chain_go v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_empty_chain_go (todo : (List KorePattern)) : KayoBody kayo_empty_chain_goIn kayo_empty_chain_goOut Empty Bool :=
  (match todo with | [] => (pure false) | (p :: rest) => (match p with | (KorePattern.LeftAssoc (KoreApp.App _ _ [])) => (pure true) | (KorePattern.RightAssoc (KoreApp.App _ _ [])) => (pure true) | _ => ((__kayo_req_empty_chain_go ((__kayo_fn_children p) ++ rest)))))
def kayo_empty_chain_go_body : kayo_empty_chain_goIn → KayoBody kayo_empty_chain_goIn kayo_empty_chain_goOut Empty kayo_empty_chain_goOut
  | .call_empty_chain_go todo => do let v ← __kayo_body_empty_chain_go todo; pure (.ret_empty_chain_go v)
def kayo_empty_chain_go_step (r : kayo_empty_chain_goIn → Outcome kayo_empty_chain_goOut) (s : kayo_empty_chain_goIn) := (kayo_empty_chain_go_body s).run r
theorem kayo_empty_chain_go_fuel_mono : FuelMono (runFuel kayo_empty_chain_go_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_empty_chain_go_body)
def __kayo_fn_empty_chain_go_fuel (fuel : Nat) (todo : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_empty_chain_go_step fuel (.call_empty_chain_go todo) with
  | .ret_empty_chain_go v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_empty_chain_go := @__kayo_fn_empty_chain_go_fuel
def __kayo_fn_empty_chain_go (todo : (List KorePattern)) : Outcome Bool := __kayo_fn_empty_chain_go_fuel defaultFuel todo
end
@[expose] def __kayo_fn_empty_chain (p : KorePattern) : Outcome Bool :=
  ((KayoBody.lift (__kayo_fn_empty_chain_go [p])) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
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
@[expose] section
inductive kayo_norm_pat_goIn where
  | call_norm_pat_go (stack : (List NormFrame)) (vals : (List KorePattern))
inductive kayo_norm_pat_goOut where
  | ret_norm_pat_go : KorePattern → kayo_norm_pat_goOut
abbrev __kayo_req_norm_pat_go {ε : Type} (stack : (List NormFrame)) (vals : (List KorePattern)) : KayoBody kayo_norm_pat_goIn kayo_norm_pat_goOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_norm_pat_go stack vals)) fun
    | .ret_norm_pat_go v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_norm_pat_go (stack : (List NormFrame)) (vals : (List KorePattern)) : KayoBody kayo_norm_pat_goIn kayo_norm_pat_goOut Empty KorePattern :=
  (match stack with | [] => (pure (kayoListGetOr vals (0 : UInt64) (KorePattern.StrLit ""))) | (frame :: rest) => (match frame with | (NormFrame.Visit p) => (match p with | (KorePattern.StrLit s) => (do let __k_arg_3 ← (do let __k_a_2 ← (do let __k_el_1 ← (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_print_lit s)); pure (KorePattern.StrLit __k_ca_0)); pure [__k_el_1]); pure (__k_a_2 ++ vals)); (__kayo_req_norm_pat_go rest __k_arg_3)) | (KorePattern.Dv s v) => (do let __k_arg_7 ← (do let __k_a_6 ← (do let __k_el_5 ← (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_print_lit v)); pure (KorePattern.Dv s __k_ca_4)); pure [__k_el_5]); pure (__k_a_6 ++ vals)); (__kayo_req_norm_pat_go rest __k_arg_7)) | (KorePattern.App (KoreApp.App f ss ps)) => (if (ps == ([] : List KorePattern)) then ((__kayo_req_norm_pat_go rest ([p] ++ vals))) else (do let __k_arg_13 ← (do let __k_a_12 ← (do let __k_l_11 ← (do let __k_fl_8 ← (pure ps); kayoFilterMapGather (β := NormFrame) __k_fl_8 (fun __fold_el_1 => (let x := __fold_el_1; (pure (Option.some (NormFrame.Visit x)))))); pure (__k_l_11 ++ [(NormFrame.Build (KorePattern.App (KoreApp.App f ss ([] : List KorePattern))) (UInt64.ofNat (ps).length))])); pure (__k_a_12 ++ rest)); (__kayo_req_norm_pat_go __k_arg_13 vals))) | (KorePattern.And s xs) => (do let __k_arg_19 ← (do let __k_a_18 ← (do let __k_l_17 ← (do let __k_fl_14 ← (pure xs); kayoFilterMapGather (β := NormFrame) __k_fl_14 (fun __fold_el_3 => (let x := __fold_el_3; (pure (Option.some (NormFrame.Visit x)))))); pure (__k_l_17 ++ [(NormFrame.Build (KorePattern.And s ([] : List KorePattern)) (UInt64.ofNat (xs).length))])); pure (__k_a_18 ++ rest)); (__kayo_req_norm_pat_go __k_arg_19 vals)) | (KorePattern.Or s xs) => (do let __k_arg_25 ← (do let __k_a_24 ← (do let __k_l_23 ← (do let __k_fl_20 ← (pure xs); kayoFilterMapGather (β := NormFrame) __k_fl_20 (fun __fold_el_5 => (let x := __fold_el_5; (pure (Option.some (NormFrame.Visit x)))))); pure (__k_l_23 ++ [(NormFrame.Build (KorePattern.Or s ([] : List KorePattern)) (UInt64.ofNat (xs).length))])); pure (__k_a_24 ++ rest)); (__kayo_req_norm_pat_go __k_arg_25 vals)) | (KorePattern.LeftAssoc (KoreApp.App f ss ps)) => (do let __k_arg_31 ← (do let __k_a_30 ← (do let __k_l_29 ← (do let __k_fl_26 ← (pure ps); kayoFilterMapGather (β := NormFrame) __k_fl_26 (fun __fold_el_7 => (let x := __fold_el_7; (pure (Option.some (NormFrame.Visit x)))))); pure (__k_l_29 ++ [(NormFrame.Build (KorePattern.LeftAssoc (KoreApp.App f ss ([] : List KorePattern))) (UInt64.ofNat (ps).length))])); pure (__k_a_30 ++ rest)); (__kayo_req_norm_pat_go __k_arg_31 vals)) | (KorePattern.RightAssoc (KoreApp.App f ss ps)) => (do let __k_arg_37 ← (do let __k_a_36 ← (do let __k_l_35 ← (do let __k_fl_32 ← (pure ps); kayoFilterMapGather (β := NormFrame) __k_fl_32 (fun __fold_el_9 => (let x := __fold_el_9; (pure (Option.some (NormFrame.Visit x)))))); pure (__k_l_35 ++ [(NormFrame.Build (KorePattern.RightAssoc (KoreApp.App f ss ([] : List KorePattern))) (UInt64.ofNat (ps).length))])); pure (__k_a_36 ++ rest)); (__kayo_req_norm_pat_go __k_arg_37 vals)) | _ => (let kids := (__kayo_fn_children p); (if (kids == ([] : List KorePattern)) then ((__kayo_req_norm_pat_go rest ([p] ++ vals))) else (do let __k_arg_44 ← (do let __k_a_43 ← (do let __k_l_42 ← (do let __k_fl_39 ← (pure kids); kayoFilterMapGather (β := NormFrame) __k_fl_39 (fun __fold_el_11 => (let x := __fold_el_11; (pure (Option.some (NormFrame.Visit x)))))); pure (__k_l_42 ++ [(NormFrame.Build p (UInt64.ofNat (kids).length))])); pure (__k_a_43 ++ rest)); (__kayo_req_norm_pat_go __k_arg_44 vals))))) | (NormFrame.Build orig k) => (do let __k_lv_45 ← (if (k == (0 : UInt64)) then (pure (([] : List KorePattern), vals)) else (if (k == (1 : UInt64)) then (match vals with | (v :: tail) => (pure ([v], tail)) | _ => (pure (([] : List KorePattern), vals))) else (if (k == (2 : UInt64)) then (match vals with | (v2 :: (v1 :: tail)) => (pure ([v1, v2], tail)) | _ => (pure (([] : List KorePattern), vals))) else (pure (((kayoListTake vals k)).reverse, (kayoListDrop vals k)))))); (let __k_p1_60 := (__k_lv_45).1; let __k_p2_61 := (__k_lv_45).2; (let nkids := __k_p1_60; (let vr := __k_p2_61; (do let __k_lv_59 ← (match orig with | (KorePattern.And s _) => (let unit := (KorePattern.Top s); (match nkids with | [] => (pure unit) | [x] => (pure (KorePattern.And s [x, unit])) | _ => (let __k_scrut_47 := (nkids).reverse; (match __k_scrut_47 with | (last :: rev) => (do let __k_fl_48 ← (pure rev); let __k_fi_49 ← (pure last); __k_fl_48.foldlM (fun acc x => (pure (KorePattern.And s [x, acc]))) __k_fi_49) | [] => (pure unit))))) | (KorePattern.Or s _) => (let unit := (KorePattern.Bottom s); (match nkids with | [] => (pure unit) | [x] => (pure (KorePattern.Or s [x, unit])) | _ => (let __k_scrut_51 := (nkids).reverse; (match __k_scrut_51 with | (last :: rev) => (do let __k_fl_52 ← (pure rev); let __k_fi_53 ← (pure last); __k_fl_52.foldlM (fun acc x => (pure (KorePattern.Or s [x, acc]))) __k_fi_53) | [] => (pure unit))))) | (KorePattern.LeftAssoc (KoreApp.App f ss _)) => (match nkids with | [] => (pure (KorePattern.App (KoreApp.App f ss ([] : List KorePattern)))) | (x :: xs) => (do let __k_fl_54 ← (pure xs); let __k_fi_55 ← (pure x); __k_fl_54.foldlM (fun acc y => (pure (KorePattern.App (KoreApp.App f ss [acc, y])))) __k_fi_55)) | (KorePattern.RightAssoc (KoreApp.App f ss _)) => (match nkids with | [] => (pure (KorePattern.App (KoreApp.App f ss ([] : List KorePattern)))) | _ => (let __k_scrut_56 := (nkids).reverse; (match __k_scrut_56 with | (last :: rev) => (do let __k_fl_57 ← (pure rev); let __k_fi_58 ← (pure last); __k_fl_57.foldlM (fun acc y => (pure (KorePattern.App (KoreApp.App f ss [y, acc])))) __k_fi_58) | [] => (pure (KorePattern.App (KoreApp.App f ss ([] : List KorePattern))))))) | _ => (pure (__kayo_fn_with_children orig nkids))); (let built := __k_lv_59; ((__kayo_req_norm_pat_go rest ([built] ++ vr)))))))))))
def kayo_norm_pat_go_body : kayo_norm_pat_goIn → KayoBody kayo_norm_pat_goIn kayo_norm_pat_goOut Empty kayo_norm_pat_goOut
  | .call_norm_pat_go stack vals => do let v ← __kayo_body_norm_pat_go stack vals; pure (.ret_norm_pat_go v)
def kayo_norm_pat_go_step (r : kayo_norm_pat_goIn → Outcome kayo_norm_pat_goOut) (s : kayo_norm_pat_goIn) := (kayo_norm_pat_go_body s).run r
theorem kayo_norm_pat_go_fuel_mono : FuelMono (runFuel kayo_norm_pat_go_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_norm_pat_go_body)
def __kayo_fn_norm_pat_go_fuel (fuel : Nat) (stack : (List NormFrame)) (vals : (List KorePattern)) : Outcome KorePattern := do
  match ← runFuel kayo_norm_pat_go_step fuel (.call_norm_pat_go stack vals) with
  | .ret_norm_pat_go v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_norm_pat_go := @__kayo_fn_norm_pat_go_fuel
def __kayo_fn_norm_pat_go (stack : (List NormFrame)) (vals : (List KorePattern)) : Outcome KorePattern := __kayo_fn_norm_pat_go_fuel defaultFuel stack vals
end
@[expose] def __kayo_fn_norm_pat_deep (p : KorePattern) : Outcome KorePattern :=
  ((KayoBody.lift (__kayo_fn_norm_pat_go [(NormFrame.Visit p)] ([] : List KorePattern))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_norm_app_deep (a : KoreApp) : Outcome KoreApp :=
  ((match a with | (KoreApp.App f ss ps) => (do let __k_ca_4 ← (do let __k_fl_0 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let p := __fold_el_1; (do let __k_item_3 ← (KayoBody.lift (__kayo_fn_norm_pat_deep p)); pure (Option.some __k_item_3))))); pure (KoreApp.App f ss __k_ca_4))) : KayoBody Unit Unit Empty KoreApp).run (fun _ => .timeout)
def __kayo_fn_norm_sentence_deep (s : KoreSentence) : Outcome KoreSentence :=
  ((match s with | (KoreSentence.Import n attrs) => (do let __k_ca_4 ← (do let __k_fl_0 ← (pure attrs); kayoFilterMapGather (β := KoreApp) __k_fl_0 (fun __fold_el_1 => (let a := __fold_el_1; (do let __k_item_3 ← (KayoBody.lift (__kayo_fn_norm_app_deep a)); pure (Option.some __k_item_3))))); pure (KoreSentence.Import n __k_ca_4)) | (KoreSentence.SortDecl n vs attrs) => (do let __k_ca_9 ← (do let __k_fl_5 ← (pure attrs); kayoFilterMapGather (β := KoreApp) __k_fl_5 (fun __fold_el_3 => (let a := __fold_el_3; (do let __k_item_8 ← (KayoBody.lift (__kayo_fn_norm_app_deep a)); pure (Option.some __k_item_8))))); pure (KoreSentence.SortDecl n vs __k_ca_9)) | (KoreSentence.HookedSortDecl n vs attrs) => (do let __k_ca_14 ← (do let __k_fl_10 ← (pure attrs); kayoFilterMapGather (β := KoreApp) __k_fl_10 (fun __fold_el_5 => (let a := __fold_el_5; (do let __k_item_13 ← (KayoBody.lift (__kayo_fn_norm_app_deep a)); pure (Option.some __k_item_13))))); pure (KoreSentence.HookedSortDecl n vs __k_ca_14)) | (KoreSentence.SymbolDecl h args r attrs) => (do let __k_ca_19 ← (do let __k_fl_15 ← (pure attrs); kayoFilterMapGather (β := KoreApp) __k_fl_15 (fun __fold_el_7 => (let a := __fold_el_7; (do let __k_item_18 ← (KayoBody.lift (__kayo_fn_norm_app_deep a)); pure (Option.some __k_item_18))))); pure (KoreSentence.SymbolDecl h args r __k_ca_19)) | (KoreSentence.HookedSymbolDecl h args r attrs) => (do let __k_ca_24 ← (do let __k_fl_20 ← (pure attrs); kayoFilterMapGather (β := KoreApp) __k_fl_20 (fun __fold_el_9 => (let a := __fold_el_9; (do let __k_item_23 ← (KayoBody.lift (__kayo_fn_norm_app_deep a)); pure (Option.some __k_item_23))))); pure (KoreSentence.HookedSymbolDecl h args r __k_ca_24)) | (KoreSentence.AliasDecl h args r l p attrs) => (do let __k_ca_25 ← (KayoBody.lift (__kayo_fn_norm_app_deep l)); let __k_ca_26 ← (KayoBody.lift (__kayo_fn_norm_pat_deep p)); let __k_ca_31 ← (do let __k_fl_27 ← (pure attrs); kayoFilterMapGather (β := KoreApp) __k_fl_27 (fun __fold_el_11 => (let a := __fold_el_11; (do let __k_item_30 ← (KayoBody.lift (__kayo_fn_norm_app_deep a)); pure (Option.some __k_item_30))))); pure (KoreSentence.AliasDecl h args r __k_ca_25 __k_ca_26 __k_ca_31)) | (KoreSentence.Axiom vs p attrs) => (do let __k_ca_32 ← (KayoBody.lift (__kayo_fn_norm_pat_deep p)); let __k_ca_37 ← (do let __k_fl_33 ← (pure attrs); kayoFilterMapGather (β := KoreApp) __k_fl_33 (fun __fold_el_13 => (let a := __fold_el_13; (do let __k_item_36 ← (KayoBody.lift (__kayo_fn_norm_app_deep a)); pure (Option.some __k_item_36))))); pure (KoreSentence.Axiom vs __k_ca_32 __k_ca_37)) | (KoreSentence.Claim vs p attrs) => (do let __k_ca_38 ← (KayoBody.lift (__kayo_fn_norm_pat_deep p)); let __k_ca_43 ← (do let __k_fl_39 ← (pure attrs); kayoFilterMapGather (β := KoreApp) __k_fl_39 (fun __fold_el_15 => (let a := __fold_el_15; (do let __k_item_42 ← (KayoBody.lift (__kayo_fn_norm_app_deep a)); pure (Option.some __k_item_42))))); pure (KoreSentence.Claim vs __k_ca_38 __k_ca_43))) : KayoBody Unit Unit Empty KoreSentence).run (fun _ => .timeout)
@[expose] def __kayo_fn_norm_modules_deep (mods : (List KoreModule)) : Outcome (List KoreModule) :=
  ((do let __k_fl_0 ← (pure mods); kayoFilterMapGather (β := KoreModule) __k_fl_0 (fun __fold_el_1 => (let m := __fold_el_1; (do let __k_item_13 ← (match m with | (KoreModule.Module n ss attrs) => (do let __k_ca_7 ← (do let __k_fl_3 ← (pure ss); kayoFilterMapGather (β := KoreSentence) __k_fl_3 (fun __fold_el_3 => (let s := __fold_el_3; (do let __k_item_6 ← (KayoBody.lift (__kayo_fn_norm_sentence_deep s)); pure (Option.some __k_item_6))))); let __k_ca_12 ← (do let __k_fl_8 ← (pure attrs); kayoFilterMapGather (β := KoreApp) __k_fl_8 (fun __fold_el_5 => (let a := __fold_el_5; (do let __k_item_11 ← (KayoBody.lift (__kayo_fn_norm_app_deep a)); pure (Option.some __k_item_11))))); pure (KoreModule.Module n __k_ca_7 __k_ca_12))); pure (Option.some __k_item_13))))) : KayoBody Unit Unit Empty (List KoreModule)).run (fun _ => .timeout)
def __kayo_fn_alpha_and (cs : KoreSort) (cxs : (List KorePattern)) (e2 : AlphaEnv) : (KorePattern × AlphaEnv) :=
  (match cxs with | ((KorePattern.Top t) :: [x]) => ((KorePattern.And cs [x, (KorePattern.Top t)]), e2) | _ => ((KorePattern.And cs cxs), e2))
@[expose] section
inductive kayo_alpha_sortIn where
  | call_alpha_sort (env : AlphaEnv) (s : KoreSort)
  | call_alpha_sorts (env : AlphaEnv) (ss : (List KoreSort))
inductive kayo_alpha_sortOut where
  | ret_alpha_sort : (KoreSort × AlphaEnv) → kayo_alpha_sortOut
  | ret_alpha_sorts : ((List KoreSort) × AlphaEnv) → kayo_alpha_sortOut
abbrev __kayo_req_alpha_sort {ε : Type} (env : AlphaEnv) (s : KoreSort) : KayoBody kayo_alpha_sortIn kayo_alpha_sortOut ε (KoreSort × AlphaEnv) :=
  KayoBody.bind (KayoBody.request (.call_alpha_sort env s)) fun
    | .ret_alpha_sort v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_alpha_sorts {ε : Type} (env : AlphaEnv) (ss : (List KoreSort)) : KayoBody kayo_alpha_sortIn kayo_alpha_sortOut ε ((List KoreSort) × AlphaEnv) :=
  KayoBody.bind (KayoBody.request (.call_alpha_sorts env ss)) fun
    | .ret_alpha_sorts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_alpha_sort (env : AlphaEnv) (s : KoreSort) : KayoBody kayo_alpha_sortIn kayo_alpha_sortOut Empty (KoreSort × AlphaEnv) :=
  (match s with | (KoreSort.Var n) => (let __k_scrut_0 := (KayoMap.get (env).sorts n); (match __k_scrut_0 with | (Option.some m) => (pure ((KoreSort.Var m), env)) | Option.none => (let m := (KayoConcat.kConcat "#s" (toString ((env).next_s : Int))); (do let __k_t2_3 ← (do let __k_sf_2 ← (KayoLift.kLift (KayoInt.kAdd (env).next_s (1 : Int))); pure ({ env with sorts := (KayoMap.insert (env).sorts n m), next_s := __k_sf_2 } : AlphaEnv)); pure ((KoreSort.Var m), __k_t2_3))))) | (KoreSort.App n ss) => (do let __k_lv_4 ← ((__kayo_req_alpha_sorts env ss)); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let css := __k_p1_5; (let env1 := __k_p2_6; (pure ((KoreSort.App n css), env1)))))))
def __kayo_body_alpha_sorts (env : AlphaEnv) (ss : (List KoreSort)) : KayoBody kayo_alpha_sortIn kayo_alpha_sortOut Empty ((List KoreSort) × AlphaEnv) :=
  (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (([] : List KoreSort), env)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let acc := __k_p1_7; (let e := __k_p2_8; (let s := __fold_elem; (do let __k_lv_4 ← ((__kayo_req_alpha_sort e s)); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let cs := __k_p1_5; (let e1 := __k_p2_6; (pure ((acc ++ [cs]), e1)))))))))))) __k_fi_1)
def kayo_alpha_sort_body : kayo_alpha_sortIn → KayoBody kayo_alpha_sortIn kayo_alpha_sortOut Empty kayo_alpha_sortOut
  | .call_alpha_sort env s => do let v ← __kayo_body_alpha_sort env s; pure (.ret_alpha_sort v)
  | .call_alpha_sorts env ss => do let v ← __kayo_body_alpha_sorts env ss; pure (.ret_alpha_sorts v)
def kayo_alpha_sort_step (r : kayo_alpha_sortIn → Outcome kayo_alpha_sortOut) (s : kayo_alpha_sortIn) := (kayo_alpha_sort_body s).run r
theorem kayo_alpha_sort_fuel_mono : FuelMono (runFuel kayo_alpha_sort_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_alpha_sort_body)
theorem kayo_alpha_sort_step_eq (__r : kayo_alpha_sortIn → Outcome kayo_alpha_sortOut) (env : AlphaEnv) (s : KoreSort) :
    kayo_alpha_sort_step __r (.call_alpha_sort env s) =
      KayoProg.run (do let v ← __kayo_body_alpha_sort env s; pure (.ret_alpha_sort v)) __r := rfl
abbrev kayo_alpha_sortsIn := kayo_alpha_sortIn
abbrev kayo_alpha_sortsOut := kayo_alpha_sortOut
abbrev kayo_alpha_sorts_step := kayo_alpha_sort_step
theorem kayo_alpha_sorts_fuel_mono : FuelMono (runFuel kayo_alpha_sorts_step) := kayo_alpha_sort_fuel_mono
theorem kayo_alpha_sorts_step_eq (__r : kayo_alpha_sortIn → Outcome kayo_alpha_sortOut) (env : AlphaEnv) (ss : (List KoreSort)) :
    kayo_alpha_sorts_step __r (.call_alpha_sorts env ss) =
      KayoProg.run (do let v ← __kayo_body_alpha_sorts env ss; pure (.ret_alpha_sorts v)) __r := rfl
def __kayo_fn_alpha_sort_fuel (fuel : Nat) (env : AlphaEnv) (s : KoreSort) : Outcome (KoreSort × AlphaEnv) := do
  match ← runFuel kayo_alpha_sort_step fuel (.call_alpha_sort env s) with
  | .ret_alpha_sort v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_alpha_sort := @__kayo_fn_alpha_sort_fuel
def __kayo_fn_alpha_sort (env : AlphaEnv) (s : KoreSort) : Outcome (KoreSort × AlphaEnv) := __kayo_fn_alpha_sort_fuel defaultFuel env s
def __kayo_fn_alpha_sorts_fuel (fuel : Nat) (env : AlphaEnv) (ss : (List KoreSort)) : Outcome ((List KoreSort) × AlphaEnv) := do
  match ← runFuel kayo_alpha_sort_step fuel (.call_alpha_sorts env ss) with
  | .ret_alpha_sorts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_alpha_sorts := @__kayo_fn_alpha_sorts_fuel
def __kayo_fn_alpha_sorts (env : AlphaEnv) (ss : (List KoreSort)) : Outcome ((List KoreSort) × AlphaEnv) := __kayo_fn_alpha_sorts_fuel defaultFuel env ss
end
def __kayo_fn_alpha_elem (env : AlphaEnv) (v : KoreElemVar) : Outcome (KoreElemVar × AlphaEnv) :=
  ((match v with | (KoreElemVar.ElemVar n s) => (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_7 := (__k_lv_0).1; let __k_p2_8 := (__k_lv_0).2; (let cs := __k_p1_7; (let e1 := __k_p2_8; (do let __k_lv_2 ← (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_print_sort cs)); pure (KayoConcat.kConcat (KayoConcat.kConcat n ":") __k_b_1)); (let k := __k_lv_2; (let __k_scrut_3 := (KayoMap.get (e1).elems k); (match __k_scrut_3 with | (Option.some m) => (pure ((KoreElemVar.ElemVar m cs), e1)) | Option.none => (let m := (KayoConcat.kConcat "#e" (toString ((e1).next_e : Int))); (do let __k_t2_6 ← (do let __k_sf_5 ← (KayoLift.kLift (KayoInt.kAdd (e1).next_e (1 : Int))); pure ({ e1 with elems := (KayoMap.insert (e1).elems k m), next_e := __k_sf_5 } : AlphaEnv)); pure ((KoreElemVar.ElemVar m cs), __k_t2_6)))))))))))) : KayoBody Unit Unit Empty (KoreElemVar × AlphaEnv)).run (fun _ => .timeout)
@[expose] section
inductive kayo_alpha_pat_goIn where
  | call_alpha_pat_go (env : AlphaEnv) (stack : (List AlphaFrame)) (vals : (List KorePattern))
inductive kayo_alpha_pat_goOut where
  | ret_alpha_pat_go : (KorePattern × AlphaEnv) → kayo_alpha_pat_goOut
abbrev __kayo_req_alpha_pat_go {ε : Type} (env : AlphaEnv) (stack : (List AlphaFrame)) (vals : (List KorePattern)) : KayoBody kayo_alpha_pat_goIn kayo_alpha_pat_goOut ε (KorePattern × AlphaEnv) :=
  KayoBody.bind (KayoBody.request (.call_alpha_pat_go env stack vals)) fun
    | .ret_alpha_pat_go v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_alpha_pat_go (env : AlphaEnv) (stack : (List AlphaFrame)) (vals : (List KorePattern)) : KayoBody kayo_alpha_pat_goIn kayo_alpha_pat_goOut Empty (KorePattern × AlphaEnv) :=
  (match stack with | [] => (pure ((kayoListGetOr vals (0 : UInt64) (KorePattern.StrLit "")), env)) | (frame :: rest) => (match frame with | (AlphaFrame.RestoreElem k prev) => (do let __k_lv_0 ← (match prev with | (Option.some old) => (pure (KayoMap.insert (env).elems k old)) | Option.none => (pure (KayoMap.remove (env).elems k))); (let elems := __k_lv_0; ((__kayo_req_alpha_pat_go ({ env with elems := elems } : AlphaEnv) rest vals)))) | (AlphaFrame.RestoreSet k prev) => (do let __k_lv_1 ← (match prev with | (Option.some old) => (pure (KayoMap.insert (env).sets k old)) | Option.none => (pure (KayoMap.remove (env).sets k))); (let sets := __k_lv_1; ((__kayo_req_alpha_pat_go ({ env with sets := sets } : AlphaEnv) rest vals)))) | (AlphaFrame.Build shell k) => (do let __k_lv_2 ← (if (k == (0 : UInt64)) then (pure (([] : List KorePattern), vals)) else (if (k == (1 : UInt64)) then (match vals with | (v :: tail) => (pure ([v], tail)) | _ => (pure (([] : List KorePattern), vals))) else (if (k == (2 : UInt64)) then (match vals with | (v2 :: (v1 :: tail)) => (pure ([v1, v2], tail)) | _ => (pure (([] : List KorePattern), vals))) else (pure (((kayoListTake vals k)).reverse, (kayoListDrop vals k)))))); (let __k_p1_6 := (__k_lv_2).1; let __k_p2_7 := (__k_lv_2).2; (let nkids := __k_p1_6; (let vr := __k_p2_7; (do let __k_lv_3 ← (match shell with | (KorePattern.And cs _) => (pure (__kayo_fn_alpha_and cs nkids env)) | _ => (pure ((__kayo_fn_with_children shell nkids), env))); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let built := __k_p1_4; (let env1 := __k_p2_5; ((__kayo_req_alpha_pat_go env1 rest ([built] ++ vr))))))))))) | (AlphaFrame.Visit p) => (match p with | (KorePattern.ElemVar v) => (do let __k_lv_8 ← (KayoBody.lift (__kayo_fn_alpha_elem env v)); (let __k_p1_9 := (__k_lv_8).1; let __k_p2_10 := (__k_lv_8).2; (let cv := __k_p1_9; (let e1 := __k_p2_10; ((__kayo_req_alpha_pat_go e1 rest ([(KorePattern.ElemVar cv)] ++ vals))))))) | (KorePattern.SetVar (KoreSetVar.SetVar n s)) => (do let __k_lv_11 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_18 := (__k_lv_11).1; let __k_p2_19 := (__k_lv_11).2; (let cs := __k_p1_18; (let e1 := __k_p2_19; (do let __k_lv_13 ← (do let __k_b_12 ← (KayoBody.lift (__kayo_fn_print_sort cs)); pure (KayoConcat.kConcat (KayoConcat.kConcat n ":") __k_b_12)); (let k := __k_lv_13; (let __k_scrut_14 := (KayoMap.get (e1).sets k); (match __k_scrut_14 with | (Option.some m) => ((__kayo_req_alpha_pat_go e1 rest ([(KorePattern.SetVar (KoreSetVar.SetVar m cs))] ++ vals))) | Option.none => (let m := (KayoConcat.kConcat "#v" (toString ((e1).next_v : Int))); (do let __k_lv_17 ← (do let __k_sf_16 ← (KayoLift.kLift (KayoInt.kAdd (e1).next_v (1 : Int))); pure ({ e1 with sets := (KayoMap.insert (e1).sets k m), next_v := __k_sf_16 } : AlphaEnv)); (let e2 := __k_lv_17; ((__kayo_req_alpha_pat_go e2 rest ([(KorePattern.SetVar (KoreSetVar.SetVar m cs))] ++ vals)))))))))))))) | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_lv_20 ← (KayoBody.lift (__kayo_fn_alpha_sorts env ss)); (let __k_p1_27 := (__k_lv_20).1; let __k_p2_28 := (__k_lv_20).2; (let css := __k_p1_27; (let e1 := __k_p2_28; (if (ps == ([] : List KorePattern)) then ((__kayo_req_alpha_pat_go e1 rest ([(KorePattern.App (KoreApp.App f css ([] : List KorePattern)))] ++ vals))) else (let shell := (KorePattern.App (KoreApp.App f css ([] : List KorePattern))); (do let __k_lv_26 ← (do let __k_l_25 ← (do let __k_fl_22 ← (pure ps); kayoFilterMapGather (β := AlphaFrame) __k_fl_22 (fun __fold_el_1 => (let x := __fold_el_1; (pure (Option.some (AlphaFrame.Visit x)))))); pure (__k_l_25 ++ [(AlphaFrame.Build shell (UInt64.ofNat (ps).length))])); (let pushes := __k_lv_26; ((__kayo_req_alpha_pat_go e1 (pushes ++ rest) vals)))))))))) | (KorePattern.StrLit _) => ((__kayo_req_alpha_pat_go env rest ([p] ++ vals))) | (KorePattern.Top s) => (do let __k_lv_29 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_30 := (__k_lv_29).1; let __k_p2_31 := (__k_lv_29).2; (let cs := __k_p1_30; (let e1 := __k_p2_31; ((__kayo_req_alpha_pat_go e1 rest ([(KorePattern.Top cs)] ++ vals))))))) | (KorePattern.Bottom s) => (do let __k_lv_32 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_33 := (__k_lv_32).1; let __k_p2_34 := (__k_lv_32).2; (let cs := __k_p1_33; (let e1 := __k_p2_34; ((__kayo_req_alpha_pat_go e1 rest ([(KorePattern.Bottom cs)] ++ vals))))))) | (KorePattern.Not s x) => (do let __k_lv_35 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_36 := (__k_lv_35).1; let __k_p2_37 := (__k_lv_35).2; (let cs := __k_p1_36; (let e1 := __k_p2_37; ((__kayo_req_alpha_pat_go e1 ([(AlphaFrame.Visit x), (AlphaFrame.Build (KorePattern.Not cs x) (1 : UInt64))] ++ rest) vals)))))) | (KorePattern.And s xs) => (do let __k_lv_38 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_44 := (__k_lv_38).1; let __k_p2_45 := (__k_lv_38).2; (let cs := __k_p1_44; (let e1 := __k_p2_45; (do let __k_lv_43 ← (do let __k_l_42 ← (do let __k_fl_39 ← (pure xs); kayoFilterMapGather (β := AlphaFrame) __k_fl_39 (fun __fold_el_3 => (let x := __fold_el_3; (pure (Option.some (AlphaFrame.Visit x)))))); pure (__k_l_42 ++ [(AlphaFrame.Build (KorePattern.And cs ([] : List KorePattern)) (UInt64.ofNat (xs).length))])); (let pushes := __k_lv_43; ((__kayo_req_alpha_pat_go e1 (pushes ++ rest) vals)))))))) | (KorePattern.Or s xs) => (do let __k_lv_46 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_52 := (__k_lv_46).1; let __k_p2_53 := (__k_lv_46).2; (let cs := __k_p1_52; (let e1 := __k_p2_53; (do let __k_lv_51 ← (do let __k_l_50 ← (do let __k_fl_47 ← (pure xs); kayoFilterMapGather (β := AlphaFrame) __k_fl_47 (fun __fold_el_5 => (let x := __fold_el_5; (pure (Option.some (AlphaFrame.Visit x)))))); pure (__k_l_50 ++ [(AlphaFrame.Build (KorePattern.Or cs ([] : List KorePattern)) (UInt64.ofNat (xs).length))])); (let pushes := __k_lv_51; ((__kayo_req_alpha_pat_go e1 (pushes ++ rest) vals)))))))) | (KorePattern.Implies s x y) => (do let __k_lv_54 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_55 := (__k_lv_54).1; let __k_p2_56 := (__k_lv_54).2; (let cs := __k_p1_55; (let e1 := __k_p2_56; ((__kayo_req_alpha_pat_go e1 ([(AlphaFrame.Visit x), (AlphaFrame.Visit y), (AlphaFrame.Build (KorePattern.Implies cs x y) (2 : UInt64))] ++ rest) vals)))))) | (KorePattern.Iff s x y) => (do let __k_lv_57 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_58 := (__k_lv_57).1; let __k_p2_59 := (__k_lv_57).2; (let cs := __k_p1_58; (let e1 := __k_p2_59; ((__kayo_req_alpha_pat_go e1 ([(AlphaFrame.Visit x), (AlphaFrame.Visit y), (AlphaFrame.Build (KorePattern.Iff cs x y) (2 : UInt64))] ++ rest) vals)))))) | (KorePattern.Exists s (KoreElemVar.ElemVar n vs) x) => (do let __k_lv_60 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_71 := (__k_lv_60).1; let __k_p2_72 := (__k_lv_60).2; (let cs := __k_p1_71; (let e0 := __k_p2_72; (do let __k_lv_61 ← (KayoBody.lift (__kayo_fn_alpha_sort e0 vs)); (let __k_p1_69 := (__k_lv_61).1; let __k_p2_70 := (__k_lv_61).2; (let cvs := __k_p1_69; (let e1 := __k_p2_70; (do let __k_lv_63 ← (do let __k_b_62 ← (KayoBody.lift (__kayo_fn_print_sort cvs)); pure (KayoConcat.kConcat (KayoConcat.kConcat n ":") __k_b_62)); (let k := __k_lv_63; (let prev := (KayoMap.get (e1).elems k); (let m := (KayoConcat.kConcat "#e" (toString ((e1).next_e : Int))); (do let __k_lv_67 ← (do let __k_sf_66 ← (KayoLift.kLift (KayoInt.kAdd (e1).next_e (1 : Int))); pure ({ e1 with elems := (KayoMap.insert (e1).elems k m), next_e := __k_sf_66 } : AlphaEnv)); (let inner := __k_lv_67; (let cv := (KoreElemVar.ElemVar m cvs); ((__kayo_req_alpha_pat_go inner ([(AlphaFrame.Visit x), (AlphaFrame.RestoreElem k prev), (AlphaFrame.Build (KorePattern.Exists cs cv x) (1 : UInt64))] ++ rest) vals))))))))))))))))) | (KorePattern.Forall s (KoreElemVar.ElemVar n vs) x) => (do let __k_lv_73 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_84 := (__k_lv_73).1; let __k_p2_85 := (__k_lv_73).2; (let cs := __k_p1_84; (let e0 := __k_p2_85; (do let __k_lv_74 ← (KayoBody.lift (__kayo_fn_alpha_sort e0 vs)); (let __k_p1_82 := (__k_lv_74).1; let __k_p2_83 := (__k_lv_74).2; (let cvs := __k_p1_82; (let e1 := __k_p2_83; (do let __k_lv_76 ← (do let __k_b_75 ← (KayoBody.lift (__kayo_fn_print_sort cvs)); pure (KayoConcat.kConcat (KayoConcat.kConcat n ":") __k_b_75)); (let k := __k_lv_76; (let prev := (KayoMap.get (e1).elems k); (let m := (KayoConcat.kConcat "#e" (toString ((e1).next_e : Int))); (do let __k_lv_80 ← (do let __k_sf_79 ← (KayoLift.kLift (KayoInt.kAdd (e1).next_e (1 : Int))); pure ({ e1 with elems := (KayoMap.insert (e1).elems k m), next_e := __k_sf_79 } : AlphaEnv)); (let inner := __k_lv_80; (let cv := (KoreElemVar.ElemVar m cvs); ((__kayo_req_alpha_pat_go inner ([(AlphaFrame.Visit x), (AlphaFrame.RestoreElem k prev), (AlphaFrame.Build (KorePattern.Forall cs cv x) (1 : UInt64))] ++ rest) vals))))))))))))))))) | (KorePattern.Mu (KoreSetVar.SetVar n vs) x) => (do let __k_lv_86 ← (KayoBody.lift (__kayo_fn_alpha_sort env vs)); (let __k_p1_94 := (__k_lv_86).1; let __k_p2_95 := (__k_lv_86).2; (let cvs := __k_p1_94; (let e1 := __k_p2_95; (do let __k_lv_88 ← (do let __k_b_87 ← (KayoBody.lift (__kayo_fn_print_sort cvs)); pure (KayoConcat.kConcat (KayoConcat.kConcat n ":") __k_b_87)); (let k := __k_lv_88; (let prev := (KayoMap.get (e1).sets k); (let m := (KayoConcat.kConcat "#v" (toString ((e1).next_v : Int))); (do let __k_lv_92 ← (do let __k_sf_91 ← (KayoLift.kLift (KayoInt.kAdd (e1).next_v (1 : Int))); pure ({ e1 with sets := (KayoMap.insert (e1).sets k m), next_v := __k_sf_91 } : AlphaEnv)); (let inner := __k_lv_92; (let cv := (KoreSetVar.SetVar m cvs); ((__kayo_req_alpha_pat_go inner ([(AlphaFrame.Visit x), (AlphaFrame.RestoreSet k prev), (AlphaFrame.Build (KorePattern.Mu cv x) (1 : UInt64))] ++ rest) vals))))))))))))) | (KorePattern.Nu (KoreSetVar.SetVar n vs) x) => (do let __k_lv_96 ← (KayoBody.lift (__kayo_fn_alpha_sort env vs)); (let __k_p1_104 := (__k_lv_96).1; let __k_p2_105 := (__k_lv_96).2; (let cvs := __k_p1_104; (let e1 := __k_p2_105; (do let __k_lv_98 ← (do let __k_b_97 ← (KayoBody.lift (__kayo_fn_print_sort cvs)); pure (KayoConcat.kConcat (KayoConcat.kConcat n ":") __k_b_97)); (let k := __k_lv_98; (let prev := (KayoMap.get (e1).sets k); (let m := (KayoConcat.kConcat "#v" (toString ((e1).next_v : Int))); (do let __k_lv_102 ← (do let __k_sf_101 ← (KayoLift.kLift (KayoInt.kAdd (e1).next_v (1 : Int))); pure ({ e1 with sets := (KayoMap.insert (e1).sets k m), next_v := __k_sf_101 } : AlphaEnv)); (let inner := __k_lv_102; (let cv := (KoreSetVar.SetVar m cvs); ((__kayo_req_alpha_pat_go inner ([(AlphaFrame.Visit x), (AlphaFrame.RestoreSet k prev), (AlphaFrame.Build (KorePattern.Nu cv x) (1 : UInt64))] ++ rest) vals))))))))))))) | (KorePattern.Ceil a r x) => (do let __k_lv_106 ← (KayoBody.lift (__kayo_fn_alpha_sort env a)); (let __k_p1_110 := (__k_lv_106).1; let __k_p2_111 := (__k_lv_106).2; (let ca := __k_p1_110; (let e1 := __k_p2_111; (do let __k_lv_107 ← (KayoBody.lift (__kayo_fn_alpha_sort e1 r)); (let __k_p1_108 := (__k_lv_107).1; let __k_p2_109 := (__k_lv_107).2; (let cr := __k_p1_108; (let e2 := __k_p2_109; ((__kayo_req_alpha_pat_go e2 ([(AlphaFrame.Visit x), (AlphaFrame.Build (KorePattern.Ceil ca cr x) (1 : UInt64))] ++ rest) vals)))))))))) | (KorePattern.Floor a r x) => (do let __k_lv_112 ← (KayoBody.lift (__kayo_fn_alpha_sort env a)); (let __k_p1_116 := (__k_lv_112).1; let __k_p2_117 := (__k_lv_112).2; (let ca := __k_p1_116; (let e1 := __k_p2_117; (do let __k_lv_113 ← (KayoBody.lift (__kayo_fn_alpha_sort e1 r)); (let __k_p1_114 := (__k_lv_113).1; let __k_p2_115 := (__k_lv_113).2; (let cr := __k_p1_114; (let e2 := __k_p2_115; ((__kayo_req_alpha_pat_go e2 ([(AlphaFrame.Visit x), (AlphaFrame.Build (KorePattern.Floor ca cr x) (1 : UInt64))] ++ rest) vals)))))))))) | (KorePattern.Equals a r x y) => (do let __k_lv_118 ← (KayoBody.lift (__kayo_fn_alpha_sort env a)); (let __k_p1_122 := (__k_lv_118).1; let __k_p2_123 := (__k_lv_118).2; (let ca := __k_p1_122; (let e1 := __k_p2_123; (do let __k_lv_119 ← (KayoBody.lift (__kayo_fn_alpha_sort e1 r)); (let __k_p1_120 := (__k_lv_119).1; let __k_p2_121 := (__k_lv_119).2; (let cr := __k_p1_120; (let e2 := __k_p2_121; ((__kayo_req_alpha_pat_go e2 ([(AlphaFrame.Visit x), (AlphaFrame.Visit y), (AlphaFrame.Build (KorePattern.Equals ca cr x y) (2 : UInt64))] ++ rest) vals)))))))))) | (KorePattern.In a r x y) => (do let __k_lv_124 ← (KayoBody.lift (__kayo_fn_alpha_sort env a)); (let __k_p1_128 := (__k_lv_124).1; let __k_p2_129 := (__k_lv_124).2; (let ca := __k_p1_128; (let e1 := __k_p2_129; (do let __k_lv_125 ← (KayoBody.lift (__kayo_fn_alpha_sort e1 r)); (let __k_p1_126 := (__k_lv_125).1; let __k_p2_127 := (__k_lv_125).2; (let cr := __k_p1_126; (let e2 := __k_p2_127; ((__kayo_req_alpha_pat_go e2 ([(AlphaFrame.Visit x), (AlphaFrame.Visit y), (AlphaFrame.Build (KorePattern.In ca cr x y) (2 : UInt64))] ++ rest) vals)))))))))) | (KorePattern.Next s x) => (do let __k_lv_130 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_131 := (__k_lv_130).1; let __k_p2_132 := (__k_lv_130).2; (let cs := __k_p1_131; (let e1 := __k_p2_132; ((__kayo_req_alpha_pat_go e1 ([(AlphaFrame.Visit x), (AlphaFrame.Build (KorePattern.Next cs x) (1 : UInt64))] ++ rest) vals)))))) | (KorePattern.Rewrites s x y) => (do let __k_lv_133 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_134 := (__k_lv_133).1; let __k_p2_135 := (__k_lv_133).2; (let cs := __k_p1_134; (let e1 := __k_p2_135; ((__kayo_req_alpha_pat_go e1 ([(AlphaFrame.Visit x), (AlphaFrame.Visit y), (AlphaFrame.Build (KorePattern.Rewrites cs x y) (2 : UInt64))] ++ rest) vals)))))) | (KorePattern.Dv s v) => (do let __k_lv_136 ← (KayoBody.lift (__kayo_fn_alpha_sort env s)); (let __k_p1_137 := (__k_lv_136).1; let __k_p2_138 := (__k_lv_136).2; (let cs := __k_p1_137; (let e1 := __k_p2_138; ((__kayo_req_alpha_pat_go e1 rest ([(KorePattern.Dv cs v)] ++ vals))))))) | (KorePattern.LeftAssoc _) => ((__kayo_req_alpha_pat_go env rest ([p] ++ vals))) | (KorePattern.RightAssoc _) => ((__kayo_req_alpha_pat_go env rest ([p] ++ vals))))))
def kayo_alpha_pat_go_body : kayo_alpha_pat_goIn → KayoBody kayo_alpha_pat_goIn kayo_alpha_pat_goOut Empty kayo_alpha_pat_goOut
  | .call_alpha_pat_go env stack vals => do let v ← __kayo_body_alpha_pat_go env stack vals; pure (.ret_alpha_pat_go v)
def kayo_alpha_pat_go_step (r : kayo_alpha_pat_goIn → Outcome kayo_alpha_pat_goOut) (s : kayo_alpha_pat_goIn) := (kayo_alpha_pat_go_body s).run r
theorem kayo_alpha_pat_go_fuel_mono : FuelMono (runFuel kayo_alpha_pat_go_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_alpha_pat_go_body)
def __kayo_fn_alpha_pat_go_fuel (fuel : Nat) (env : AlphaEnv) (stack : (List AlphaFrame)) (vals : (List KorePattern)) : Outcome (KorePattern × AlphaEnv) := do
  match ← runFuel kayo_alpha_pat_go_step fuel (.call_alpha_pat_go env stack vals) with
  | .ret_alpha_pat_go v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_alpha_pat_go := @__kayo_fn_alpha_pat_go_fuel
def __kayo_fn_alpha_pat_go (env : AlphaEnv) (stack : (List AlphaFrame)) (vals : (List KorePattern)) : Outcome (KorePattern × AlphaEnv) := __kayo_fn_alpha_pat_go_fuel defaultFuel env stack vals
end
def __kayo_fn_alpha_pat (env : AlphaEnv) (p : KorePattern) : Outcome (KorePattern × AlphaEnv) :=
  ((KayoBody.lift (__kayo_fn_alpha_pat_go env [(AlphaFrame.Visit p)] ([] : List KorePattern))) : KayoBody Unit Unit Empty (KorePattern × AlphaEnv)).run (fun _ => .timeout)
def __kayo_fn_empty_alpha : AlphaEnv :=
  Id.run ((pure ({ sorts := (KayoMap.empty : KayoMap String String), elems := (KayoMap.empty : KayoMap String String), sets := (KayoMap.empty : KayoMap String String), next_s := (0 : Int), next_e := (0 : Int), next_v := (0 : Int) } : AlphaEnv)) : Id AlphaEnv)
def __kayo_fn_axiom_dedup_key (p : KorePattern) (attrs : (List KoreApp)) : Outcome String :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_alpha_pat (__kayo_fn_empty_alpha ) p)); (let __k_p1_9 := (__k_lv_0).1; let __k_p2_10 := (__k_lv_0).2; (let cp := __k_p1_9; (do let __k_a_2 ← (do let __k_a_1 ← (KayoBody.lift (__kayo_fn_print_pat cp)); pure (KayoConcat.kConcat __k_a_1 "|")); let __k_b_8 ← (do let __k_arg_7 ← (do let __k_fl_3 ← (pure attrs); kayoFilterMapGather (β := String) __k_fl_3 (fun __fold_el_1 => (let a := __fold_el_1; (do let __k_item_6 ← (KayoBody.lift (__kayo_fn_print_app a)); pure (Option.some __k_item_6))))); KayoLift.kLift (__kayo_fn_join __k_arg_7 ",")); pure (KayoConcat.kConcat __k_a_2 __k_b_8))))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] def __kayo_fn_dedup_axioms (ss : (List KoreSentence)) : Outcome (List KoreSentence) :=
  ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (0 : Int)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ _ _) => (KayoLift.kLift (KayoInt.kAdd acc (1 : Int))) | _ => (pure acc))) __k_fi_1); (let axiom_count := __k_lv_2; (if (decide (axiom_count <= (1 : Int))) then (pure ss) else (do let __k_lv_10 ← (do let __k_fl_3 ← (pure ss); let __k_fi_4 ← (pure (([] : List KoreSentence), (KayoSet.empty : KayoSet String))); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_5 ← (pure __fold_acc); (let __k_p1_8 := (__k_lv_5).1; let __k_p2_9 := (__k_lv_5).2; (let acc := __k_p1_8; (let seen := __k_p2_9; (let s := __fold_elem; (match s with | (KoreSentence.Axiom _ p attrs) => (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_axiom_dedup_key p attrs)); (let k := __k_lv_7; (if (KayoSet.contains seen k) then (pure (acc, seen)) else (pure ((acc ++ [s]), (KayoSet.insert seen k)))))) | _ => (pure ((acc ++ [s]), seen))))))))) __k_fi_4); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let kept := __k_p1_11; (pure kept))))))) : KayoBody Unit Unit Empty (List KoreSentence)).run (fun _ => .timeout)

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
